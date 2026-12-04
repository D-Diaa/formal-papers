module

public import PaperLib.Analysis.Sobolev.SharpStability.TalentiD1p0

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Holder

/-!
# Variational Calculus and Strict Uniqueness of the Talenti Bubble Functional

This module establishes pointwise envelopes, parametric derivatives, and strict Young-inequality
uniqueness for the variational functional
`Φ_u(c, lam, y₀) = c ^ p* / p* - c ^ (p* - 1) / (p* - 1) * ∫ U_{1,lam,y₀}^{p*-1} u`
associated to the `(n + 2)`-dimensional Talenti bubble manifold on `EuclideanSpace ℝ (Fin n)`
(`1 < p < n`, `2 < sobolevConjugate n p`).

## Main declarations

* `TauCeti.abs_talentiDilMode_le_mul_talentiProfile`,
  `TauCeti.abs_talentiTransMode_le_mul_talentiProfile`,
  `TauCeti.exists_talentiBubble_le_mul_talentiProfile`:
  pointwise envelopes bounding the dilation mode, translation modes, and compact-parameter bubbles
  by constant multiples of `talentiProfile`.
* `TauCeti.hasDerivAt_talentiBubble_lam`, `TauCeti.hasDerivAt_talentiBubble_coord`,
  `TauCeti.integral_talentiProfile_rpow_mul_talentiTransMode`,
  `TauCeti.integral_talentiProfile_rpow_mul_talentiDilMode`:
  pointwise parameter derivatives of `talentiBubble` and vanishing of the tangent moments against
  `V^{p*-1}`.
* `TauCeti.integrable_talentiProfile_rpow_sub_one_mul`,
  `TauCeti.continuousOn_integral_talentiBubble_mul`,
  `TauCeti.hasDerivAt_integral_talentiBubble_lam`,
  `TauCeti.hasDerivAt_integral_talentiBubble_coord`:
  continuity and parametric differentiability under the integral sign for `∫ U_{1,lam,y₀}^{p*-1} f`
  with `f ∈ L^{p*}(ℝⁿ)` and `2 < sobolevConjugate n p`.
* `TauCeti.talentiBubble_eq_talentiProfile_iff`,
  `TauCeti.talentiVariational_profile_strict_min`:
  uniqueness of bubble parameters and strict global minimum of `Φ_V` at `(1, 1, 0)`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

section TalentiVariational

/-- Pointwise bound
`|talentiDilMode p y| ≤ ((n - p) / p + (n - p) / (p - 1)) * talentiProfile p y`. -/
theorem abs_talentiDilMode_le_mul_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (y : EuclideanSpace ℝ (Fin n)) :
    |talentiDilMode p y| ≤
      (((n : ℝ) - p) / p + ((n : ℝ) - p) / (p - 1)) * talentiProfile p y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hVnn : 0 ≤ talentiProfile p y := talentiProfile_nonneg hp hpn y
  have hr_nn : 0 ≤ ‖y‖ := norm_nonneg y
  have h1r : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr_nn _)
  have hrad : ‖y‖ * |talentiRadialDeriv n p ‖y‖| ≤
      (((n : ℝ) - p) / (p - 1)) * talentiProfile p y := by
    rw [abs_talentiRadialDeriv_eq hp hpn hr_nn, talentiProfile_def, talentiRaw_def]
    have hpow : ‖y‖ * ‖y‖ ^ (1 / (p - 1)) = ‖y‖ ^ (p / (p - 1)) := by
      rcases eq_or_ne ‖y‖ 0 with h0 | hne
      · simp [h0, Real.zero_rpow (div_pos hp0 hp1).ne']
      · have hexp_ne : (1 : ℝ) + 1 / (p - 1) ≠ 0 := by linarith [div_pos one_pos hp1]
        rw [← Real.rpow_one_add' hr_nn hexp_ne]
        congr 1; field_simp [hp1.ne']; ring
    have hexp : (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) =
        (1 + ‖y‖ ^ (p / (p - 1)))⁻¹ * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) := by
      have hsplit : -(n : ℝ) / p = -1 + -((n : ℝ) - p) / p := by field_simp [hp0.ne']; ring
      rw [hsplit, Real.rpow_add h1r, Real.rpow_neg_one]
    have hfrac : ‖y‖ ^ (p / (p - 1)) * (1 + ‖y‖ ^ (p / (p - 1)))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ h1r, one_mul]; linarith
    have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
    calc ‖y‖ * (talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ (1 / (p - 1)) *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p))
        = talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * (‖y‖ * ‖y‖ ^ (1 / (p - 1))) *
            ((1 + ‖y‖ ^ (p / (p - 1)))⁻¹ *
              (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)) := by
          rw [hexp]; ring
      _ = (((n : ℝ) - p) / (p - 1)) * (talentiNormConst n p *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)) *
            (‖y‖ ^ (p / (p - 1)) * (1 + ‖y‖ ^ (p / (p - 1)))⁻¹) := by
          rw [hpow]; ring
      _ ≤ (((n : ℝ) - p) / (p - 1)) * (talentiNormConst n p *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)) * 1 := by
          gcongr
      _ = _ := mul_one _
  rw [talentiDilMode_def]
  calc |(((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * talentiRadialDeriv n p ‖y‖|
      ≤ |(((n : ℝ) - p) / p) * talentiProfile p y| + |‖y‖ * talentiRadialDeriv n p ‖y‖| :=
        abs_add_le _ _
    _ = (((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * |talentiRadialDeriv n p ‖y‖| := by
        rw [abs_of_nonneg (mul_nonneg (div_nonneg hnp.le hp0.le) hVnn), abs_mul,
          abs_of_nonneg hr_nn]
    _ ≤ (((n : ℝ) - p) / p) * talentiProfile p y +
          (((n : ℝ) - p) / (p - 1)) * talentiProfile p y := add_le_add le_rfl hrad
    _ = _ := by ring

/-- Pointwise bound `|talentiTransMode p i y| ≤ ((n - p) / (p - 1)) * talentiProfile p y`. -/
theorem abs_talentiTransMode_le_mul_talentiProfile {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    |talentiTransMode p i y| ≤ (((n : ℝ) - p) / (p - 1)) * talentiProfile p y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hr_nn : 0 ≤ ‖y‖ := norm_nonneg y
  have h1r : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr_nn _)
  have hstep1 : |talentiTransMode p i y| ≤ |talentiRadialDeriv n p ‖y‖| := by
    rw [talentiTransMode_eq_neg_inner_gradient hp i y, abs_neg,
      ← norm_gradient_talentiProfile hp hpn]
    calc |⟪gradient (talentiProfile p) y, EuclideanSpace.single i 1⟫|
        ≤ ‖gradient (talentiProfile p) y‖ * ‖(EuclideanSpace.single i (1 : ℝ) :
            EuclideanSpace ℝ (Fin n))‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient (talentiProfile p) y‖ := by simp
  have hfrac : ‖y‖ ^ (1 / (p - 1)) ≤ 1 + ‖y‖ ^ (p / (p - 1)) := by
    rcases le_total ‖y‖ 1 with h1 | h1
    · have : ‖y‖ ^ (1 / (p - 1)) ≤ 1 :=
        Real.rpow_le_one hr_nn h1 (div_nonneg zero_le_one hp1.le)
      linarith [Real.rpow_nonneg hr_nn (p / (p - 1))]
    · have : ‖y‖ ^ (1 / (p - 1)) ≤ ‖y‖ ^ (p / (p - 1)) :=
        Real.rpow_le_rpow_of_exponent_le h1 (div_le_div_of_nonneg_right hp.le hp1.le)
      linarith
  have hstep2 : |talentiRadialDeriv n p ‖y‖| ≤ (((n : ℝ) - p) / (p - 1)) * talentiProfile p y := by
    rw [abs_talentiRadialDeriv_eq hp hpn hr_nn, talentiProfile_def, talentiRaw_def]
    have hexp : (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) =
        (1 + ‖y‖ ^ (p / (p - 1)))⁻¹ * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) := by
      have hsplit : -(n : ℝ) / p = -1 + -((n : ℝ) - p) / p := by field_simp [hp0.ne']; ring
      rw [hsplit, Real.rpow_add h1r, Real.rpow_neg_one]
    have hfr : ‖y‖ ^ (1 / (p - 1)) * (1 + ‖y‖ ^ (p / (p - 1)))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ h1r, one_mul]; exact hfrac
    have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
    calc talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ (1 / (p - 1)) *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p)
        = (((n : ℝ) - p) / (p - 1)) * (talentiNormConst n p *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)) *
            (‖y‖ ^ (1 / (p - 1)) * (1 + ‖y‖ ^ (p / (p - 1)))⁻¹) := by
          rw [hexp]; ring
      _ ≤ (((n : ℝ) - p) / (p - 1)) * (talentiNormConst n p *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)) * 1 := by gcongr
      _ = _ := mul_one _
  exact hstep1.trans hstep2

/-- Uniform pointwise domination of `talentiBubble p 1 lam y₀` by a constant multiple of
`talentiProfile p` on any compact parameter range `lam₁ ≤ lam ≤ lam₂`, `‖y₀‖ ≤ R₀`. -/
theorem exists_talentiBubble_le_mul_talentiProfile {n : ℕ} {p lam₁ lam₂ R₀ : ℝ}
    (hp : 1 < p) (hpn : p < n) (hlam₁ : 0 < lam₁) :
    ∃ C > 0, ∀ lam y₀ (y : EuclideanSpace ℝ (Fin n)),
      lam₁ ≤ lam → lam ≤ lam₂ → ‖y₀‖ ≤ R₀ →
        talentiBubble p 1 lam y₀ y ≤ C * talentiProfile p y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hq : 0 < p / (p - 1) := div_pos hp0 hp1
  let M : ℝ := max (max lam₂ 1) (max R₀ 0 + 1)
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMlam : lam₂ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMR : R₀ + 1 ≤ M := by
    calc R₀ + 1 ≤ max R₀ 0 + 1 := add_le_add (le_max_left _ _) le_rfl
      _ ≤ M := le_max_right _ _
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  let K : ℝ := 1 + (2 * M) ^ (p / (p - 1))
  have hK1 : 1 ≤ K := by
    dsimp [K]
    linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) (p / (p - 1))]
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  let C : ℝ := lam₁ ^ (-((n : ℝ) - p) / p) * K ^ (((n : ℝ) - p) / p)
  refine ⟨C, by positivity, fun lam y₀ y hlo hhi hy₀ ↦ ?_⟩
  have hlam : 0 < lam := hlam₁.trans_le hlo
  set z := lam⁻¹ • (y - y₀)
  have hy_le : ‖y‖ ≤ lam * ‖z‖ + ‖y₀‖ := by
    have hEq : y = lam • z + y₀ := by simp [z, smul_smul, mul_inv_cancel₀ hlam.ne']
    calc ‖y‖ = ‖lam • z + y₀‖ := by rw [← hEq]
      _ ≤ ‖lam • z‖ + ‖y₀‖ := norm_add_le _ _
      _ = lam * ‖z‖ + ‖y₀‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
  have h1y : 1 + ‖y‖ ^ (p / (p - 1)) ≤ K * (1 + ‖z‖ ^ (p / (p - 1))) := by
    have hlin : ‖y‖ ≤ M * (1 + ‖z‖) := by
      have : lam * ‖z‖ + ‖y₀‖ ≤ M * ‖z‖ + M := by
        nlinarith [norm_nonneg z, hhi.trans hMlam, hy₀, hMR]
      linarith
    have hpow : ‖y‖ ^ (p / (p - 1)) ≤ (2 * M) ^ (p / (p - 1)) * (1 + ‖z‖ ^ (p / (p - 1))) := by
      have hmax : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
        linarith [le_max_left (1 : ℝ) ‖z‖, le_max_right (1 : ℝ) ‖z‖]
      have h1 : ‖y‖ ^ (p / (p - 1)) ≤ (2 * M * max 1 ‖z‖) ^ (p / (p - 1)) :=
        Real.rpow_le_rpow (norm_nonneg y) (by nlinarith) hq.le
      have h2 : (max 1 ‖z‖) ^ (p / (p - 1)) ≤ 1 + ‖z‖ ^ (p / (p - 1)) := by
        rcases le_total 1 ‖z‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, Real.one_rpow]
          linarith [Real.rpow_nonneg (norm_nonneg z) (p / (p - 1))]
      rw [Real.mul_rpow (by positivity) (le_trans zero_le_one (le_max_left 1 ‖z‖))] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hz_nn : 0 ≤ ‖z‖ ^ (p / (p - 1)) := Real.rpow_nonneg (norm_nonneg z) _
    dsimp only [K]; nlinarith
  have h1z_pos : 0 < 1 + ‖z‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg z) _)
  have h1y_pos : 0 < 1 + ‖y‖ ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _)
  have hraw : talentiRaw n p ‖z‖ ≤ K ^ (((n : ℝ) - p) / p) * talentiRaw n p ‖y‖ := by
    rw [talentiRaw_def, talentiRaw_def]
    have hinv : (K * (1 + ‖z‖ ^ (p / (p - 1)))) ^ (-((n : ℝ) - p) / p) ≤
        (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) := by
      have hneg : -((n : ℝ) - p) / p ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hnp.le hp0.le)
      exact Real.rpow_le_rpow_of_nonpos h1y_pos h1y hneg
    rw [Real.mul_rpow hK0.le h1z_pos.le] at hinv
    have hcancel : K ^ (((n : ℝ) - p) / p) * K ^ (-((n : ℝ) - p) / p) = 1 := by
      rw [← Real.rpow_add hK0, show ((n : ℝ) - p) / p + -((n : ℝ) - p) / p = 0 by ring,
        Real.rpow_zero]
    calc (1 + ‖z‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)
        = K ^ (((n : ℝ) - p) / p) *
            (K ^ (-((n : ℝ) - p) / p) *
              (1 + ‖z‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p)) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ K ^ (((n : ℝ) - p) / p) * (1 + ‖y‖ ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
  have hlam_pow : lam ^ (-((n : ℝ) - p) / p) ≤ lam₁ ^ (-((n : ℝ) - p) / p) :=
    Real.rpow_le_rpow_of_nonpos hlam₁ hlo
      (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hnp.le hp0.le))
  rw [talentiBubble_def, one_mul, talentiProfile_def, talentiProfile_def]
  have hκ : 0 ≤ talentiNormConst n p := (talentiNormConst_pos hp hpn).le
  have hraw_z_nn : 0 ≤ talentiRaw n p ‖z‖ := (talentiRaw_pos n p (norm_nonneg z)).le
  calc lam ^ (-((n : ℝ) - p) / p) * (talentiNormConst n p * talentiRaw n p ‖z‖)
      ≤ lam₁ ^ (-((n : ℝ) - p) / p) *
          (talentiNormConst n p * (K ^ (((n : ℝ) - p) / p) * talentiRaw n p ‖y‖)) :=
        mul_le_mul hlam_pow (mul_le_mul_of_nonneg_left hraw hκ) (mul_nonneg hκ hraw_z_nn)
          (Real.rpow_nonneg hlam₁.le _)
    _ = C * (talentiNormConst n p * talentiRaw n p ‖y‖) := by dsimp only [C]; ring

/-- Pointwise derivative of `lam ↦ talentiBubble p 1 lam y₀ y` for `lam > 0`. -/
theorem hasDerivAt_talentiBubble_lam {n : ℕ} {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (y₀ y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ talentiBubble p 1 s y₀ y)
      (-(lam⁻¹ * lam ^ (-((n : ℝ) - p) / p) * talentiDilMode p (lam⁻¹ • (y - y₀)))) lam := by
  let α : ℝ := -((n : ℝ) - p) / p
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * lam ^ (α - 1)) lam :=
    Real.hasDerivAt_rpow_const (Or.inl hlam.ne')
  have hd_inv : HasDerivAt (fun s : ℝ ↦ s⁻¹ • (y - y₀)) ((-(lam ^ 2)⁻¹) • (y - y₀)) lam :=
    (hasDerivAt_inv hlam.ne').smul_const (y - y₀)
  have hd_prof := hasFDerivAt_talentiProfile hp (lam⁻¹ • (y - y₀))
  have hd_V : HasDerivAt (fun s : ℝ ↦ talentiProfile p (s⁻¹ • (y - y₀)))
      ((fderiv ℝ (talentiProfile p) (lam⁻¹ • (y - y₀))) ((-(lam ^ 2)⁻¹) • (y - y₀))) lam := by
    rw [hd_prof.fderiv]
    exact hd_prof.comp_hasDerivAt lam hd_inv
  have hprod : HasDerivAt (fun s : ℝ ↦ s ^ α * talentiProfile p (s⁻¹ • (y - y₀)))
      (α * lam ^ (α - 1) * talentiProfile p (lam⁻¹ • (y - y₀)) +
        lam ^ α * (fderiv ℝ (talentiProfile p) (lam⁻¹ • (y - y₀)))
          ((-(lam ^ 2)⁻¹) • (y - y₀))) lam :=
    hd1.mul hd_V
  have hfun : (fun s : ℝ ↦ talentiBubble p 1 s y₀ y) =
      fun s : ℝ ↦ s ^ α * talentiProfile p (s⁻¹ • (y - y₀)) := by
    ext s; simp [talentiBubble_def, α]
  rw [hfun]
  refine hprod.congr_deriv ?_
  set z := lam⁻¹ • (y - y₀)
  have hfd_z : (fderiv ℝ (talentiProfile p) z) z = ‖z‖ * talentiRadialDeriv n p ‖z‖ := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    by_cases hz : z = 0
    · simp [hz]
    · rw [gradient_talentiProfile_of_ne hp hz, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      field_simp [hz0]
  have hsmul : (-(lam ^ 2)⁻¹) • (y - y₀) = (-lam⁻¹) • z := by
    dsimp only [z]; rw [smul_smul]; congr 1; field_simp [hlam.ne']
  have hpow : lam ^ (α - 1) = lam⁻¹ * lam ^ α := by
    rw [sub_eq_add_neg, Real.rpow_add hlam, Real.rpow_neg_one, mul_comm]
  rw [hsmul, map_smul, smul_eq_mul, hfd_z, hpow, talentiDilMode_def]
  dsimp only [α]; ring

/-- Pointwise derivative of `t ↦ talentiBubble p 1 lam (y₀ + t • e_i) y` at any `t : ℝ`. -/
theorem hasDerivAt_talentiBubble_coord {n : ℕ} {p : ℝ} (hp : 1 < p) (lam : ℝ)
    (y₀ y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ talentiBubble p 1 lam (y₀ + s • EuclideanSpace.single i 1) y)
      (lam⁻¹ * lam ^ (-((n : ℝ) - p) / p) *
        talentiTransMode p i (lam⁻¹ • (y - (y₀ + t • EuclideanSpace.single i 1)))) t := by
  let E := EuclideanSpace ℝ (Fin n)
  let e_i : E := EuclideanSpace.single i 1
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight ((-lam⁻¹) • e_i)
  have harg : HasDerivAt (fun s : ℝ ↦ lam⁻¹ • (y - (y₀ + s • e_i))) ((-lam⁻¹) • e_i) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ lam⁻¹ • (y - y₀) + L s) (L 1) t := by
      simpa using L.hasDerivAt.const_add (lam⁻¹ • (y - y₀))
    refine (hlin.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · dsimp only [L]
      rw [sub_add_eq_sub_sub, smul_sub, smulRight_apply, id_apply, neg_smul, smul_neg,
        smul_smul, smul_smul, mul_comm lam⁻¹ s, sub_eq_add_neg]
    · simp [L]
  have hd_prof := hasFDerivAt_talentiProfile hp (lam⁻¹ • (y - (y₀ + t • e_i)))
  have hV : HasDerivAt (fun s : ℝ ↦ talentiProfile p (lam⁻¹ • (y - (y₀ + s • e_i))))
      ((fderiv ℝ (talentiProfile p) (lam⁻¹ • (y - (y₀ + t • e_i)))) ((-lam⁻¹) • e_i)) t := by
    rw [hd_prof.fderiv]
    exact hd_prof.comp_hasDerivAt t harg
  have hfun : (fun s : ℝ ↦ talentiBubble p 1 lam (y₀ + s • e_i) y) =
      fun s : ℝ ↦ lam ^ (-((n : ℝ) - p) / p) *
        talentiProfile p (lam⁻¹ • (y - (y₀ + s • e_i))) := by
    ext s; simp [talentiBubble_def]
  rw [hfun]
  refine (hV.const_mul (lam ^ (-((n : ℝ) - p) / p))).congr_deriv ?_
  simp only [map_smul, smul_eq_mul]
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
    talentiTransMode_eq_neg_inner_gradient hp i]
  ring

/-- `∫ V^{p* - 1} * talentiTransMode p i = 0` by oddness under reflection `y ↦ -y`. -/
theorem integral_talentiProfile_rpow_mul_talentiTransMode {n : ℕ} (p : ℝ) (i : Fin n) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 1) * talentiTransMode p i y = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let F : E → ℝ := fun y ↦ talentiProfile p y ^ (sobolevConjugate n p - 1) * talentiTransMode p i y
  have hodd : ∀ y : E, F (-y) = -F y := fun y ↦ by
    dsimp only [F]
    rw [talentiProfile_neg, talentiTransMode_def, talentiTransMode_def, norm_neg, PiLp.neg_apply]
    ring
  have heq : ∫ y : E, F (-y) = ∫ y : E, F y := integral_neg_eq_self F volume
  have hneg : ∫ y : E, F (-y) = -(∫ y : E, F y) := by
    simp_rw [hodd, integral_neg]
  linarith

/-- `∫ V^{p* - 1} * talentiDilMode p = 0`, obtained by differentiating
`lam ↦ ∫ U_{1,lam,0}^{p*} = 1` at `lam = 1`. -/
theorem integral_talentiProfile_rpow_mul_talentiDilMode {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 1) * talentiDilMode p y = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hps1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hps0 : 0 < sobolevConjugate n p := zero_lt_one.trans hps1
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_talentiBubble_le_mul_talentiProfile (n := n) (p := p)
    (lam₁ := 1 / 2) (lam₂ := 2) (R₀ := 0) hp hpn (by norm_num)
  let M_dil : ℝ := ((n : ℝ) - p) / p + ((n : ℝ) - p) / (p - 1)
  have hM_dil_pos : 0 < M_dil := by positivity
  let F : ℝ → E → ℝ := fun lam y ↦ talentiBubble p 1 lam 0 y ^ sobolevConjugate n p
  let F' : ℝ → E → ℝ := fun lam y ↦
    sobolevConjugate n p * talentiBubble p 1 lam 0 y ^ (sobolevConjugate n p - 1) *
      (-(lam⁻¹ * lam ^ (-((n : ℝ) - p) / p) * talentiDilMode p (lam⁻¹ • (y - 0))))
  let bound : E → ℝ := fun y ↦
    (sobolevConjugate n p * 2 * M_dil * C₀ ^ sobolevConjugate n p) *
      talentiProfile p y ^ sobolevConjugate n p
  have hF_deriv : ∀ lam ∈ ball (1 : ℝ) (1 / 2), ∀ y : E,
      HasDerivAt (fun s ↦ F s y) (F' lam y) lam := by
    intro lam hlam y
    have hlam_pos : 0 < lam := by
      have := mem_ball_iff_norm.mp hlam
      rw [Real.norm_eq_abs, abs_lt] at this; linarith
    have hU_pos : 0 < talentiBubble p 1 lam 0 y := talentiBubble_pos hp hpn one_pos hlam_pos 0 y
    have h1 := (hasDerivAt_talentiBubble_lam hp hlam_pos 0 y).rpow_const
      (p := sobolevConjugate n p) (Or.inl hU_pos.ne')
    refine h1.congr_deriv ?_
    dsimp only [F']; ring
  have hF_bound : ∀ y : E, ∀ lam ∈ ball (1 : ℝ) (1 / 2), ‖F' lam y‖ ≤ bound y := by
    intro y lam hlam
    have hdist := mem_ball_iff_norm.mp hlam
    rw [Real.norm_eq_abs, abs_lt] at hdist
    have hlo : 1 / 2 ≤ lam := by linarith
    have hhi : lam ≤ 2 := by linarith
    have hlam_pos : 0 < lam := by linarith
    have hU_nn : 0 ≤ talentiBubble p 1 lam 0 y :=
      talentiBubble_nonneg hp hpn zero_le_one hlam_pos 0 y
    have hU_le : talentiBubble p 1 lam 0 y ≤ C₀ * talentiProfile p y :=
      hC₀ lam 0 y hlo hhi (by simp)
    have hdil : |talentiDilMode p (lam⁻¹ • (y - 0))| ≤ M_dil * talentiProfile p (lam⁻¹ • (y - 0)) :=
      abs_talentiDilMode_le_mul_talentiProfile hp hpn _
    have hU_eq : lam ^ (-((n : ℝ) - p) / p) * talentiProfile p (lam⁻¹ • (y - 0)) =
        talentiBubble p 1 lam 0 y := by simp [talentiBubble_def]
    have hlam_inv : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos two_pos]; linarith
    have hV_nn : 0 ≤ talentiProfile p y := talentiProfile_nonneg hp hpn y
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_mul, abs_mul,
      abs_of_pos hps0, abs_of_nonneg (Real.rpow_nonneg hU_nn _),
      abs_of_pos (inv_pos.mpr hlam_pos), abs_of_pos (Real.rpow_pos_of_pos hlam_pos _)]
    have hstep1 : lam ^ (-((n : ℝ) - p) / p) * |talentiDilMode p (lam⁻¹ • (y - 0))| ≤
        M_dil * talentiBubble p 1 lam 0 y := by
      calc lam ^ (-((n : ℝ) - p) / p) * |talentiDilMode p (lam⁻¹ • (y - 0))|
          ≤ lam ^ (-((n : ℝ) - p) / p) * (M_dil * talentiProfile p (lam⁻¹ • (y - 0))) :=
            mul_le_mul_of_nonneg_left hdil (Real.rpow_nonneg hlam_pos.le _)
        _ = M_dil * (lam ^ (-((n : ℝ) - p) / p) * talentiProfile p (lam⁻¹ • (y - 0))) := by ring
        _ = M_dil * talentiBubble p 1 lam 0 y := by rw [hU_eq]
    have hU_pow : talentiBubble p 1 lam 0 y ^ (sobolevConjugate n p - 1) *
        talentiBubble p 1 lam 0 y = talentiBubble p 1 lam 0 y ^ sobolevConjugate n p := by
      have hU_pos : 0 < talentiBubble p 1 lam 0 y := talentiBubble_pos hp hpn one_pos hlam_pos 0 y
      rw [← Real.rpow_add_one hU_pos.ne']; congr 1; ring
    have hUp_le : talentiBubble p 1 lam 0 y ^ sobolevConjugate n p ≤
        C₀ ^ sobolevConjugate n p * talentiProfile p y ^ sobolevConjugate n p := by
      rw [← Real.mul_rpow hC₀_pos.le hV_nn]
      exact Real.rpow_le_rpow hU_nn hU_le hps0.le
    calc sobolevConjugate n p * talentiBubble p 1 lam 0 y ^ (sobolevConjugate n p - 1) *
            (lam⁻¹ * lam ^ (-((n : ℝ) - p) / p) * |talentiDilMode p (lam⁻¹ • (y - 0))|)
        = sobolevConjugate n p * lam⁻¹ *
            talentiBubble p 1 lam 0 y ^ (sobolevConjugate n p - 1) *
            (lam ^ (-((n : ℝ) - p) / p) * |talentiDilMode p (lam⁻¹ • (y - 0))|) := by ring
      _ ≤ sobolevConjugate n p * 2 *
            talentiBubble p 1 lam 0 y ^ (sobolevConjugate n p - 1) *
            (M_dil * talentiBubble p 1 lam 0 y) := by
          gcongr
      _ = sobolevConjugate n p * 2 * M_dil *
            (talentiBubble p 1 lam 0 y ^ (sobolevConjugate n p - 1) *
              talentiBubble p 1 lam 0 y) := by ring
      _ = sobolevConjugate n p * 2 * M_dil * talentiBubble p 1 lam 0 y ^ sobolevConjugate n p := by
          rw [hU_pow]
      _ ≤ sobolevConjugate n p * 2 * M_dil *
            (C₀ ^ sobolevConjugate n p * talentiProfile p y ^ sobolevConjugate n p) := by gcongr
      _ = (sobolevConjugate n p * 2 * M_dil * C₀ ^ sobolevConjugate n p) *
            talentiProfile p y ^ sobolevConjugate n p := by ring
  have hF_meas : ∀ᶠ lam in 𝓝 (1 : ℝ), AEStronglyMeasurable (F lam) volume :=
    Eventually.of_forall fun lam ↦
      ((contDiff_talentiBubble hp 1 lam 0).continuous.rpow_const
        fun _ ↦ Or.inr hps0.le).aestronglyMeasurable
  have hF1_int : Integrable (F 1) volume := by
    refine (integrable_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn).congr
      (ae_of_all _ fun y ↦ ?_)
    simp [F, talentiBubble_one_one_zero]
  have hF'1_meas : AEStronglyMeasurable (F' 1) volume := by
    have hcont : Continuous (F' 1) := by
      have h1 : Continuous (fun y : E ↦ talentiBubble p 1 1 0 y ^ (sobolevConjugate n p - 1)) :=
        (contDiff_talentiBubble hp 1 1 0).continuous.rpow_const
          fun _ ↦ Or.inr (sub_nonneg.mpr hps1.le)
      have h2 : Continuous (fun y : E ↦ talentiDilMode p ((1 : ℝ)⁻¹ • (y - 0))) := by
        have hV' : Continuous (fun y : E ↦ talentiRadialDeriv n p ‖y‖) := by
          have : (fun y : E ↦ talentiRadialDeriv n p ‖y‖) =
              fun y : E ↦ -‖gradient (talentiProfile p) y‖ := by
            ext y
            rw [norm_gradient_talentiProfile hp hpn y]
            by_cases hy : y = 0
            · simp [hy, talentiRadialDeriv_zero n hp]
            · rw [abs_of_neg (talentiRadialDeriv_neg hp hpn (norm_pos_iff.mpr hy)), neg_neg]
          rw [this]
          exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)).norm.neg
        have hdil_c : Continuous (talentiDilMode (n := n) p) := by
          rw [show (talentiDilMode (n := n) p) = fun y ↦
            (((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * talentiRadialDeriv n p ‖y‖ from
            funext (talentiDilMode_def p)]
          exact (continuous_const.mul (contDiff_talentiProfile hp).continuous).add
            (continuous_norm.mul hV')
        exact hdil_c.comp (by fun_prop)
      dsimp only [F']
      fun_prop
    exact hcont.aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn).const_mul _
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 1 (by norm_num)) hF_meas hF1_int hF'1_meas
    (ae_of_all _ hF_bound) hbound_int (ae_of_all _ fun y lam hlam ↦ hF_deriv lam hlam y)).2
  have hconst : (fun lam : ℝ ↦ ∫ y : E, F lam y) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
    have hlam_pos : 0 < lam := by
      have := mem_ball_iff_norm.mp hlam
      rw [Real.norm_eq_abs, abs_lt] at this; linarith
    have := integral_talentiBubble_rpow_sobolevConjugate (n := n) hp hpn zero_le_one hlam_pos 0
    simpa [F] using this
  have hzero : ∫ y : E, F' 1 y = 0 :=
    (hderiv.congr_of_eventuallyEq hconst.symm).unique (hasDerivAt_const (1 : ℝ) (1 : ℝ))
  have hF'1_eq : (fun y : E ↦ F' 1 y) = fun y : E ↦
      -(sobolevConjugate n p) * (talentiProfile p y ^ (sobolevConjugate n p - 1) *
        talentiDilMode p y) := by
    ext y
    simp only [F', talentiBubble_one_one_zero, inv_one, Real.one_rpow, one_mul, sub_zero, one_smul]
    ring
  rw [hF'1_eq, integral_const_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr hps0.ne')

/-- Integrability of `talentiProfile p ^ (p* - 1) * g` for `g ∈ L^{p*}(ℝⁿ)` (`1 < p < n`). -/
theorem integrable_talentiProfile_rpow_sub_one_mul {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (sobolevConjugate n p)) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      talentiProfile p y ^ (sobolevConjugate n p - 1) * g y) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let qsE := ENNReal.ofReal (sobolevConjugate n p / (sobolevConjugate n p - 1))
  have hps1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  have hqs_fact : Fact ((1 : ℝ≥0∞) ≤ qsE) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by
      rw [le_div_iff₀ hps_sub]; linarith)⟩
  have hconj : qsE.HolderConjugate psE := (holderConjugate_ofReal_div_sub_one hps1).symm
  have hV_mem := memLp_talentiProfile_rpow_sub_one (n := n) hp hpn
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have h1 : Integrable (fun y : E ↦ B ((hV_mem.toLp _) y) ((hg.toLp g) y)) volume :=
    L1.integrable_coeFn (B.holderL volume qsE psE 1 (hV_mem.toLp _) (hg.toLp g))
      |>.congr (B.coeFn_holder (hV_mem.toLp _) (hg.toLp g))
  refine h1.congr ?_
  filter_upwards [hV_mem.coeFn_toLp, hg.coeFn_toLp] with y hy1 hy2
  dsimp only [B]
  rw [ContinuousLinearMap.mul_apply', hy1, hy2]

/-- For `f ∈ L^{p*}(ℝⁿ)` (`1 < p < n`), the integral `∫ U_{1,lam,y₀}^{p*-1} f` is continuous on
`(0, ∞) × ℝⁿ`. -/
theorem continuousOn_integral_talentiBubble_mul {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal (sobolevConjugate n p)) volume) :
    ContinuousOn (fun θ : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n),
          talentiBubble p 1 θ.1 θ.2 y ^ (sobolevConjugate n p - 1) * f y)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hps1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  have hVf_int : Integrable (fun y : E ↦
      talentiProfile p y ^ (sobolevConjugate n p - 1) * |f y|) volume :=
    integrable_talentiProfile_rpow_sub_one_mul hp hpn hf.abs
  intro θ₀ hθ₀
  have hlam₀ : 0 < θ₀.1 := hθ₀.1
  let lam₁ : ℝ := θ₀.1 / 2
  let lam₂ : ℝ := 2 * θ₀.1
  let R₀ : ℝ := ‖θ₀.2‖ + 1
  obtain ⟨C, hC_pos, hC⟩ := exists_talentiBubble_le_mul_talentiProfile (n := n) (p := p)
    (lam₁ := lam₁) (lam₂ := lam₂) (R₀ := R₀) hp hpn (half_pos hlam₀)
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (F := fun θ : ℝ × E ↦ fun y : E ↦
      talentiBubble p 1 θ.1 θ.2 y ^ (sobolevConjugate n p - 1) * f y)
    (bound := fun y : E ↦ C ^ (sobolevConjugate n p - 1) *
      (talentiProfile p y ^ (sobolevConjugate n p - 1) * |f y|)) ?_ ?_ (hVf_int.const_mul _) ?_
  · exact Eventually.of_forall fun θ ↦
      ((contDiff_talentiBubble hp 1 θ.1 θ.2).continuous.rpow_const fun _ ↦
        Or.inr hps_sub.le).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · have hnhds : (Ioo lam₁ lam₂ ×ˢ ball θ₀.2 1) ∈ 𝓝 θ₀ :=
      prod_mem_nhds (Ioo_mem_nhds (half_lt_self hlam₀) (by dsimp [lam₂]; linarith))
        (ball_mem_nhds θ₀.2 one_pos)
    filter_upwards [hnhds] with θ hθ
    refine ae_of_all _ fun y ↦ ?_
    have hlo : lam₁ ≤ θ.1 := hθ.1.1.le
    have hhi : θ.1 ≤ lam₂ := hθ.1.2.le
    have hlam_pos : 0 < θ.1 := (half_pos hlam₀).trans_le hlo
    have hy₀ : ‖θ.2‖ ≤ R₀ := by
      have hd := mem_ball_iff_norm.mp hθ.2
      dsimp only [R₀]
      calc ‖θ.2‖ = ‖(θ.2 - θ₀.2) + θ₀.2‖ := by abel_nf
        _ ≤ ‖θ.2 - θ₀.2‖ + ‖θ₀.2‖ := norm_add_le _ _
        _ ≤ 1 + ‖θ₀.2‖ := by linarith
        _ = ‖θ₀.2‖ + 1 := by ring
    have hU_nn : 0 ≤ talentiBubble p 1 θ.1 θ.2 y :=
      talentiBubble_nonneg hp hpn zero_le_one hlam_pos θ.2 y
    have hV_nn : 0 ≤ talentiProfile p y := talentiProfile_nonneg hp hpn y
    have hle := Real.rpow_le_rpow hU_nn (hC θ.1 θ.2 y hlo hhi hy₀) hps_sub.le
    rw [Real.mul_rpow hC_pos.le hV_nn] at hle
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hU_nn _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  · refine ae_of_all _ fun y ↦ ContinuousAt.mul ?_ continuousAt_const
    have hcont_U : ContinuousAt (fun θ : ℝ × E ↦ talentiBubble p 1 θ.1 θ.2 y) θ₀ := by
      have hsub : ContinuousAt (fun θ : ℝ × E ↦ θ.1⁻¹ • (y - θ.2)) θ₀ :=
        (continuousAt_fst.inv₀ hlam₀.ne').smul (continuousAt_const.sub continuousAt_snd)
      have hpow : ContinuousAt (fun θ : ℝ × E ↦ θ.1 ^ (-((n : ℝ) - p) / p)) θ₀ :=
        (Real.continuousAt_rpow_const θ₀.1 _ (Or.inl hlam₀.ne')).comp continuousAt_fst
      have hV : ContinuousAt (fun θ : ℝ × E ↦ talentiProfile p (θ.1⁻¹ • (y - θ.2))) θ₀ :=
        (contDiff_talentiProfile hp).continuous.continuousAt.comp hsub
      exact (hpow.mul hV).congr (Eventually.of_forall fun θ ↦ by simp [talentiBubble_def])
    exact hcont_U.rpow_const (Or.inr hps_sub.le)

/-- Derivative with respect to `lam` of `lam ↦ ∫ U_{1,lam,y₀}^{p*-1} f` for `f ∈ L^{p*}(ℝⁿ)`
when `2 < sobolevConjugate n p`. -/
theorem hasDerivAt_integral_talentiBubble_lam {n : ℕ} {p lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hps2 : 2 < sobolevConjugate n p) (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal (sobolevConjugate n p)) volume) :
    HasDerivAt (fun s : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 1) * f y)
      (-(sobolevConjugate n p - 1) * lam⁻¹ * ∫ y : EuclideanSpace ℝ (Fin n),
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
          (lam ^ (-((n : ℝ) - p) / p) * talentiDilMode p (lam⁻¹ • (y - y₀))) * f y) lam := by
  let E := EuclideanSpace ℝ (Fin n)
  have hps1 : 1 < sobolevConjugate n p := by linarith
  have hps_sub1 : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  have hps_sub2 : 0 < sobolevConjugate n p - 2 := sub_pos.mpr hps2
  have hVf_int : Integrable (fun y : E ↦
      talentiProfile p y ^ (sobolevConjugate n p - 1) * |f y|) volume :=
    integrable_talentiProfile_rpow_sub_one_mul hp hpn hf.abs
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_talentiBubble_le_mul_talentiProfile (n := n) (p := p)
    (lam₁ := lam / 2) (lam₂ := 2 * lam) (R₀ := ‖y₀‖) hp hpn (half_pos hlam)
  let M_dil : ℝ := ((n : ℝ) - p) / p + ((n : ℝ) - p) / (p - 1)
  have hM_dil_pos : 0 < M_dil := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
    positivity
  let F : ℝ → E → ℝ := fun s y ↦ talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 1) * f y
  let F' : ℝ → E → ℝ := fun s y ↦
    ((sobolevConjugate n p - 1) * talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 2) *
      (-(s⁻¹ * s ^ (-((n : ℝ) - p) / p) * talentiDilMode p (s⁻¹ • (y - y₀))))) * f y
  let bound : E → ℝ := fun y ↦
    ((sobolevConjugate n p - 1) * (lam / 2)⁻¹ * M_dil * C₀ ^ (sobolevConjugate n p - 1)) *
      (talentiProfile p y ^ (sobolevConjugate n p - 1) * |f y|)
  have hF_deriv : ∀ s ∈ ball lam (lam / 2), ∀ y : E, HasDerivAt (fun t ↦ F t y) (F' s y) s := by
    intro s hs y
    have hs_pos : 0 < s := by
      have := mem_ball_iff_norm.mp hs; rw [Real.norm_eq_abs, abs_lt] at this; linarith
    have hU_pos : 0 < talentiBubble p 1 s y₀ y := talentiBubble_pos hp hpn one_pos hs_pos y₀ y
    have h1 := ((hasDerivAt_talentiBubble_lam hp hs_pos y₀ y).rpow_const
      (p := sobolevConjugate n p - 1) (Or.inl hU_pos.ne')).mul_const (f y)
    refine h1.congr_deriv ?_
    dsimp only [F']
    rw [show sobolevConjugate n p - 1 - 1 = sobolevConjugate n p - 2 by ring]
    ring
  have hF_bound : ∀ y : E, ∀ s ∈ ball lam (lam / 2), ‖F' s y‖ ≤ bound y := by
    intro y s hs
    have hdist := mem_ball_iff_norm.mp hs; rw [Real.norm_eq_abs, abs_lt] at hdist
    have hlo : lam / 2 ≤ s := by linarith
    have hhi : s ≤ 2 * lam := by linarith
    have hs_pos : 0 < s := (half_pos hlam).trans_le hlo
    have hU_pos : 0 < talentiBubble p 1 s y₀ y := talentiBubble_pos hp hpn one_pos hs_pos y₀ y
    have hU_le : talentiBubble p 1 s y₀ y ≤ C₀ * talentiProfile p y := hC₀ s y₀ y hlo hhi le_rfl
    have hdil := abs_talentiDilMode_le_mul_talentiProfile hp hpn (s⁻¹ • (y - y₀))
    have hU_eq : s ^ (-((n : ℝ) - p) / p) * talentiProfile p (s⁻¹ • (y - y₀)) =
        talentiBubble p 1 s y₀ y := by simp [talentiBubble_def]
    have hs_inv : s⁻¹ ≤ (lam / 2)⁻¹ := inv_anti₀ (half_pos hlam) hlo
    have hU_pow : talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 2) *
        talentiBubble p 1 s y₀ y = talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 1) := by
      rw [← Real.rpow_add_one hU_pos.ne']; congr 1; ring
    have hV_nn : 0 ≤ talentiProfile p y := talentiProfile_nonneg hp hpn y
    have hUp_le : talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 1) ≤
        C₀ ^ (sobolevConjugate n p - 1) * talentiProfile p y ^ (sobolevConjugate n p - 1) := by
      rw [← Real.mul_rpow hC₀_pos.le hV_nn]
      exact Real.rpow_le_rpow hU_pos.le hU_le hps_sub1.le
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_mul,
      abs_of_pos hps_sub1, abs_of_nonneg (Real.rpow_nonneg hU_pos.le _),
      abs_of_pos (inv_pos.mpr hs_pos), abs_of_pos (Real.rpow_pos_of_pos hs_pos _)]
    have hstep1 : s ^ (-((n : ℝ) - p) / p) * |talentiDilMode p (s⁻¹ • (y - y₀))| ≤
        M_dil * talentiBubble p 1 s y₀ y := by
      calc s ^ (-((n : ℝ) - p) / p) * |talentiDilMode p (s⁻¹ • (y - y₀))|
          ≤ s ^ (-((n : ℝ) - p) / p) * (M_dil * talentiProfile p (s⁻¹ • (y - y₀))) :=
            mul_le_mul_of_nonneg_left hdil (Real.rpow_nonneg hs_pos.le _)
        _ = M_dil * talentiBubble p 1 s y₀ y := by rw [← hU_eq]; ring
    calc (sobolevConjugate n p - 1) * talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 2) *
            (s⁻¹ * s ^ (-((n : ℝ) - p) / p) * |talentiDilMode p (s⁻¹ • (y - y₀))|) * |f y|
        = (sobolevConjugate n p - 1) * s⁻¹ *
            talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 2) *
            (s ^ (-((n : ℝ) - p) / p) * |talentiDilMode p (s⁻¹ • (y - y₀))|) * |f y| := by ring
      _ ≤ (sobolevConjugate n p - 1) * (lam / 2)⁻¹ *
            talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 2) *
            (M_dil * talentiBubble p 1 s y₀ y) * |f y| := by gcongr
      _ = (sobolevConjugate n p - 1) * (lam / 2)⁻¹ * M_dil *
            (talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 2) *
              talentiBubble p 1 s y₀ y) * |f y| := by ring
      _ = (sobolevConjugate n p - 1) * (lam / 2)⁻¹ * M_dil *
            talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 1) * |f y| := by rw [hU_pow]
      _ ≤ (sobolevConjugate n p - 1) * (lam / 2)⁻¹ * M_dil *
            (C₀ ^ (sobolevConjugate n p - 1) * talentiProfile p y ^ (sobolevConjugate n p - 1)) *
              |f y| := by gcongr
      _ = _ := by ring
  have hF_meas : ∀ᶠ s in 𝓝 lam, AEStronglyMeasurable (F s) volume :=
    Eventually.of_forall fun s ↦
      ((contDiff_talentiBubble hp 1 s y₀).continuous.rpow_const fun _ ↦
        Or.inr hps_sub1.le).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hF_int : Integrable (F lam) volume := by
    refine (hVf_int.const_mul (C₀ ^ (sobolevConjugate n p - 1))).mono'
      hF_meas.self_of_nhds (ae_of_all _ fun y ↦ ?_)
    have hU_nn : 0 ≤ talentiBubble p 1 lam y₀ y :=
      talentiBubble_nonneg hp hpn zero_le_one hlam y₀ y
    have hV_nn : 0 ≤ talentiProfile p y := talentiProfile_nonneg hp hpn y
    have hle := Real.rpow_le_rpow hU_nn
      (hC₀ lam y₀ y (by linarith) (by linarith) le_rfl) hps_sub1.le
    rw [Real.mul_rpow hC₀_pos.le hV_nn] at hle
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hU_nn _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' lam) volume := by
    have hV' : Continuous (fun y : E ↦ talentiRadialDeriv n p ‖y‖) := by
      have : (fun y : E ↦ talentiRadialDeriv n p ‖y‖) =
          fun y : E ↦ -‖gradient (talentiProfile p) y‖ := by
        ext y; rw [norm_gradient_talentiProfile hp hpn y]
        by_cases hy : y = 0
        · simp [hy, talentiRadialDeriv_zero n hp]
        · rw [abs_of_neg (talentiRadialDeriv_neg hp hpn (norm_pos_iff.mpr hy)), neg_neg]
      rw [this]
      exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)).norm.neg
    have hdil_c : Continuous (talentiDilMode (n := n) p) := by
      rw [show (talentiDilMode (n := n) p) = fun y ↦
        (((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * talentiRadialDeriv n p ‖y‖ from
        funext (talentiDilMode_def p)]
      exact (continuous_const.mul (contDiff_talentiProfile hp).continuous).add
        (continuous_norm.mul hV')
    have hcont : Continuous (fun y : E ↦
        (sobolevConjugate n p - 1) * talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
          (-(lam⁻¹ * lam ^ (-((n : ℝ) - p) / p) * talentiDilMode p (lam⁻¹ • (y - y₀))))) := by
      have h1 : Continuous (fun y : E ↦
          talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2)) :=
        (contDiff_talentiBubble hp 1 lam y₀).continuous.rpow_const fun _ ↦ Or.inr hps_sub2.le
      have h2 : Continuous (fun y : E ↦ talentiDilMode p (lam⁻¹ • (y - y₀))) :=
        hdil_c.comp (by fun_prop)
      fun_prop
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds lam (half_pos hlam)) hF_meas hF_int hF'_meas (ae_of_all _ hF_bound)
    (hVf_int.const_mul _) (ae_of_all _ fun y s hs ↦ hF_deriv s hs y)).2
  refine hderiv.congr_deriv ?_
  have hneg_mul : -(sobolevConjugate n p - 1) * lam⁻¹ *
      (∫ y : E, talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
        (lam ^ (-((n : ℝ) - p) / p) * talentiDilMode p (lam⁻¹ • (y - y₀))) * f y) =
      ∫ y : E, F' lam y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [F']; ring
  exact hneg_mul.symm

/-- Derivative with respect to coordinate shift `t ↦ y₀ + t • e_i` at `t = 0` of
`t ↦ ∫ U_{1,lam,y₀ + t • e_i}^{p*-1} f` for `f ∈ L^{p*}(ℝⁿ)` when `2 < sobolevConjugate n p`. -/
theorem hasDerivAt_integral_talentiBubble_coord {n : ℕ} {p lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hps2 : 2 < sobolevConjugate n p) (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal (sobolevConjugate n p)) volume) :
    HasDerivAt (fun t : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        talentiBubble p 1 lam (y₀ + t • EuclideanSpace.single i 1) y ^
          (sobolevConjugate n p - 1) * f y)
      ((sobolevConjugate n p - 1) * lam⁻¹ * ∫ y : EuclideanSpace ℝ (Fin n),
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
          (lam ^ (-((n : ℝ) - p) / p) * talentiTransMode p i (lam⁻¹ • (y - y₀))) * f y) 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hps1 : 1 < sobolevConjugate n p := by linarith
  have hps_sub1 : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  have hps_sub2 : 0 < sobolevConjugate n p - 2 := sub_pos.mpr hps2
  have hVf_int : Integrable (fun y : E ↦
      talentiProfile p y ^ (sobolevConjugate n p - 1) * |f y|) volume :=
    integrable_talentiProfile_rpow_sub_one_mul hp hpn hf.abs
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_talentiBubble_le_mul_talentiProfile (n := n) (p := p)
    (lam₁ := lam) (lam₂ := lam) (R₀ := ‖y₀‖ + 1) hp hpn hlam
  let M_tr : ℝ := ((n : ℝ) - p) / (p - 1)
  have hM_tr_pos : 0 < M_tr := div_pos (sub_pos.mpr hpn) (sub_pos.mpr hp)
  let e_i : E := EuclideanSpace.single i 1
  have he_i : ‖e_i‖ = 1 := by
    change ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1
    simp
  let F : ℝ → E → ℝ := fun t y ↦
    talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 1) * f y
  let F' : ℝ → E → ℝ := fun t y ↦
    ((sobolevConjugate n p - 1) *
      talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 2) *
      (lam⁻¹ * lam ^ (-((n : ℝ) - p) / p) *
        talentiTransMode p i (lam⁻¹ • (y - (y₀ + t • e_i))))) * f y
  let bound : E → ℝ := fun y ↦
    ((sobolevConjugate n p - 1) * lam⁻¹ * M_tr * C₀ ^ (sobolevConjugate n p - 1)) *
      (talentiProfile p y ^ (sobolevConjugate n p - 1) * |f y|)
  have hF_deriv : ∀ t ∈ ball (0 : ℝ) 1, ∀ y : E, HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    intro t _ y
    have hU_pos : 0 < talentiBubble p 1 lam (y₀ + t • e_i) y :=
      talentiBubble_pos hp hpn one_pos hlam (y₀ + t • e_i) y
    have harg := hasDerivAt_talentiBubble_coord hp lam y₀ y i t
    have h1 := (harg.rpow_const (p := sobolevConjugate n p - 1)
      (Or.inl hU_pos.ne')).mul_const (f y)
    refine h1.congr_deriv ?_
    dsimp only [F', e_i]
    rw [show sobolevConjugate n p - 1 - 1 = sobolevConjugate n p - 2 by ring]
    ring
  have hF_bound : ∀ y : E, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t y‖ ≤ bound y := by
    intro y t ht
    have ht1 : |t| < 1 := by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp ht
    have hy₀ : ‖y₀ + t • e_i‖ ≤ ‖y₀‖ + 1 := by
      calc ‖y₀ + t • e_i‖ ≤ ‖y₀‖ + ‖t • e_i‖ := norm_add_le _ _
        _ = ‖y₀‖ + |t| * 1 := by rw [norm_smul, Real.norm_eq_abs, he_i]
        _ ≤ ‖y₀‖ + 1 := by linarith
    have hU_pos : 0 < talentiBubble p 1 lam (y₀ + t • e_i) y :=
      talentiBubble_pos hp hpn one_pos hlam _ y
    have hU_le : talentiBubble p 1 lam (y₀ + t • e_i) y ≤ C₀ * talentiProfile p y :=
      hC₀ lam (y₀ + t • e_i) y le_rfl le_rfl hy₀
    have htr := abs_talentiTransMode_le_mul_talentiProfile hp hpn i (lam⁻¹ • (y - (y₀ + t • e_i)))
    have hU_eq : lam ^ (-((n : ℝ) - p) / p) * talentiProfile p (lam⁻¹ • (y - (y₀ + t • e_i))) =
        talentiBubble p 1 lam (y₀ + t • e_i) y := by simp [talentiBubble_def]
    have hU_pow : talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 2) *
        talentiBubble p 1 lam (y₀ + t • e_i) y =
        talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 1) := by
      rw [← Real.rpow_add_one hU_pos.ne']; congr 1; ring
    have hV_nn : 0 ≤ talentiProfile p y := talentiProfile_nonneg hp hpn y
    have hUp_le : talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 1) ≤
        C₀ ^ (sobolevConjugate n p - 1) * talentiProfile p y ^ (sobolevConjugate n p - 1) := by
      rw [← Real.mul_rpow hC₀_pos.le hV_nn]
      exact Real.rpow_le_rpow hU_pos.le hU_le hps_sub1.le
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos hps_sub1, abs_of_nonneg (Real.rpow_nonneg hU_pos.le _),
      abs_of_pos (inv_pos.mpr hlam), abs_of_pos (Real.rpow_pos_of_pos hlam _)]
    have hstep1 : lam ^ (-((n : ℝ) - p) / p) *
        |talentiTransMode p i (lam⁻¹ • (y - (y₀ + t • e_i)))| ≤
        M_tr * talentiBubble p 1 lam (y₀ + t • e_i) y := by
      calc lam ^ (-((n : ℝ) - p) / p) *
            |talentiTransMode p i (lam⁻¹ • (y - (y₀ + t • e_i)))|
          ≤ lam ^ (-((n : ℝ) - p) / p) *
              (M_tr * talentiProfile p (lam⁻¹ • (y - (y₀ + t • e_i)))) :=
            mul_le_mul_of_nonneg_left htr (Real.rpow_nonneg hlam.le _)
        _ = M_tr * talentiBubble p 1 lam (y₀ + t • e_i) y := by rw [← hU_eq]; ring
    calc (sobolevConjugate n p - 1) *
            talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 2) *
            (lam⁻¹ * lam ^ (-((n : ℝ) - p) / p) *
              |talentiTransMode p i (lam⁻¹ • (y - (y₀ + t • e_i)))|) * |f y|
        = (sobolevConjugate n p - 1) * lam⁻¹ *
            talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 2) *
            (lam ^ (-((n : ℝ) - p) / p) *
              |talentiTransMode p i (lam⁻¹ • (y - (y₀ + t • e_i)))|) * |f y| := by ring
      _ ≤ (sobolevConjugate n p - 1) * lam⁻¹ *
            talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 2) *
            (M_tr * talentiBubble p 1 lam (y₀ + t • e_i) y) * |f y| := by gcongr
      _ = (sobolevConjugate n p - 1) * lam⁻¹ * M_tr *
            (talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 2) *
              talentiBubble p 1 lam (y₀ + t • e_i) y) * |f y| := by ring
      _ = (sobolevConjugate n p - 1) * lam⁻¹ * M_tr *
            talentiBubble p 1 lam (y₀ + t • e_i) y ^ (sobolevConjugate n p - 1) * |f y| := by
          rw [hU_pow]
      _ ≤ (sobolevConjugate n p - 1) * lam⁻¹ * M_tr *
            (C₀ ^ (sobolevConjugate n p - 1) * talentiProfile p y ^ (sobolevConjugate n p - 1)) *
              |f y| := by gcongr
      _ = _ := by ring
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      ((contDiff_talentiBubble hp 1 lam (y₀ + t • e_i)).continuous.rpow_const fun _ ↦
        Or.inr hps_sub1.le).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    refine (hVf_int.const_mul (C₀ ^ (sobolevConjugate n p - 1))).mono'
      hF_meas.self_of_nhds (ae_of_all _ fun y ↦ ?_)
    have hU_nn : 0 ≤ talentiBubble p 1 lam (y₀ + (0 : ℝ) • e_i) y :=
      talentiBubble_nonneg hp hpn zero_le_one hlam _ y
    have hV_nn : 0 ≤ talentiProfile p y := talentiProfile_nonneg hp hpn y
    have hle := Real.rpow_le_rpow hU_nn
      (hC₀ lam (y₀ + (0 : ℝ) • e_i) y le_rfl le_rfl (by simp)) hps_sub1.le
    rw [Real.mul_rpow hC₀_pos.le hV_nn] at hle
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hU_nn _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hF'0_meas : AEStronglyMeasurable (F' 0) volume := by
    have htr_c : Continuous (talentiTransMode (n := n) p i) := by
      have : talentiTransMode (n := n) p i =
          fun y : E ↦ -⟪gradient (talentiProfile p) y, e_i⟫ :=
        funext fun y ↦ talentiTransMode_eq_neg_inner_gradient hp i y
      rw [this]
      exact (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)).inner continuous_const).neg
    have hcont : Continuous (fun y : E ↦
        (sobolevConjugate n p - 1) *
          talentiBubble p 1 lam (y₀ + (0 : ℝ) • e_i) y ^ (sobolevConjugate n p - 2) *
          (lam⁻¹ * lam ^ (-((n : ℝ) - p) / p) *
            talentiTransMode p i (lam⁻¹ • (y - (y₀ + (0 : ℝ) • e_i))))) := by
      have h1 : Continuous (fun y : E ↦
          talentiBubble p 1 lam (y₀ + (0 : ℝ) • e_i) y ^ (sobolevConjugate n p - 2)) :=
        (contDiff_talentiBubble hp 1 lam _).continuous.rpow_const fun _ ↦ Or.inr hps_sub2.le
      have h2 : Continuous (fun y : E ↦
          talentiTransMode p i (lam⁻¹ • (y - (y₀ + (0 : ℝ) • e_i)))) :=
        htr_c.comp (by fun_prop)
      fun_prop
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) one_pos)
    hF_meas hF0_int hF'0_meas (ae_of_all _ hF_bound)
    (hVf_int.const_mul _) (ae_of_all _ fun y t ht ↦ hF_deriv t ht y)).2
  refine hderiv.congr_deriv ?_
  have hmul : (sobolevConjugate n p - 1) * lam⁻¹ *
      (∫ y : E, talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
        (lam ^ (-((n : ℝ) - p) / p) * talentiTransMode p i (lam⁻¹ • (y - y₀))) * f y) =
      ∫ y : E, F' 0 y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [F']; simp only [zero_smul, add_zero]; ring
  exact hmul.symm

/-- Uniqueness of Talenti bubble parameters: if `talentiBubble p c lam y₀ = talentiProfile p`
with `0 < c` and `0 < lam`, then `(c, lam, y₀) = (1, 1, 0)`. -/
theorem talentiBubble_eq_talentiProfile_iff {n : ℕ} {p c lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hc : 0 < c) (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n)) :
    (∀ y, talentiBubble p c lam y₀ y = talentiProfile p y) ↔
      c = 1 ∧ lam = 1 ∧ y₀ = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  constructor
  · intro heq
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
    have hV_strict : ∀ y : E, y ≠ 0 → talentiProfile p y < talentiProfile p (0 : E) := by
      intro y hy
      rw [talentiProfile_def, talentiProfile_def, talentiRaw_def, talentiRaw_def, norm_zero,
        Real.zero_rpow (div_pos hp0 hp1).ne', add_zero]
      have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
      have h1lt : (1 : ℝ) < 1 + ‖y‖ ^ (p / (p - 1)) := by
        linarith [Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) (p / (p - 1))]
      have hneg : -((n : ℝ) - p) / p < 0 := by
        rw [neg_div]; exact neg_neg_of_pos (div_pos hnp hp0)
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg zero_lt_one h1lt hneg) hκ
    have hy₀ : y₀ = 0 := by
      by_contra hne
      have h1 : talentiBubble p c lam y₀ (0 : E) < talentiBubble p c lam y₀ y₀ := by
        rw [talentiBubble_def, talentiBubble_def, sub_self, smul_zero]
        have hnz : lam⁻¹ • ((0 : E) - y₀) ≠ 0 :=
          smul_ne_zero (inv_ne_zero hlam.ne') (by simpa using hne)
        exact mul_lt_mul_of_pos_left (hV_strict _ hnz) (mul_pos hc (Real.rpow_pos_of_pos hlam _))
      have h2 : talentiProfile p y₀ < talentiProfile p (0 : E) := hV_strict y₀ hne
      rw [heq 0, heq y₀] at h1
      linarith
    subst hy₀
    have hc1 : c = 1 := by
      have hint : ∫ y : E, talentiBubble p c lam 0 y ^ sobolevConjugate n p =
          ∫ y : E, talentiProfile p y ^ sobolevConjugate n p :=
        integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [heq y])
      rw [integral_talentiBubble_rpow_sobolevConjugate hp hpn hc.le hlam 0,
        integral_talentiProfile_rpow_sobolevConjugate hp hpn] at hint
      have hps0 : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
      exact (Real.rpow_left_inj hc.le zero_le_one hps0.ne').mp (by simpa using hint)
    subst hc1
    have hlam1 : lam = 1 := by
      have h0 := heq 0
      rw [talentiBubble_def, one_mul, sub_zero, smul_zero] at h0
      have hV0 : 0 < talentiProfile p (0 : E) := talentiProfile_pos hp hpn 0
      have hpow : lam ^ (-((n : ℝ) - p) / p) = 1 := by nlinarith
      have hexp_ne : -((n : ℝ) - p) / p ≠ 0 := by
        rw [neg_div]; exact neg_ne_zero.mpr (div_pos hnp hp0).ne'
      exact (Real.rpow_left_inj hlam.le zero_le_one hexp_ne).mp (by simpa using hpow)
    exact ⟨rfl, hlam1, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩ y
    exact talentiBubble_one_one_zero p y

/-- Strict global minimum of the variational functional
`Φ_V(c, lam, y₀) = c ^ p* / p* - c ^ (p* - 1) / (p* - 1) * ∫ U_{1,lam,y₀}^{p*-1} V`
uniquely at `(c, lam, y₀) = (1, 1, 0)`. -/
theorem talentiVariational_profile_strict_min {n : ℕ} {p c lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hc : 0 < c) (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    (hne : (c, lam, y₀) ≠ (1, 1, 0)) :
    -(1 / (sobolevConjugate n p * (sobolevConjugate n p - 1))) <
      c ^ sobolevConjugate n p / sobolevConjugate n p -
        c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) * talentiProfile p y := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hps1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hps0 : 0 < sobolevConjugate n p := zero_lt_one.trans hps1
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  let U : E → ℝ := talentiBubble p c lam y₀
  let V : E → ℝ := talentiProfile p
  let g : E → ℝ := fun y ↦
    U y ^ sobolevConjugate n p / sobolevConjugate n p +
      V y ^ sobolevConjugate n p / (sobolevConjugate n p * (sobolevConjugate n p - 1)) -
      U y ^ (sobolevConjugate n p - 1) * V y / (sobolevConjugate n p - 1)
  have hconj : Real.HolderConjugate (sobolevConjugate n p / (sobolevConjugate n p - 1))
      (sobolevConjugate n p) := by
    refine Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hps_sub]; linarith, ?_⟩
    field_simp [hps0.ne', hps_sub.ne']; ring
  have hg_nn : ∀ y : E, 0 ≤ g y := fun y ↦ by
    have hU : 0 ≤ U y := talentiBubble_nonneg hp hpn hc.le hlam y₀ y
    have hV : 0 ≤ V y := talentiProfile_nonneg hp hpn y
    have hyoung := Real.young_inequality_of_nonneg (Real.rpow_nonneg hU (sobolevConjugate n p - 1))
      hV hconj
    rw [← Real.rpow_mul hU, mul_div_cancel₀ _ hps_sub.ne'] at hyoung
    have hdiv := div_le_div_of_nonneg_right hyoung hps_sub.le
    dsimp only [g]
    have h1 : U y ^ sobolevConjugate n p / (sobolevConjugate n p / (sobolevConjugate n p - 1)) /
        (sobolevConjugate n p - 1) = U y ^ sobolevConjugate n p / sobolevConjugate n p := by
      field_simp [hps0.ne', hps_sub.ne']
    have h2 : V y ^ sobolevConjugate n p / sobolevConjugate n p / (sobolevConjugate n p - 1) =
        V y ^ sobolevConjugate n p / (sobolevConjugate n p * (sobolevConjugate n p - 1)) := by
      field_simp [hps0.ne', hps_sub.ne']
    rw [add_div, h1, h2] at hdiv
    linarith
  have hnot_all : ¬ ∀ y : E, U y = V y := by
    intro hall
    have := (talentiBubble_eq_talentiProfile_iff hp hpn hc hlam y₀).mp hall
    exact hne (by simp [this])
  obtain ⟨y₁, hy₁⟩ : ∃ y : E, U y ≠ V y := not_forall.mp hnot_all
  have hg_pos_y₁ : 0 < g y₁ := by
    refine lt_of_le_of_ne (hg_nn y₁) fun hzero ↦ ?_
    have hU : 0 < U y₁ := talentiBubble_pos hp hpn hc hlam y₀ y₁
    have hV : 0 < V y₁ := talentiProfile_pos hp hpn y₁
    have heq_young : U y₁ ^ (sobolevConjugate n p - 1) * V y₁ =
        (U y₁ ^ (sobolevConjugate n p - 1)) ^
          (sobolevConjugate n p / (sobolevConjugate n p - 1)) /
          (sobolevConjugate n p / (sobolevConjugate n p - 1)) +
        V y₁ ^ sobolevConjugate n p / sobolevConjugate n p := by
      rw [← Real.rpow_mul hU.le, mul_div_cancel₀ _ hps_sub.ne']
      have hg0 : g y₁ = 0 := hzero.symm
      dsimp only [g] at hg0
      field_simp [hps0.ne', hps_sub.ne'] at hg0 ⊢
      linarith
    have hpow_eq := (Real.young_inequality_eq_iff_of_nonneg
      (Real.rpow_nonneg hU.le _) hV.le hconj).mp heq_young
    rw [← Real.rpow_mul hU.le, mul_div_cancel₀ _ hps_sub.ne'] at hpow_eq
    exact hy₁ ((Real.rpow_left_inj hU.le hV.le hps0.ne').mp hpow_eq)
  have hg_cont : Continuous g := by
    have hUc : Continuous U := (contDiff_talentiBubble hp c lam y₀).continuous
    have hVc : Continuous V := (contDiff_talentiProfile hp).continuous
    dsimp only [g]
    exact (((hUc.rpow_const fun _ ↦ Or.inr hps0.le).div_const _).add
      ((hVc.rpow_const fun _ ↦ Or.inr hps0.le).div_const _)).sub
      (((hUc.rpow_const fun _ ↦ Or.inr hps_sub.le).mul hVc).div_const _)
  have hU_int : Integrable (fun y : E ↦ U y ^ sobolevConjugate n p) volume := by
    obtain ⟨C, _, hC⟩ := exists_talentiBubble_le_mul_talentiProfile (n := n) (p := p)
      (lam₁ := lam) (lam₂ := lam) (R₀ := ‖y₀‖) hp hpn hlam
    refine ((integrable_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn).const_mul
      ((c * C) ^ sobolevConjugate n p)).mono'
      (((contDiff_talentiBubble hp c lam y₀).continuous.rpow_const fun _ ↦
        Or.inr hps0.le).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    have hU_nn : 0 ≤ U y := talentiBubble_nonneg hp hpn hc.le hlam y₀ y
    have hV_nn : 0 ≤ V y := talentiProfile_nonneg hp hpn y
    have hU_eq : U y = c * talentiBubble p 1 lam y₀ y := by simp [U, talentiBubble_def, mul_assoc]
    have hle : U y ≤ (c * C) * V y := by
      rw [hU_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC lam y₀ y le_rfl le_rfl le_rfl) hc.le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hU_nn _),
      ← Real.mul_rpow (by positivity) hV_nn]
    exact Real.rpow_le_rpow hU_nn hle hps0.le
  have hV_int : Integrable (fun y : E ↦ V y ^ sobolevConjugate n p) volume :=
    integrable_talentiProfile_rpow_sobolevConjugate hp hpn
  have hUV_int : Integrable (fun y : E ↦ U y ^ (sobolevConjugate n p - 1) * V y) volume := by
    obtain ⟨C, hC_pos, hC⟩ := exists_talentiBubble_le_mul_talentiProfile (n := n) (p := p)
      (lam₁ := lam) (lam₂ := lam) (R₀ := ‖y₀‖) hp hpn hlam
    refine ((integrable_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn).const_mul
      ((c * C) ^ (sobolevConjugate n p - 1))).mono'
      ((((contDiff_talentiBubble hp c lam y₀).continuous.rpow_const fun _ ↦
        Or.inr hps_sub.le).mul (contDiff_talentiProfile hp).continuous).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    have hU_nn : 0 ≤ U y := talentiBubble_nonneg hp hpn hc.le hlam y₀ y
    have hV_pos : 0 < V y := talentiProfile_pos hp hpn y
    have hU_eq : U y = c * talentiBubble p 1 lam y₀ y := by simp [U, talentiBubble_def, mul_assoc]
    have hle : U y ≤ (c * C) * V y := by
      rw [hU_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC lam y₀ y le_rfl le_rfl le_rfl) hc.le
    have hpow := Real.rpow_le_rpow hU_nn hle hps_sub.le
    rw [Real.mul_rpow (by positivity) hV_pos.le] at hpow
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hU_nn _) hV_pos.le)]
    calc U y ^ (sobolevConjugate n p - 1) * V y
        ≤ (c * C) ^ (sobolevConjugate n p - 1) * V y ^ (sobolevConjugate n p - 1) * V y :=
          mul_le_mul_of_nonneg_right hpow hV_pos.le
      _ = (c * C) ^ (sobolevConjugate n p - 1) *
            (V y ^ (sobolevConjugate n p - 1) * V y) := by ring
      _ = (c * C) ^ (sobolevConjugate n p - 1) * V y ^ sobolevConjugate n p := by
          rw [← Real.rpow_add_one hV_pos.ne']; congr 2; ring
  have hg_int : Integrable g volume :=
    ((hU_int.div_const _).add (hV_int.div_const _)).sub (hUV_int.div_const _)
  have hint_pos : 0 < ∫ y : E, g y := by
    have hopen : IsOpen {y : E | 0 < g y} := isOpen_lt continuous_const hg_cont
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen y₁ hg_pos_y₁
    have hmeas_pos : 0 < volume {y : E | 0 < g y} :=
      lt_of_lt_of_le (Metric.measure_ball_pos volume y₁ hδ) (measure_mono hsub)
    by_contra hle
    have h0 : ∫ y : E, g y = 0 := le_antisymm (not_lt.mp hle) (integral_nonneg hg_nn)
    have hae0 : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp h0
    have hzero_meas : volume {y : E | 0 < g y} = 0 :=
      measure_mono_null (fun y (hy : 0 < g y) ↦ hy.ne') (ae_iff.mp hae0)
    exact hmeas_pos.ne' hzero_meas
  have hInt_U : ∫ y : E, U y ^ sobolevConjugate n p = c ^ sobolevConjugate n p :=
    integral_talentiBubble_rpow_sobolevConjugate (n := n) hp hpn hc.le hlam y₀
  have hInt_V : ∫ y : E, V y ^ sobolevConjugate n p = 1 :=
    integral_talentiProfile_rpow_sobolevConjugate hp hpn
  have hInt_UV : ∫ y : E, U y ^ (sobolevConjugate n p - 1) * V y =
      c ^ (sobolevConjugate n p - 1) * ∫ y : E,
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) * V y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hU_eq : U y = c * talentiBubble p 1 lam y₀ y := by simp [U, talentiBubble_def, mul_assoc]
    rw [hU_eq, Real.mul_rpow hc.le (talentiBubble_nonneg hp hpn zero_le_one hlam y₀ y), mul_assoc]
  have hg1 : Integrable (fun y : E ↦ U y ^ sobolevConjugate n p / sobolevConjugate n p) volume :=
    hU_int.div_const _
  have hg2 : Integrable (fun y : E ↦
      V y ^ sobolevConjugate n p / (sobolevConjugate n p * (sobolevConjugate n p - 1))) volume :=
    hV_int.div_const _
  have hg3 : Integrable (fun y : E ↦
      U y ^ (sobolevConjugate n p - 1) * V y / (sobolevConjugate n p - 1)) volume :=
    hUV_int.div_const _
  have hcalc : ∫ y : E, g y =
      c ^ sobolevConjugate n p / sobolevConjugate n p +
        1 / (sobolevConjugate n p * (sobolevConjugate n p - 1)) -
        c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
          ∫ y : E, talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) * V y := by
    have hsplit1 : ∫ y : E, g y =
        (∫ y : E, (U y ^ sobolevConjugate n p / sobolevConjugate n p +
          V y ^ sobolevConjugate n p / (sobolevConjugate n p * (sobolevConjugate n p - 1)))) -
        (∫ y : E, U y ^ (sobolevConjugate n p - 1) * V y / (sobolevConjugate n p - 1)) :=
      integral_sub (hg1.add hg2) hg3
    have hsplit2 : ∫ y : E, (U y ^ sobolevConjugate n p / sobolevConjugate n p +
          V y ^ sobolevConjugate n p / (sobolevConjugate n p * (sobolevConjugate n p - 1))) =
        (∫ y : E, U y ^ sobolevConjugate n p / sobolevConjugate n p) +
        (∫ y : E, V y ^ sobolevConjugate n p /
          (sobolevConjugate n p * (sobolevConjugate n p - 1))) :=
      integral_add hg1 hg2
    rw [hsplit1, hsplit2, integral_div, integral_div, integral_div, hInt_U, hInt_V, hInt_UV]
    ring
  linarith

end TalentiVariational

end TauCeti
