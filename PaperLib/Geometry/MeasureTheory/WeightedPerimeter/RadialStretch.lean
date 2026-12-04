module

public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.RadialSlicing

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Centered-Ball Weighted Isoperimetry and Volume-Equalizing Radial Stretch

This module defines the centered-ball weighted isoperimetry predicate and constructs the
radial volume-equalizing stretch diffeomorphism transporting weighted volume to Lebesgue
volume:

1. **Centered-ball weighted isoperimetry predicate**
   (`PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`).
2. **Radial stretch profile and diffeomorphism**
   (`PaperLib.Geometry.MeasureTheory.radialStretchProfile`,
   `PaperLib.Geometry.MeasureTheory.radialStretch`,
   `PaperLib.Geometry.MeasureTheory.homeomorphRadialStretch`,
   `PaperLib.Geometry.MeasureTheory.radialStretchFDeriv`):
   monotonicity, `1 ≤ Φ(t)/t ≤ exp((w t - w 0)/n)`, derivative bounds, `C²` regularity on
   `(0, ∞)`, global homeomorphism `E ≃ₜ E`, Jacobian `|det DT(x)| = exp(w ‖x‖ - w 0)`,
   and weighted volume pushforward `volume (T '' s) = exp(-w 0) * radialWeightedMeasure w s`.

## Main definitions

- `PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`
- `PaperLib.Geometry.MeasureTheory.radialStretchProfile`,
  `PaperLib.Geometry.MeasureTheory.radialStretch`,
  `PaperLib.Geometry.MeasureTheory.homeomorphRadialStretch`,
  `PaperLib.Geometry.MeasureTheory.radialStretchFDeriv`

## Main results

- `PaperLib.Geometry.MeasureTheory.hasDerivAt_radialStretchProfile`,
  `PaperLib.Geometry.MeasureTheory.deriv_radialStretchProfile_bounds`,
  `PaperLib.Geometry.MeasureTheory.contDiffOn_radialStretchProfile`
- `PaperLib.Geometry.MeasureTheory.hasFDerivAt_radialStretch`,
  `PaperLib.Geometry.MeasureTheory.det_fderiv_radialStretch`,
  `PaperLib.Geometry.MeasureTheory.volume_image_radialStretch`

-
  (`\label{sec:wp-stretch}`):
  - `\label{def:wp-stretch-isoperimetric}`:
    `PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`.
  - `\label{def:wp-stretch-profile}`, `\label{def:wp-stretch-map}`,
    `\label{def:wp-stretch-homeomorph}`, `\label{def:wp-stretch-fderiv}`:
    `PaperLib.Geometry.MeasureTheory.radialStretchProfile`,
    `PaperLib.Geometry.MeasureTheory.radialStretch`,
    `PaperLib.Geometry.MeasureTheory.homeomorphRadialStretch`,
    `PaperLib.Geometry.MeasureTheory.radialStretchFDeriv`.
  - `\label{thm:wp-stretch-jacobian-volume}`:
    `PaperLib.Geometry.MeasureTheory.hasFDerivAt_radialStretch`,
    `PaperLib.Geometry.MeasureTheory.det_fderiv_radialStretch`,
    `PaperLib.Geometry.MeasureTheory.volume_image_radialStretch`.

## References

- G. R. Chambers, *Proof of the Log-Convex Density Conjecture*, J. Eur. Math. Soc. (JEMS)
  **21** (2019), no. 8, 2301–2332, `doi:10.4171/jems/885`.
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, Cham, 2013, `doi:10.1007/978-3-319-00227-9`.
- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs
  **89**, American Mathematical Society, Providence, RI, 2005, `doi:10.1090/surv/089`.
- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, Cambridge, 2012, `doi:10.1017/cbo9781139108133`.
-/

public section

noncomputable section

open Set Filter Metric Module MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-! ### 1. Centered-Ball Weighted Isoperimetry Predicate -/

section IsoperimetricPredicates

/-- A radial exponent `w : ℝ → ℝ` satisfies **centered-ball weighted isoperimetry** at radius `r`
in `E` if `ball 0 r` minimizes `radialWeightedPerimeter w ⊤` among measurable sets of the same
`radialWeightedMeasure w`, with equality iff `s` agrees a.e. with `ball 0 r` or with a translated
ball `ball x₀ r` (`x₀ ≠ 0`) on a ball where `w` is constant on `[0, r + ‖x₀‖]`. -/
@[expose] def IsRadialBallIsoperimetric (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (w : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ s : Set E, MeasurableSet s →
    radialWeightedMeasure w s = radialWeightedMeasure w (ball (0 : E) r) →
    radialWeightedPerimeter w ⊤ (ball (0 : E) r) ≤ radialWeightedPerimeter w ⊤ s ∧
      (radialWeightedPerimeter w ⊤ s = radialWeightedPerimeter w ⊤ (ball (0 : E) r) ↔
        radialWeightedMeasure w (s ∆ ball (0 : E) r) = 0 ∨
          ∃ x₀ : E, x₀ ≠ 0 ∧ radialWeightedMeasure w (s ∆ ball x₀ r) = 0 ∧
            ∀ t ∈ Icc 0 (r + ‖x₀‖), w t = w 0)

section PredLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`. -/
theorem isRadialBallIsoperimetric_def (w : ℝ → ℝ) (r : ℝ) :
    IsRadialBallIsoperimetric E w r ↔
      ∀ s : Set E, MeasurableSet s →
        radialWeightedMeasure w s = radialWeightedMeasure w (ball (0 : E) r) →
        radialWeightedPerimeter w ⊤ (ball (0 : E) r) ≤ radialWeightedPerimeter w ⊤ s ∧
          (radialWeightedPerimeter w ⊤ s = radialWeightedPerimeter w ⊤ (ball (0 : E) r) ↔
            radialWeightedMeasure w (s ∆ ball (0 : E) r) = 0 ∨
              ∃ x₀ : E, x₀ ≠ 0 ∧ radialWeightedMeasure w (s ∆ ball x₀ r) = 0 ∧
                ∀ t ∈ Icc 0 (r + ‖x₀‖), w t = w 0) :=
  Iff.rfl

/-- Characterization alias for `PaperLib.Geometry.MeasureTheory.IsRadialBallIsoperimetric`. -/
theorem isRadialBallIsoperimetric_iff (w : ℝ → ℝ) (r : ℝ) :
    IsRadialBallIsoperimetric E w r ↔
      ∀ s : Set E, MeasurableSet s →
        radialWeightedMeasure w s = radialWeightedMeasure w (ball (0 : E) r) →
        radialWeightedPerimeter w ⊤ (ball (0 : E) r) ≤ radialWeightedPerimeter w ⊤ s ∧
          (radialWeightedPerimeter w ⊤ s = radialWeightedPerimeter w ⊤ (ball (0 : E) r) ↔
            radialWeightedMeasure w (s ∆ ball (0 : E) r) = 0 ∨
              ∃ x₀ : E, x₀ ≠ 0 ∧ radialWeightedMeasure w (s ∆ ball x₀ r) = 0 ∧
                ∀ t ∈ Icc 0 (r + ‖x₀‖), w t = w 0) :=
  Iff.rfl

end PredLemmas

end IsoperimetricPredicates

/-! ### 2. Radial Volume-Equalizing Stretch Profile and Diffeomorphism -/

section RadialStretchProfile

/-- One-dimensional radial stretch profile `Φ(t) = (n ∫₀ᵗ τ^{n-1} e^{w(τ)-w(0)} dτ)^{1/n}`. -/
@[expose] def radialStretchProfile (n : ℕ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((n : ℝ) * ∫ τ in (0 : ℝ)..t, τ ^ (n - 1) * Real.exp (w τ - w 0)) ^ ((n : ℝ)⁻¹)

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.radialStretchProfile`. -/
theorem radialStretchProfile_def (n : ℕ) (w : ℝ → ℝ) (t : ℝ) :
    radialStretchProfile n w t =
      ((n : ℝ) * ∫ τ in (0 : ℝ)..t, τ ^ (n - 1) * Real.exp (w τ - w 0)) ^ ((n : ℝ)⁻¹) := rfl

@[simp] theorem radialStretchProfile_zero {n : ℕ} (hn : 1 ≤ n) (w : ℝ → ℝ) :
    radialStretchProfile n w 0 = 0 := by
  have hne : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  simp [radialStretchProfile_def, Real.zero_rpow hne]

private def radialStretchInner (n : ℕ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ) * ∫ τ in (0 : ℝ)..t, τ ^ (n - 1) * Real.exp (w τ - w 0)

private lemma hasDerivAt_radialStretchInner {n : ℕ} (w : ℝ → ℝ) (hw : Continuous w) (t : ℝ) :
    HasDerivAt (radialStretchInner n w) (n * t ^ (n - 1) * Real.exp (w t - w 0)) t := by
  let g : ℝ → ℝ := fun τ ↦ τ ^ (n - 1) * Real.exp (w τ - w 0)
  have hg : Continuous g :=
    (continuous_pow (n - 1)).mul (Real.continuous_exp.comp (hw.sub continuous_const))
  have hd := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_mul (n : ℝ)
  exact hd.congr_deriv (by dsimp [g]; ring)

private lemma radialStretchInner_bounds {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    t ^ n ≤ radialStretchInner n w t ∧
      radialStretchInner n w t ≤ Real.exp (w t - w 0) * t ^ n := by
  have hn0 : n ≠ 0 := by omega
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let g : ℝ → ℝ := fun τ ↦ τ ^ (n - 1) * Real.exp (w τ - w 0)
  have hg : Continuous g :=
    (continuous_pow (n - 1)).mul (Real.continuous_exp.comp (hw.sub continuous_const))
  have hpow_int : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (n - 1)) volume 0 t :=
    (continuous_pow _).intervalIntegrable 0 t
  have hlo : (∫ τ in (0 : ℝ)..t, τ ^ (n - 1)) ≤ ∫ τ in (0 : ℝ)..t, g τ := by
    refine intervalIntegral.integral_mono_on ht hpow_int (hg.intervalIntegrable 0 t) fun τ hτ ↦ ?_
    have h1 : (1 : ℝ) ≤ Real.exp (w τ - w 0) :=
      Real.one_le_exp (sub_nonneg.mpr (hwm le_rfl hτ.1 hτ.1))
    simpa [g] using mul_le_mul_of_nonneg_left h1 (pow_nonneg hτ.1 _)
  have hhi : (∫ τ in (0 : ℝ)..t, g τ) ≤
      ∫ τ in (0 : ℝ)..t, τ ^ (n - 1) * Real.exp (w t - w 0) := by
    refine intervalIntegral.integral_mono_on ht (hg.intervalIntegrable 0 t)
      (((continuous_pow _).mul_const _).intervalIntegrable 0 t) fun τ hτ ↦ ?_
    have hle : Real.exp (w τ - w 0) ≤ Real.exp (w t - w 0) :=
      Real.exp_le_exp.mpr (sub_le_sub_right (hwm hτ.1 ht hτ.2) _)
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg hτ.1 _)
  rw [intervalIntegral.integral_mul_const] at hhi
  rw [integral_pow, Nat.sub_add_cancel hn, zero_pow hn0, sub_zero, Nat.cast_pred hn,
    sub_add_cancel] at hlo hhi
  refine ⟨?_, ?_⟩
  · calc t ^ n = n * (t ^ n / n) := by field_simp [hne]
      _ ≤ radialStretchInner n w t := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
  · calc radialStretchInner n w t ≤ n * (t ^ n / n * Real.exp (w t - w 0)) :=
          mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)
      _ = Real.exp (w t - w 0) * t ^ n := by field_simp [hne]

/-- Nonnegativity of `PaperLib.Geometry.MeasureTheory.radialStretchProfile` for `t ≥ 0`. -/
theorem radialStretchProfile_nonneg {n : ℕ} (w : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ radialStretchProfile n w t := by
  refine Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) _
  exact intervalIntegral.integral_nonneg ht fun τ hτ ↦
    mul_nonneg (pow_nonneg hτ.1 _) (Real.exp_pos _).le

/-- Lower bound `t ≤ radialStretchProfile n w t` for nondecreasing `w` on `[0, ∞)`. -/
theorem le_radialStretchProfile {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ radialStretchProfile n w t := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlo := (radialStretchInner_bounds hn hw hwm ht).1
  calc t = (t ^ n) ^ ((n : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast t n, ← Real.rpow_mul ht, mul_inv_cancel₀ hne, Real.rpow_one]
    _ ≤ radialStretchProfile n w t :=
        Real.rpow_le_rpow (pow_nonneg ht _) hlo (by positivity)

/-- Upper bound `radialStretchProfile n w t ≤ exp((w t - w 0) / n) * t` for nondecreasing `w`. -/
theorem radialStretchProfile_le_mul_exp {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    radialStretchProfile n w t ≤ Real.exp ((w t - w 0) / n) * t := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhi := (radialStretchInner_bounds hn hw hwm ht).2
  calc radialStretchProfile n w t
      ≤ (Real.exp (w t - w 0) * t ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (intervalIntegral.integral_nonneg ht
          fun τ hτ ↦ mul_nonneg (pow_nonneg hτ.1 _) (Real.exp_pos _).le)) hhi (by positivity)
    _ = (Real.exp (w t - w 0)) ^ ((n : ℝ)⁻¹) * (t ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.mul_rpow (Real.exp_pos _).le (pow_nonneg ht _)
    _ = Real.exp ((w t - w 0) / n) * t := by
        rw [← Real.exp_mul, ← Real.rpow_natCast t n, ← Real.rpow_mul ht, mul_inv_cancel₀ hne,
          Real.rpow_one, div_eq_mul_inv]

/-- Strict positivity of `PaperLib.Geometry.MeasureTheory.radialStretchProfile` on `(0, ∞)`. -/
theorem radialStretchProfile_pos {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {t : ℝ} (ht : 0 < t) :
    0 < radialStretchProfile n w t :=
  ht.trans_le (le_radialStretchProfile hn hw hwm ht.le)

/-- Derivative of `PaperLib.Geometry.MeasureTheory.radialStretchProfile n w` at `t > 0`. -/
theorem hasDerivAt_radialStretchProfile {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (radialStretchProfile n w)
      ((t / radialStretchProfile n w t) ^ (n - 1) * Real.exp (w t - w 0)) t := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI_pos : 0 < radialStretchInner n w t :=
    (pow_pos ht n).trans_le (radialStretchInner_bounds hn hw hwm ht.le).1
  have hΦ_pos : 0 < radialStretchProfile n w t := radialStretchProfile_pos hn hw hwm ht
  have hd := (hasDerivAt_radialStretchInner w hw t).rpow_const (p := (n : ℝ)⁻¹) (Or.inl hI_pos.ne')
  refine hd.congr_deriv ?_
  have hpow : radialStretchInner n w t ^ ((n : ℝ)⁻¹ - 1) =
      (radialStretchProfile n w t) ^ (1 - (n : ℝ)) := by
    calc radialStretchInner n w t ^ ((n : ℝ)⁻¹ - 1)
        = (radialStretchInner n w t ^ ((n : ℝ)⁻¹)) ^ (1 - (n : ℝ)) := by
          rw [← Real.rpow_mul hI_pos.le]; congr 1; field_simp [hne]
      _ = (radialStretchProfile n w t) ^ (1 - (n : ℝ)) := rfl
  rw [hpow, Real.rpow_sub hΦ_pos, Real.rpow_one, Real.rpow_natCast, div_pow,
    ← Real.rpow_natCast t (n - 1), Nat.cast_pred hn, Real.rpow_sub ht, Real.rpow_one,
    Real.rpow_natCast]
  have hpow_Φ : radialStretchProfile n w t ^ n =
      radialStretchProfile n w t * radialStretchProfile n w t ^ (n - 1) := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  have hpow_t : t ^ n = t * t ^ (n - 1) := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  rw [hpow_Φ, hpow_t]
  field_simp [hne, ht.ne', hΦ_pos.ne']

/-- Two-sided derivative bounds for `PaperLib.Geometry.MeasureTheory.radialStretchProfile n w`
on `(0, ∞)`. -/
theorem deriv_radialStretchProfile_bounds {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {t : ℝ} (ht : 0 < t) :
    Real.exp ((w t - w 0) / n) ≤ deriv (radialStretchProfile n w) t ∧
      deriv (radialStretchProfile n w) t ≤ Real.exp (w t - w 0) := by
  rw [(hasDerivAt_radialStretchProfile hn hw hwm ht).deriv]
  have hΦ_pos : 0 < radialStretchProfile n w t := radialStretchProfile_pos hn hw hwm ht
  have hle1 : t / radialStretchProfile n w t ≤ 1 :=
    (div_le_one hΦ_pos).mpr (le_radialStretchProfile hn hw hwm ht.le)
  have hlo : Real.exp (-((w t - w 0) / n)) ≤ t / radialStretchProfile n w t := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hΦ_pos, one_mul]
    calc radialStretchProfile n w t ≤ Real.exp ((w t - w 0) / n) * t :=
          radialStretchProfile_le_mul_exp hn hw hwm ht.le
      _ = t * Real.exp ((w t - w 0) / n) := mul_comm _ _
  have hpow_hi : (t / radialStretchProfile n w t) ^ (n - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) hle1
  have hpow_lo : Real.exp (-((n - 1 : ℝ) * ((w t - w 0) / n))) ≤
      (t / radialStretchProfile n w t) ^ (n - 1) := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le hlo (n - 1)
    rwa [← Real.exp_nat_mul, Nat.cast_pred hn, mul_neg] at h
  refine ⟨?_, ?_⟩
  · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc Real.exp ((w t - w 0) / n)
        = Real.exp (-((n - 1 : ℝ) * ((w t - w 0) / n))) * Real.exp (w t - w 0) := by
          rw [← Real.exp_add]; congr 1; field_simp [hne]; ring
      _ ≤ (t / radialStretchProfile n w t) ^ (n - 1) * Real.exp (w t - w 0) :=
          mul_le_mul_of_nonneg_right hpow_lo (Real.exp_pos _).le
  · simpa using mul_le_mul_of_nonneg_right hpow_hi (Real.exp_pos _).le

/-- Continuity of `PaperLib.Geometry.MeasureTheory.radialStretchProfile n w` on `[0, ∞)`. -/
theorem continuousOn_radialStretchProfile {n : ℕ} (w : ℝ → ℝ) (hw : Continuous w) :
    ContinuousOn (radialStretchProfile n w) (Ici 0) := by
  have hg : Continuous fun τ : ℝ ↦ τ ^ (n - 1) * Real.exp (w τ - w 0) :=
    (continuous_pow (n - 1)).mul (Real.continuous_exp.comp (hw.sub continuous_const))
  have hI : Continuous (radialStretchInner n w) := continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) 0)
  exact hI.continuousOn.rpow_const fun _ _ ↦ Or.inr (by positivity)

/-- `C²` regularity of `PaperLib.Geometry.MeasureTheory.radialStretchProfile n w` on `(0, ∞)`
when `w` is `C¹`. -/
theorem contDiffOn_radialStretchProfile {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwm : MonotoneOn w (Ici 0)) :
    ContDiffOn ℝ 2 (radialStretchProfile n w) (Ioi 0) := by
  have hg_diff : ContDiff ℝ 1 fun τ : ℝ ↦ τ ^ (n - 1) * Real.exp (w τ - w 0) :=
    (contDiff_id.pow (n - 1)).mul (Real.contDiff_exp.comp (hw.sub contDiff_const))
  have hI_diff : ContDiff ℝ 2 (radialStretchInner n w) := by
    rw [show (2 : WithTop ℕ∞) = ((1 + 1 : ℕ∞) : WithTop ℕ∞) by norm_num,
      WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_radialStretchInner w hw.continuous t).differentiableAt,
      fun h ↦ (WithTop.coe_ne_top h).elim, ?_⟩
    have hderiv : deriv (radialStretchInner n w) =
        fun t ↦ (n : ℝ) * (t ^ (n - 1) * Real.exp (w t - w 0)) := funext fun t ↦
      (hasDerivAt_radialStretchInner w hw.continuous t).deriv.trans (by ring)
    rw [hderiv]; exact contDiff_const.mul hg_diff
  refine hI_diff.contDiffOn.rpow_const_of_ne fun t ht ↦ ?_
  exact ((pow_pos ht n).trans_le (radialStretchInner_bounds hn hw.continuous hwm ht.le).1).ne'

/-- Strict monotonicity of `PaperLib.Geometry.MeasureTheory.radialStretchProfile n w` on
`[0, ∞)`. -/
theorem strictMonoOn_radialStretchProfile {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) :
    StrictMonoOn (radialStretchProfile n w) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_radialStretchProfile w hw) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  exact (Real.exp_pos _).trans_le (deriv_radialStretchProfile_bounds hn hw hwm ht).1

/-- Divergence of `PaperLib.Geometry.MeasureTheory.radialStretchProfile n w` to `+∞` as
`t → +∞`. -/
theorem tendsto_radialStretchProfile_atTop {n : ℕ} (hn : 1 ≤ n) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) :
    Tendsto (radialStretchProfile n w) atTop atTop :=
  tendsto_atTop_mono' atTop
    (eventually_ge_atTop 0 |>.mono fun _ ht ↦ le_radialStretchProfile hn hw hwm ht)
    tendsto_id

end RadialStretchProfile

section RadialStretchMap

/-- The radial volume-equalizing stretch map `T(x) = Φ(‖x‖) x / ‖x‖` (`T(0) = 0`). -/
@[expose] def radialStretch (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ℝ → ℝ) (x : E) : E := by
  classical
  exact if x = 0 then 0 else (radialStretchProfile (Module.finrank ℝ E) w ‖x‖ / ‖x‖) • x

section RadialStretchLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unfolding lemma for `PaperLib.Geometry.MeasureTheory.radialStretch`. -/
theorem radialStretch_def (w : ℝ → ℝ) (x : E) :
    radialStretch E w x = by
      classical
      exact if x = 0 then 0 else (radialStretchProfile (Module.finrank ℝ E) w ‖x‖ / ‖x‖) • x :=
  rfl

@[simp] theorem radialStretch_zero (w : ℝ → ℝ) : radialStretch E w (0 : E) = 0 := by
  classical simp [radialStretch_def]

/-- Evaluation of `PaperLib.Geometry.MeasureTheory.radialStretch` away from the origin. -/
theorem radialStretch_of_ne_zero (w : ℝ → ℝ) {x : E} (hx : x ≠ 0) :
    radialStretch E w x = (radialStretchProfile (Module.finrank ℝ E) w ‖x‖ / ‖x‖) • x := by
  classical simp [radialStretch_def, hx]

/-- Norm of `PaperLib.Geometry.MeasureTheory.radialStretch E w x` in terms of
`PaperLib.Geometry.MeasureTheory.radialStretchProfile`. -/
theorem norm_radialStretch (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (x : E) :
    ‖radialStretch E w x‖ = radialStretchProfile (finrank ℝ E) w ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [h1]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialStretch_of_ne_zero w hx, norm_smul, Real.norm_of_nonneg
    (div_nonneg (radialStretchProfile_nonneg w hnx.le) hnx.le), div_mul_cancel₀ _ hnx.ne']

/-- Vanishing characterization for `PaperLib.Geometry.MeasureTheory.radialStretch`. -/
theorem radialStretch_eq_zero_iff (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {x : E} :
    radialStretch E w x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, radialStretch_zero]⟩
  by_contra hx
  have hpos := radialStretchProfile_pos h1 hw hwm (norm_pos_iff.mpr hx)
  have hnorm : ‖radialStretch E w x‖ = 0 := by simp [h]
  rw [norm_radialStretch h1 x] at hnorm
  linarith

/-- Injectivity of `PaperLib.Geometry.MeasureTheory.radialStretch` for nondecreasing continuous
`w`. -/
theorem radialStretch_injective (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) : Function.Injective (radialStretch E w) := by
  intro x y hxy
  rcases eq_or_ne x 0 with rfl | hx
  · rw [radialStretch_zero] at hxy
    exact ((radialStretch_eq_zero_iff h1 hw hwm).mp hxy.symm).symm
  rcases eq_or_ne y 0 with rfl | hy
  · rw [radialStretch_zero] at hxy
    exact (radialStretch_eq_zero_iff h1 hw hwm).mp hxy
  have hn_eq : radialStretchProfile (finrank ℝ E) w ‖x‖ =
      radialStretchProfile (finrank ℝ E) w ‖y‖ := by
    simpa only [norm_radialStretch h1] using congrArg norm hxy
  have hnorm_eq : ‖x‖ = ‖y‖ :=
    (strictMonoOn_radialStretchProfile h1 hw hwm).injOn (norm_nonneg x) (norm_nonneg y) hn_eq
  have hΦ_pos : 0 < radialStretchProfile (finrank ℝ E) w ‖x‖ :=
    radialStretchProfile_pos h1 hw hwm (norm_pos_iff.mpr hx)
  have hcoef_ne : radialStretchProfile (finrank ℝ E) w ‖x‖ / ‖x‖ ≠ 0 :=
    div_ne_zero hΦ_pos.ne' (norm_ne_zero_iff.mpr hx)
  rw [radialStretch_of_ne_zero w hx, radialStretch_of_ne_zero w hy, hnorm_eq] at hxy
  exact smul_right_injective E (by rwa [← hnorm_eq]) hxy

/-- Image of a centered ball `ball 0 r` (`r > 0`) under
`PaperLib.Geometry.MeasureTheory.radialStretch`. -/
theorem radialStretch_image_ball (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {r : ℝ} (hr : 0 < r) :
    radialStretch E w '' ball (0 : E) r =
      ball (0 : E) (radialStretchProfile (finrank ℝ E) w r) := by
  let Φ := radialStretchProfile (finrank ℝ E) w
  have hΦ_mono := strictMonoOn_radialStretchProfile h1 hw hwm
  have hΦ_im : Ici (0 : ℝ) ⊆ Φ '' Ici 0 := fun s hs ↦ by
    rw [show (0 : ℝ) = Φ 0 from (radialStretchProfile_zero h1 w).symm] at hs
    exact intermediate_value_Ici (continuousOn_radialStretchProfile w hw)
      (tendsto_radialStretchProfile_atTop h1 hw hwm) hs
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, norm_radialStretch h1]
    exact hΦ_mono (norm_nonneg x) hr.le (mem_ball_zero_iff.mp hx)
  · rw [mem_ball_zero_iff] at hy
    obtain ⟨t, ht0, ht_eq⟩ := hΦ_im (norm_nonneg y)
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, mem_ball_self hr, radialStretch_zero w⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ by
      have h0 : Φ 0 = ‖y‖ := by rwa [← h] at ht_eq
      rw [show Φ 0 = 0 from radialStretchProfile_zero h1 w] at h0
      exact norm_ne_zero_iff.mpr hy0 h0.symm
    have ht_lt : t < r := by
      rw [← ht_eq] at hy
      exact (hΦ_mono.lt_iff_lt ht0 hr.le).mp hy
    let x := (t / ‖y‖) • y
    have hnx : ‖x‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy0)]
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnx ▸ ht_pos.ne')
    refine ⟨x, mem_ball_zero_iff.mpr (hnx ▸ ht_lt), ?_⟩
    rw [radialStretch_of_ne_zero w hx0, hnx, show radialStretchProfile (finrank ℝ E) w t = Φ t
      from rfl, ht_eq, smul_smul]
    have hmul1 : ‖y‖ / t * (t / ‖y‖) = 1 := by
      field_simp [ht_pos.ne', norm_ne_zero_iff.mpr hy0]
    rw [hmul1, one_smul]

/-- Continuity of `PaperLib.Geometry.MeasureTheory.radialStretch` on `E`. -/
theorem continuous_radialStretch (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (radialStretch E w) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, radialStretch_zero, Metric.tendsto_nhds_nhds]
    intro ε hε
    have hcont0 : ContinuousWithinAt (radialStretchProfile (finrank ℝ E) w) (Ici 0) 0 :=
      continuousOn_radialStretchProfile w hw 0 (le_refl 0)
    rw [Metric.continuousWithinAt_iff] at hcont0
    obtain ⟨δ, hδ, hδ_lt⟩ := hcont0 ε hε
    refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
    rw [dist_zero_right] at hy ⊢
    rw [norm_radialStretch h1]
    have h0 := hδ_lt (norm_nonneg y)
      (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg y)] using hy)
    simpa [Real.dist_eq, radialStretchProfile_zero h1 w,
      abs_of_nonneg (radialStretchProfile_nonneg w (norm_nonneg y))] using h0
  · have hΦ_c : ContinuousAt (fun y : E ↦ radialStretchProfile (finrank ℝ E) w ‖y‖) x :=
      ((continuousOn_radialStretchProfile w hw).continuousAt
        (Ici_mem_nhds (norm_pos_iff.mpr hx))).comp continuous_norm.continuousAt
    have hcoef : ContinuousAt
        (fun y : E ↦ (radialStretchProfile (finrank ℝ E) w ‖y‖ / ‖y‖) • y) x :=
      ((hΦ_c.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hx)).smul continuousAt_id)
    refine hcoef.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact (radialStretch_of_ne_zero w hy).symm

/-- Global homeomorphism `E ≃ₜ E` induced by
`PaperLib.Geometry.MeasureTheory.radialStretch E w`. -/
@[expose] def homeomorphRadialStretch (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) : E ≃ₜ E := by
  classical
  set Φ := radialStretchProfile (finrank ℝ E) w
  set Ψ : ℝ → ℝ := Function.invFunOn Φ (Ici 0)
  have hΦ_mono := strictMonoOn_radialStretchProfile h1 hw hwm
  have hΦ_cont := continuousOn_radialStretchProfile (n := finrank ℝ E) w hw
  have hΦ0 : Φ 0 = 0 := radialStretchProfile_zero h1 w
  have hΦ_im : Ici (0 : ℝ) ⊆ Φ '' Ici 0 := fun s hs ↦
    intermediate_value_Ici hΦ_cont (tendsto_radialStretchProfile_atTop h1 hw hwm)
      (by rwa [← hΦ0] at hs)
  have hΨ_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Ψ s := Function.invFunOn_mem (hΦ_im hs)
  have hΦΨ {s : ℝ} (hs : 0 ≤ s) : Φ (Ψ s) = s := Function.invFunOn_eq (hΦ_im hs)
  have hΨΦ {t : ℝ} (ht : 0 ≤ t) : Ψ (Φ t) = t :=
    hΦ_mono.injOn (hΨ_nn (radialStretchProfile_nonneg w ht)) ht
      (hΦΨ (radialStretchProfile_nonneg w ht))
  have hΨ0 : Ψ 0 = 0 := by simpa [hΦ0] using hΨΦ le_rfl
  have hΨ_mono : StrictMonoOn Ψ (Ici 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    by_contra! hle
    have h1' := hΦ_mono.monotoneOn (hΨ_nn hs₂) (hΨ_nn hs₁) hle
    change Φ (Ψ s₂) ≤ Φ (Ψ s₁) at h1'
    rw [hΦΨ hs₁, hΦΨ hs₂] at h1'
    exact not_le_of_gt hlt h1'
  have hΨ_cont : ContinuousOn Ψ (Ici 0) := fun s hs ↦ Metric.continuousWithinAt_iff.2 fun ε hε ↦ by
    set r := Ψ s
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨Φ ε, by
        have := hΦ_mono le_rfl hε.le hε
        change Φ 0 < Φ ε at this; rwa [hΦ0] at this, fun {u} hu hdist ↦ ?_⟩
      have hu_lt : u < Φ ε := by
        simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ u from hu)] using hdist
      have hlt : Ψ u < ε := by
        have := hΨ_mono hu (radialStretchProfile_nonneg w hε.le) hu_lt
        rwa [show radialStretchProfile (finrank ℝ E) w ε = Φ ε from rfl, hΨΦ hε.le] at this
      simpa [Real.dist_eq, r, hΨ0, abs_of_nonneg (hΨ_nn hu)] using hlt
    · have hr_pos : 0 < r := by
        simpa [hΨ0] using hΨ_mono le_rfl hs (lt_of_le_of_ne hs (Ne.symm hs0))
      let r₁ := max (r / 2) (r - ε); let r₂ := r + ε
      have hr₁ : r₁ ∈ Ici 0 := le_max_of_le_left (half_pos hr_pos).le
      have hr₂ : r₂ ∈ Ici 0 := (hΨ_nn hs).trans (lt_add_of_pos_right r hε).le
      have hs₁ : Φ r₁ < s := by
        have := hΦ_mono hr₁ (hΨ_nn hs) (max_lt (half_lt_self hr_pos) (by linarith))
        change Φ r₁ < Φ (Ψ s) at this; rwa [hΦΨ hs] at this
      have hs₂ : s < Φ r₂ := by
        have := hΦ_mono (hΨ_nn hs) hr₂ (by linarith)
        change Φ (Ψ s) < Φ r₂ at this; rwa [hΦΨ hs] at this
      refine ⟨min (Φ r₂ - s) (s - Φ r₁), lt_min (sub_pos.mpr hs₂) (sub_pos.mpr hs₁),
        fun {u} hu hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist ⊢
      have hu1 : Φ r₁ < u := by linarith [hdist.1, min_le_right (Φ r₂ - s) (s - Φ r₁)]
      have hu2 : u < Φ r₂ := by linarith [hdist.2, min_le_left (Φ r₂ - s) (s - Φ r₁)]
      have hlo : r₁ < Ψ u := by
        have := hΨ_mono (radialStretchProfile_nonneg w hr₁) hu hu1
        change Ψ (Φ r₁) < Ψ u at this; rwa [hΨΦ hr₁] at this
      have hhi : Ψ u < r₂ := by
        have := hΨ_mono hu (radialStretchProfile_nonneg w hr₂) hu2
        change Ψ u < Ψ (Φ r₂) at this; rwa [hΨΦ hr₂] at this
      exact ⟨by linarith [le_max_right (r / 2) (r - ε)], by linarith⟩
  let inv : E → E := fun y ↦ if y = 0 then 0 else (Ψ ‖y‖ / ‖y‖) • y
  have hnorm_inv (y : E) : ‖inv y‖ = Ψ ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy
    · dsimp only [inv]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, norm_zero, hΨ0]
    · dsimp only [inv]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, norm_smul,
        Real.norm_of_nonneg (div_nonneg (hΨ_nn (norm_nonneg _)) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy)]
  have h_left : Function.LeftInverse inv (radialStretch E w) := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · dsimp only [inv]; rw [radialStretch_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hΦp : 0 < Φ ‖x‖ := radialStretchProfile_pos h1 hw hwm hnx
    have hTx : radialStretch E w x ≠ 0 := (radialStretch_eq_zero_iff h1 hw hwm).not.mpr hx
    dsimp only [inv]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hTx), norm_radialStretch h1,
      show radialStretchProfile (finrank ℝ E) w ‖x‖ = Φ ‖x‖ from rfl, hΨΦ hnx.le,
      radialStretch_of_ne_zero w hx, smul_smul,
      show ‖x‖ / Φ ‖x‖ * (Φ ‖x‖ / ‖x‖) = 1 by field_simp [hΦp.ne', hnx.ne'], one_smul]
  have h_right : Function.RightInverse inv (radialStretch E w) := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · dsimp only [inv]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, radialStretch_zero]
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hΨp : 0 < Ψ ‖y‖ := by simpa [hΨ0] using hΨ_mono le_rfl hny.le hny
    have hinv_ne : inv y ≠ 0 := norm_ne_zero_iff.mp ((hnorm_inv y).symm ▸ hΨp.ne')
    rw [radialStretch_of_ne_zero w hinv_ne, hnorm_inv y,
      show radialStretchProfile (finrank ℝ E) w (Ψ ‖y‖) = Φ (Ψ ‖y‖) from rfl, hΦΨ hny.le]
    dsimp only [inv]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy), smul_smul,
      show ‖y‖ / Ψ ‖y‖ * (Ψ ‖y‖ / ‖y‖) = 1 by field_simp [hΨp.ne', hny.ne'], one_smul]
  have hcont_inv : Continuous inv := continuous_iff_continuousAt.2 fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · have hcn : Tendsto (fun z : E ↦ ‖z‖) (𝓝 0) (𝓝 0) := by
        have h : ContinuousAt (fun z : E ↦ ‖z‖) 0 := continuous_norm.continuousAt
        rwa [ContinuousAt, norm_zero] at h
      have h0 : Tendsto (fun z : E ↦ ‖inv z‖) (𝓝 0) (𝓝 0) := by
        simp_rw [hnorm_inv]
        rw [← hΨ0]
        exact (hΨ_cont 0 le_rfl).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcn
            (Eventually.of_forall norm_nonneg))
      rw [ContinuousAt, show inv 0 = 0 from ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr h0
    · refine (((hΨ_cont.continuousAt (Ici_mem_nhds (norm_pos_iff.mpr hy))).comp
        continuous_norm.continuousAt).div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hy) |>.smul continuousAt_id).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      dsimp only [inv]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hz).symm
  exact ⟨⟨radialStretch E w, inv, h_left, h_right⟩, continuous_radialStretch h1 hw, hcont_inv⟩

@[simp] theorem homeomorphRadialStretch_apply (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ}
    (hw : Continuous w) (hwm : MonotoneOn w (Ici 0)) (x : E) :
    homeomorphRadialStretch h1 hw hwm x = radialStretch E w x := rfl

end RadialStretchLemmas

/-- Explicit Fréchet derivative of `PaperLib.Geometry.MeasureTheory.radialStretch E w` at
`x ≠ 0`. -/
@[expose] def radialStretchFDeriv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ℝ → ℝ) (x : E) : E →L[ℝ] E :=
  let n := finrank ℝ E
  let t := ‖x‖
  let u := t⁻¹ • x
  let p := (innerSL ℝ u).smulRight u
  (deriv (radialStretchProfile n w) t) • p +
    (radialStretchProfile n w t / t) • (ContinuousLinearMap.id ℝ E - p)

section RadialStretchDerivLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] theorem radialStretchFDeriv_apply (w : ℝ → ℝ) (x v : E) :
    radialStretchFDeriv E w x v =
      deriv (radialStretchProfile (finrank ℝ E) w) ‖x‖ • (⟪‖x‖⁻¹ • x, v⟫ • (‖x‖⁻¹ • x)) +
        (radialStretchProfile (finrank ℝ E) w ‖x‖ / ‖x‖) •
          (v - ⟪‖x‖⁻¹ • x, v⟫ • (‖x‖⁻¹ • x)) := rfl

/-- Fréchet differentiability of `PaperLib.Geometry.MeasureTheory.radialStretch E w` at
`x ≠ 0`. -/
theorem hasFDerivAt_radialStretch (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialStretch E w) (radialStretchFDeriv E w x) x := by
  let n := finrank ℝ E
  let Φ := radialStretchProfile n w
  have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
    simpa only [map_smul] using hasFDerivAt_norm_of_ne hx
  have hΦ : HasDerivAt Φ (deriv Φ ‖x‖) ‖x‖ :=
    (hasDerivAt_radialStretchProfile h1 hw hwm ht).deriv ▸
      hasDerivAt_radialStretchProfile h1 hw hwm ht
  have hΦn : HasFDerivAt (fun y : E ↦ Φ ‖y‖) ((deriv Φ ‖x‖) • innerSL ℝ (‖x‖⁻¹ • x)) x :=
    hΦ.comp_hasFDerivAt x hnorm
  have hcoef : HasFDerivAt (fun y : E ↦ Φ ‖y‖ / ‖y‖)
      (((deriv Φ ‖x‖ * ‖x‖ - Φ ‖x‖) / ‖x‖ ^ 2) • innerSL ℝ (‖x‖⁻¹ • x)) x := by
    have hd : HasFDerivAt (fun y : E ↦ Φ ‖y‖ * ‖y‖⁻¹) _ x :=
      hΦn.mul ((hasFDerivAt_inv ht.ne').comp x hnorm)
    simp only [← div_eq_mul_inv] at hd
    refine hd.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [ht.ne']
    ring
  have hmul := hcoef.smul (hasFDerivAt_id x)
  have heq : (fun y : E ↦ (Φ ‖y‖ / ‖y‖) • y) =ᶠ[𝓝 x] radialStretch E w := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact (radialStretch_of_ne_zero w hy).symm
  refine (hmul.congr_of_eventuallyEq heq.symm).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, radialStretchFDeriv_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_eq_mul]
  have hsmul : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [show (((deriv Φ ‖x‖ * ‖x‖ - Φ ‖x‖) / ‖x‖ ^ 2) * ⟪‖x‖⁻¹ • x, v⟫) • x =
      ((deriv Φ ‖x‖ - Φ ‖x‖ / ‖x‖) * ⟪‖x‖⁻¹ • x, v⟫) • (‖x‖⁻¹ • x) by
    conv_lhs => rhs; rw [hsmul]
    rw [smul_smul]
    congr 1
    field_simp [ht.ne']]
  module

/-- Exact Jacobian determinant `(fderiv ℝ (radialStretch E w) x).det = exp (w ‖x‖ - w 0)` away
from the origin. -/
theorem det_fderiv_radialStretch [FiniteDimensional ℝ E] (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ}
    (hw : Continuous w) (hwm : MonotoneOn w (Ici 0)) {x : E} (hx : x ≠ 0) :
    (fderiv ℝ (radialStretch E w) x : E →ₗ[ℝ] E).det = Real.exp (w ‖x‖ - w 0) := by
  have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf := hasFDerivAt_radialStretch h1 hw hwm hx
  rw [hf.fderiv]
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
  let i0 : Fin (finrank ℝ E) := ⟨0, h1⟩
  have h_orth : Orthonormal ℝ (({i0} : Set (Fin (finrank ℝ E))).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a = i0 := by simpa using ha
    have hb0 : b = i0 := by simpa using hb
    subst ha0 hb0
    simp [hu]
  obtain ⟨b, hb0⟩ := h_orth.exists_orthonormalBasis_extension_of_card_eq
    (Fintype.card_fin _).symm
  have hbi0 : b i0 = u := hb0 i0 (mem_singleton i0)
  let d : Fin (finrank ℝ E) → ℝ := fun i ↦
    if i = i0 then deriv (radialStretchProfile (finrank ℝ E) w) ‖x‖
    else radialStretchProfile (finrank ℝ E) w ‖x‖ / ‖x‖
  have hL_diag (i : Fin (finrank ℝ E)) :
      (radialStretchFDeriv E w x : E →ₗ[ℝ] E) (b i) = d i • b i := by
    simp only [ContinuousLinearMap.coe_coe, radialStretchFDeriv_apply, d]
    change deriv (radialStretchProfile (finrank ℝ E) w) ‖x‖ • (⟪u, b i⟫ • u) +
      (radialStretchProfile (finrank ℝ E) w ‖x‖ / ‖x‖) • (b i - ⟪u, b i⟫ • u) = _
    by_cases hi : i = i0
    · subst hi
      have h1u : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      rw [hbi0, h1u, one_smul, sub_self, smul_zero, add_zero]
      simp
    · have hinner : ⟪u, b i⟫ = 0 := by
        rw [← hbi0]
        exact b.orthonormal.inner_eq_zero (Ne.symm hi)
      rw [hinner, zero_smul, smul_zero, zero_add, sub_zero]
      simp [hi]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis
      (radialStretchFDeriv E w x : E →ₗ[ℝ] E) = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hL_diag j, map_smul,
      Finsupp.smul_apply, ← OrthonormalBasis.coe_toBasis b, b.toBasis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_boole, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal]
  have hprod : ∏ i : Fin (finrank ℝ E), d i =
      deriv (radialStretchProfile (finrank ℝ E) w) ‖x‖ *
        (radialStretchProfile (finrank ℝ E) w ‖x‖ / ‖x‖) ^ (finrank ℝ E - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i0)]
    have hi0_val : d i0 = deriv (radialStretchProfile (finrank ℝ E) w) ‖x‖ := by simp [d]
    have hrest : ∏ i ∈ Finset.univ.erase i0, d i =
        (radialStretchProfile (finrank ℝ E) w ‖x‖ / ‖x‖) ^ (finrank ℝ E - 1) := by
      have hcongr : ∀ i ∈ Finset.univ.erase i0,
          d i = radialStretchProfile (finrank ℝ E) w ‖x‖ / ‖x‖ := fun i hi ↦ by
        simp [d, (Finset.mem_erase.mp hi).1]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem
        (Finset.mem_univ i0), Finset.card_fin]
    rw [hi0_val, hrest]
  rw [hprod, (hasDerivAt_radialStretchProfile h1 hw hwm ht).deriv]
  have hΦ_pos : 0 < radialStretchProfile (finrank ℝ E) w ‖x‖ :=
    radialStretchProfile_pos h1 hw hwm ht
  rw [div_pow, div_pow, mul_comm (‖x‖ ^ (finrank ℝ E - 1) / _), mul_assoc]
  field_simp [ht.ne', hΦ_pos.ne']

/-- Volume pushforward under `PaperLib.Geometry.MeasureTheory.radialStretch`:
`volume (radialStretch E w '' s) = exp (-w 0) * radialWeightedMeasure w s`. -/
theorem volume_image_radialStretch [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h1 : 1 ≤ finrank ℝ E) {w : ℝ → ℝ} (hw : Continuous w)
    (hwm : MonotoneOn w (Ici 0)) {s : Set E} (hs : MeasurableSet s) :
    volume (radialStretch E w '' s) =
      ENNReal.ofReal (Real.exp (-w 0)) * radialWeightedMeasure w s := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos h1
  let T := radialStretch E w
  have hT_inj := radialStretch_injective h1 hw hwm
  have hs0 : MeasurableSet (s \ {0}) := hs.diff (measurableSet_singleton 0)
  have him_eq : T '' s =ᵐ[volume] T '' (s \ {0}) := by
    by_cases h0 : (0 : E) ∈ s
    · have huniv : T '' s = insert 0 (T '' (s \ {0})) := by
        ext y
        simp only [mem_image, mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
        refine ⟨fun ⟨x, hxs, hxy⟩ ↦ ?_, ?_⟩
        · by_cases hx0 : x = 0
          · subst hx0; left; simpa [T] using hxy.symm
          · right; exact ⟨x, ⟨hxs, hx0⟩, hxy⟩
        · rintro (rfl | ⟨x, ⟨hxs, _⟩, hxy⟩)
          · exact ⟨0, h0, radialStretch_zero w⟩
          · exact ⟨x, hxs, hxy⟩
      rw [huniv, insert_eq, union_comm]
      exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 (measure_singleton 0))
    · rw [Set.sdiff_singleton_eq_self h0]
  have hs_ae : s =ᵐ[volume] s \ {0} :=
    MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null (fun _ hx ↦ by by_contra h; exact hx.2 ⟨hx.1, h⟩)
        (measure_singleton (0 : E)), by simp⟩
  have h_fderiv : ∀ x ∈ s \ {0}, HasFDerivWithinAt T (fderiv ℝ T x) (s \ {0}) x :=
    fun x hx ↦ (hasFDerivAt_radialStretch h1 hw hwm hx.2).hasFDerivWithinAt.congr_fderiv
      (hasFDerivAt_radialStretch h1 hw hwm hx.2).fderiv.symm
  rw [measure_congr him_eq, ← setLIntegral_one,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs0 h_fderiv (hT_inj.injOn)]
  simp only [mul_one]
  have hcongr : ∫⁻ x in s \ {0}, ENNReal.ofReal |(fderiv ℝ T x : E →ₗ[ℝ] E).det| =
      ∫⁻ x in s \ {0}, ENNReal.ofReal (Real.exp (-w 0)) * radialExpWeight w x := by
    refine setLIntegral_congr_fun hs0 fun x hx ↦ ?_
    rw [det_fderiv_radialStretch h1 hw hwm hx.2, abs_of_pos (Real.exp_pos _), radialExpWeight_def,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  rw [hcongr, setLIntegral_congr hs_ae.symm,
    lintegral_const_mul'' _ ((measurable_radialExpWeight hw.measurable).aemeasurable.restrict),
    radialWeightedMeasure_apply w hs]

end RadialStretchDerivLemmas

end RadialStretchMap

end PaperLib.Geometry.MeasureTheory
