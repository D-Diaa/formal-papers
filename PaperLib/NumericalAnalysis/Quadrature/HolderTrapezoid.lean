module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Trapezoidal Quadrature for Functions with Hölder Continuous Derivative

This module develops first-order Peano representations and sharp error bounds for the single-panel
trapezoidal rule on a compact real interval $[a, b]$ ($a < b$) when the derivative $f'$ satisfies a
Hölder condition $|f'(t) - f'(s)| \le C |t - s|^{\gamma}$ with exponent $\gamma > 0$:

1. **First-order Peano and midpoint-reflected representations**: integration by parts yields
   $\mathrm{trapezoidalRule}(f; a, b) - \int_a^b f(x)\,dx = \int_a^b (x - (a + b)/2) f'(x)\,dx$
   and the midpoint-reflected form
   $\int_a^{(a + b)/2} ((a + b)/2 - x)\bigl(f'(a + b - x) - f'(x)\bigr)\,dx$, together with their
   normalized average forms on $[a, b]$ ($a < b$).
2. **Automatic regularity and sharp Hölder error bounds**: the Hölder condition on $f'$ implies
   continuity (hence interval integrability) of $f'$ on $[a, b]$ without requiring an extra
   integrability assumption. Exploiting the midpoint-reflected representation gives the sharp bound
   $\lvert (f(a) + f(b))/2 - (b - a)^{-1} \int_a^b f(x)\,dx \rvert
     \le \frac{C}{4(\gamma + 2)} (b - a)^{1 + \gamma}$
   for all $\gamma > 0$, the corresponding unnormalized `intervalIntegral.trapezoidalRule` bound
   $\frac{C}{4(\gamma + 2)} (b - a)^{2 + \gamma}$, the Dragomir–Mabizela bound
   $\frac{C}{(\gamma + 2)(\gamma + 3)} (b - a)^{1 + \gamma}$ for $0 < \gamma \le 1$, and its
   specialization to $[0, T]$ ($T > 0$).
3. **Sharpness, non-vacuity, and necessity witnesses**: exact saturation of both
   $\frac{C}{4(\gamma + 2)}$ and $\frac{C}{(\gamma + 2)(\gamma + 3)}$ at $\gamma = 1$ on
   $f(x) = x^2$ over $[0, T]$ ($C = 2$, error $T^2 / 6$); strict improvement of the sharp constant
   over the Dragomir–Mabizela constant for $0 < \gamma < 1$, with exact saturation of the sharp
   bound at $\gamma = 1/2$ on $f(x) = |x| \sqrt{|x|}$ over $[-1, 1]$; and counterexamples showing
   that neither global differentiability/Hölder continuity of $f'$ (via $f(x) = |x - 1/2|$ on
   $[0, 1]$) nor the Hölder constant $C$ can be dropped.

## Main declarations

- Peano representations: `Quadrature.trapezoidalRule_sub_integral_eq_peano`,
  `Quadrature.trapezoidalRule_sub_integral_eq_reflected`,
  `Quadrature.trapezoidal_avg_sub_integral_eq_peano`,
  `Quadrature.trapezoidal_avg_sub_integral_eq_reflected`.
- Automatic regularity: `Quadrature.continuousOn_of_holder_bound`.
- Sharp and Dragomir–Mabizela Hölder error bounds:
  `Quadrature.abs_trapezoidalRule_sub_integral_le_holder`,
  `Quadrature.abs_trapezoidal_avg_sub_integral_le_sharp`,
  `Quadrature.abs_trapezoidal_avg_sub_integral_le_dragomirMabizela`,
  `Quadrature.abs_trapezoidal_avg_sub_integral_zero_le_dragomirMabizela`.
- Sharpness and negative witnesses:
  `Quadrature.trapezoidal_avg_sub_integral_sq_zero`,
  `Quadrature.abs_trapezoidal_avg_sub_integral_sq_zero_eq_bounds`,
  `Quadrature.abs_trapezoidalRule_sub_integral_sq_zero_eq_bound`,
  `Quadrature.sharp_const_lt_dragomirMabizela_const`,
  `Quadrature.trapezoidal_holder_half_sharp_witness`,
  `Quadrature.trapezoidal_avg_sub_integral_abs_sub_half`,
  `Quadrature.trapezoidal_holder_counterexample_kink`,
  `Quadrature.trapezoidal_holder_counterexample_small_const`.
-/

@[expose] public section
noncomputable section

namespace Quadrature

open MeasureTheory Set intervalIntegral

/-! ### 1. First-Order Peano and Midpoint-Reflected Representations -/

section Peano

/-- **First-order Peano representation** for `intervalIntegral.trapezoidalRule`: if `f` has
derivative `f'` on `Set.uIcc a b` and `f'` is interval-integrable on `a..b`, then
`intervalIntegral.trapezoidalRule f a b - ∫ x in a..b, f x =
  ∫ x in a..b, (x - (a + b) / 2) * f' x`. -/
theorem trapezoidalRule_sub_integral_eq_peano {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    trapezoidalRule f a b - ∫ x in a..b, f x =
      ∫ x in a..b, (x - (a + b) / 2) * f' x := by
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ t - (a + b) / 2) 1 x := fun x _ ↦
    (hasDerivAt_id x).sub_const ((a + b) / 2)
  have hibp := integral_mul_deriv_eq_deriv_mul hu hf intervalIntegrable_const hf'
  rw [hibp, trapezoidalRule_def]
  simp only [one_mul]
  ring

/-- **Midpoint-reflected first-order Peano representation** for
`intervalIntegral.trapezoidalRule`: if `f` has derivative `f'` on `Set.uIcc a b` and `f'` is
interval-integrable on `a..b`, then
`intervalIntegral.trapezoidalRule f a b - ∫ x in a..b, f x =
  ∫ x in a..((a + b) / 2), ((a + b) / 2 - x) * (f' (a + b - x) - f' x)`. -/
theorem trapezoidalRule_sub_integral_eq_reflected {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    trapezoidalRule f a b - ∫ x in a..b, f x =
      ∫ x in a..((a + b) / 2), ((a + b) / 2 - x) * (f' (a + b - x) - f' x) := by
  let m : ℝ := (a + b) / 2
  have hm_mem : m ∈ uIcc a b := by
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab]
      exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    · rw [uIcc_of_ge hba]
      exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hsub_left : uIcc a m ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc hm_mem
  have hsub_right : uIcc m b ⊆ uIcc a b := uIcc_subset_uIcc hm_mem right_mem_uIcc
  have hker_cont : Continuous (fun x : ℝ ↦ x - m) := continuous_id.sub continuous_const
  have hint_full : IntervalIntegrable (fun x : ℝ ↦ (x - m) * f' x) volume a b := by
    simpa only [mul_comm] using hf'.continuousOn_mul hker_cont.continuousOn
  have hint_left : IntervalIntegrable (fun x : ℝ ↦ (x - m) * f' x) volume a m :=
    hint_full.mono_set hsub_left
  have hint_right : IntervalIntegrable (fun x : ℝ ↦ (x - m) * f' x) volume m b :=
    hint_full.mono_set hsub_right
  have hrefl : ∫ x in m..b, (x - m) * f' x =
      ∫ x in a..m, (m - x) * f' (a + b - x) := by
    have hcomp := integral_comp_sub_left (fun y : ℝ ↦ (y - m) * f' y) (a + b) (a := a) (b := m)
    have h1 : a + b - m = m := by dsimp [m]; ring
    have h2 : a + b - a = b := by ring
    rw [h1, h2] at hcomp
    rw [← hcomp]
    refine integral_congr fun x _ ↦ ?_
    have h3 : a + b - x - m = m - x := by dsimp [m]; ring
    rw [h3]
  have hint_refl : IntervalIntegrable (fun x : ℝ ↦ (m - x) * f' (a + b - x)) volume a m := by
    have hcomp := hint_right.comp_sub_left (a + b)
    have h1 : a + b - m = m := by dsimp [m]; ring
    have h2 : a + b - b = a := by ring
    rw [h1, h2] at hcomp
    refine hcomp.symm.congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have h3 : a + b - x - m = m - x := by dsimp [m]; ring
    rw [h3]
  rw [trapezoidalRule_sub_integral_eq_peano hf hf',
    ← integral_add_adjacent_intervals hint_left hint_right, hrefl, add_comm,
    ← integral_add hint_refl hint_left]
  refine integral_congr fun x _ ↦ ?_
  ring

/-- **Normalized first-order Peano representation** for the trapezoidal average on `[a, b]`
(`a < b`): if `f` has derivative `f'` on `Set.uIcc a b` and `f'` is interval-integrable on `a..b`,
then
`(f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x =
  (b - a)⁻¹ * ∫ x in a..b, (x - (a + b) / 2) * f' x`. -/
theorem trapezoidal_avg_sub_integral_eq_peano {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    (f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x =
      (b - a)⁻¹ * ∫ x in a..b, (x - (a + b) / 2) * f' x := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [← trapezoidalRule_sub_integral_eq_peano hf hf', trapezoidalRule_def]
  field_simp

/-- **Normalized midpoint-reflected Peano representation** for the trapezoidal average on `[a, b]`
(`a < b`): if `f` has derivative `f'` on `Set.uIcc a b` and `f'` is interval-integrable on `a..b`,
then
`(f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x =
  (b - a)⁻¹ * ∫ x in a..((a + b) / 2), ((a + b) / 2 - x) * (f' (a + b - x) - f' x)`. -/
theorem trapezoidal_avg_sub_integral_eq_reflected {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    (f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x =
      (b - a)⁻¹ * ∫ x in a..((a + b) / 2), ((a + b) / 2 - x) * (f' (a + b - x) - f' x) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [← trapezoidalRule_sub_integral_eq_reflected hf hf', trapezoidalRule_def]
  field_simp

end Peano

/-! ### 2. Automatic Continuity and Sharp Hölder-Derivative Error Bounds -/

section HolderBounds

/-- A real-valued function satisfying a pointwise Hölder condition `|g y - g x| ≤ C * |y - x| ^ γ`
with exponent `0 < γ` and constant `0 ≤ C` on a subset `s ⊆ ℝ` is continuous on `s`. -/
theorem continuousOn_of_holder_bound {g : ℝ → ℝ} {s : Set ℝ} {C γ : ℝ}
    (hγ : 0 < γ) (hC : 0 ≤ C)
    (hholder : ∀ x ∈ s, ∀ y ∈ s, |g y - g x| ≤ C * |y - x| ^ γ) :
    ContinuousOn g s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases hC.eq_or_lt with rfl | hC_pos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have h0 := hholder x hx y hy
    rw [zero_mul] at h0
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h0 hε
  · refine ⟨(ε / C) ^ (1 / γ), Real.rpow_pos_of_pos (div_pos hε hC_pos) _, fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have hpow : |y - x| ^ γ < ε / C := by
      have hlt := Real.rpow_lt_rpow (abs_nonneg (y - x)) hxy hγ
      rwa [← Real.rpow_mul (div_pos hε hC_pos).le, one_div_mul_cancel hγ.ne',
        Real.rpow_one] at hlt
    calc
      |g y - g x| ≤ C * |y - x| ^ γ := hholder x hx y hy
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hpow hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Closed-form evaluation of `∫ x in a..((a + b) / 2), ((a + b) / 2 - x) ^ (1 + γ)` for
`a < b` and `0 < γ`. -/
private lemma integral_half_sub_rpow {a b γ : ℝ} (hab : a < b) (hγ : 0 < γ) :
    ∫ x in a..((a + b) / 2), ((a + b) / 2 - x) ^ (1 + γ) =
      (b - a) ^ (2 + γ) / (4 * 2 ^ γ * (γ + 2)) := by
  let m : ℝ := (a + b) / 2
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hma : m - a = (b - a) / 2 := by dsimp [m]; ring
  have hcomp := integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 + γ)) m (a := a) (b := m)
  rw [sub_self, hma] at hcomp
  change ∫ x in a..m, (m - x) ^ (1 + γ) = (b - a) ^ (2 + γ) / (4 * 2 ^ γ * (γ + 2))
  rw [hcomp, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 + γ))]
  have hexp : 1 + γ + 1 = 2 + γ := by ring
  have hzero : (0 : ℝ) ^ (2 + γ) = 0 := Real.zero_rpow (by linarith)
  rw [hexp, hzero, sub_zero, Real.div_rpow hba_pos.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  have h2γ : (2 : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos two_pos γ).ne'
  have hγ2 : γ + 2 ≠ 0 := by linarith
  have h2γ' : 2 + γ ≠ 0 := by linarith
  field_simp
  ring

/-- **Sharp Hölder-derivative error bound for `intervalIntegral.trapezoidalRule`**: for `a < b`,
`0 < γ`, and `0 ≤ C`, if `f` has derivative `f'` on `Icc a b` satisfying
`|f' t - f' s| ≤ C * |t - s| ^ γ` on `Icc a b`, then
`|intervalIntegral.trapezoidalRule f a b - ∫ x in a..b, f x| ≤
  C / (4 * (γ + 2)) * (b - a) ^ (2 + γ)`. -/
theorem abs_trapezoidalRule_sub_integral_le_holder {f f' : ℝ → ℝ} {a b C γ : ℝ}
    (hab : a < b) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hholder : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f' t - f' s| ≤ C * |t - s| ^ γ) :
    |trapezoidalRule f a b - ∫ x in a..b, f x| ≤
      C / (4 * (γ + 2)) * (b - a) ^ (2 + γ) := by
  let m : ℝ := (a + b) / 2
  have hm_le : a ≤ m := by dsimp [m]; linarith
  have hf'_cont : ContinuousOn f' (Icc a b) :=
    continuousOn_of_holder_bound hγ hC hholder
  have hf'_int : IntervalIntegrable f' volume a b :=
    hf'_cont.intervalIntegrable_of_Icc hab.le
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
  rw [trapezoidalRule_sub_integral_eq_reflected (huIcc ▸ hf) hf'_int]
  change |∫ x in a..m, (m - x) * (f' (a + b - x) - f' x)| ≤
    C / (4 * (γ + 2)) * (b - a) ^ (2 + γ)
  have hsub_left : Icc a m ⊆ Icc a b :=
    fun x hx ↦ ⟨hx.1, by dsimp [m] at hx; linarith [hx.2]⟩
  have hcont_diff : ContinuousOn (fun x : ℝ ↦ (m - x) * (f' (a + b - x) - f' x)) (Icc a m) := by
    refine (continuous_const.sub continuous_id).continuousOn.mul ?_
    refine ContinuousOn.sub ?_ (hf'_cont.mono hsub_left)
    refine hf'_cont.comp (continuous_const.sub continuous_id).continuousOn fun x hx ↦ ?_
    exact ⟨by dsimp [m] at hx; linarith [hx.2], by linarith [hx.1]⟩
  have hint_lhs : IntervalIntegrable
      (fun x : ℝ ↦ |(m - x) * (f' (a + b - x) - f' x)|) volume a m :=
    hcont_diff.abs.intervalIntegrable_of_Icc hm_le
  have hcont_rhs : ContinuousOn (fun x : ℝ ↦ (m - x) ^ (1 + γ)) (Icc a m) := by
    refine ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn fun x _ ↦ ?_
    exact Or.inr (by linarith)
  have hint_rhs : IntervalIntegrable (fun x : ℝ ↦ (C * 2 ^ γ) * (m - x) ^ (1 + γ)) volume a m :=
    (continuousOn_const.mul hcont_rhs).intervalIntegrable_of_Icc hm_le
  have hpointwise : ∀ x ∈ Icc a m,
      |(m - x) * (f' (a + b - x) - f' x)| ≤ (C * 2 ^ γ) * (m - x) ^ (1 + γ) := by
    intro x hx
    have hmx : 0 ≤ m - x := sub_nonneg.mpr hx.2
    have hx_mem : x ∈ Icc a b := hsub_left hx
    have hrx_mem : a + b - x ∈ Icc a b :=
      ⟨by dsimp [m] at hx; linarith [hx.2], by linarith [hx.1]⟩
    have hdiff : a + b - x - x = 2 * (m - x) := by dsimp [m]; ring
    have hhold := hholder x hx_mem (a + b - x) hrx_mem
    rw [hdiff, abs_of_nonneg (mul_nonneg zero_le_two hmx),
      Real.mul_rpow zero_le_two hmx] at hhold
    rw [abs_mul, abs_of_nonneg hmx]
    calc
      (m - x) * |f' (a + b - x) - f' x|
          ≤ (m - x) * (C * (2 ^ γ * (m - x) ^ γ)) := mul_le_mul_of_nonneg_left hhold hmx
      _ = (C * 2 ^ γ) * ((m - x) * (m - x) ^ γ) := by ring
      _ = (C * 2 ^ γ) * (m - x) ^ (1 + γ) := by
        congr 1
        rcases hmx.eq_or_lt with hzero | hpos
        · rw [← hzero, zero_mul, Real.zero_rpow (by linarith)]
        · rw [Real.rpow_add hpos, Real.rpow_one]
  calc
    |∫ x in a..m, (m - x) * (f' (a + b - x) - f' x)|
        ≤ ∫ x in a..m, |(m - x) * (f' (a + b - x) - f' x)| :=
          abs_integral_le_integral_abs hm_le
    _ ≤ ∫ x in a..m, (C * 2 ^ γ) * (m - x) ^ (1 + γ) :=
          integral_mono_on hm_le hint_lhs hint_rhs hpointwise
    _ = (C * 2 ^ γ) * ∫ x in a..m, (m - x) ^ (1 + γ) := integral_const_mul _ _
    _ = (C * 2 ^ γ) * ((b - a) ^ (2 + γ) / (4 * 2 ^ γ * (γ + 2))) := by
          rw [integral_half_sub_rpow hab hγ]
    _ = C / (4 * (γ + 2)) * (b - a) ^ (2 + γ) := by
          have h2γ : (2 : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos two_pos γ).ne'
          have hγ2 : γ + 2 ≠ 0 := by linarith
          field_simp

/-- **Sharp Hölder-derivative error bound for the trapezoidal average**: for `a < b`, `0 < γ`,
and `0 ≤ C`, if `f` has derivative `f'` on `Icc a b` satisfying `|f' t - f' s| ≤ C * |t - s| ^ γ`
on `Icc a b`, then
`|(f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x| ≤ C / (4 * (γ + 2)) * (b - a) ^ (1 + γ)`. -/
theorem abs_trapezoidal_avg_sub_integral_le_sharp {f f' : ℝ → ℝ} {a b C γ : ℝ}
    (hab : a < b) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hholder : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f' t - f' s| ≤ C * |t - s| ^ γ) :
    |(f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x| ≤
      C / (4 * (γ + 2)) * (b - a) ^ (1 + γ) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := hba_pos.ne'
  have heq : (f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x =
      (b - a)⁻¹ * (trapezoidalRule f a b - ∫ x in a..b, f x) := by
    rw [trapezoidalRule_def]
    field_simp
  rw [heq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hba_pos.le)]
  calc
    (b - a)⁻¹ * |trapezoidalRule f a b - ∫ x in a..b, f x|
        ≤ (b - a)⁻¹ * (C / (4 * (γ + 2)) * (b - a) ^ (2 + γ)) :=
          mul_le_mul_of_nonneg_left
            (abs_trapezoidalRule_sub_integral_le_holder hab hγ hC hf hholder)
            (inv_nonneg.mpr hba_pos.le)
    _ = C / (4 * (γ + 2)) * ((b - a)⁻¹ * (b - a) ^ (2 + γ)) := by ring
    _ = C / (4 * (γ + 2)) * (b - a) ^ (1 + γ) := by
          congr 1
          rw [show (2 : ℝ) + γ = 1 + (1 + γ) by ring, Real.rpow_add hba_pos, Real.rpow_one,
            inv_mul_cancel_left₀ hba_ne]

/-- **Dragomir–Mabizela trapezoidal error bound**: for `a < b`, `0 < γ ≤ 1`, and `0 ≤ C`, if `f`
has derivative `f'` on `Icc a b` satisfying `|f' t - f' s| ≤ C * |t - s| ^ γ` on `Icc a b`, then
`|(f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x| ≤
  C / ((γ + 2) * (γ + 3)) * (b - a) ^ (1 + γ)`. -/
theorem abs_trapezoidal_avg_sub_integral_le_dragomirMabizela {f f' : ℝ → ℝ} {a b C γ : ℝ}
    (hab : a < b) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hholder : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f' t - f' s| ≤ C * |t - s| ^ γ) :
    |(f a + f b) / 2 - (b - a)⁻¹ * ∫ x in a..b, f x| ≤
      C / ((γ + 2) * (γ + 3)) * (b - a) ^ (1 + γ) := by
  have hsharp := abs_trapezoidal_avg_sub_integral_le_sharp hab hγ hC hf hholder
  have hconst : C / (4 * (γ + 2)) ≤ C / ((γ + 2) * (γ + 3)) := by
    have hden_pos : 0 < (γ + 2) * (γ + 3) := by positivity
    have hden_le : (γ + 2) * (γ + 3) ≤ 4 * (γ + 2) := by nlinarith
    exact div_le_div_of_nonneg_left hC hden_pos hden_le
  have hpow_nn : 0 ≤ (b - a) ^ (1 + γ) := Real.rpow_nonneg (sub_pos.mpr hab).le _
  exact hsharp.trans (mul_le_mul_of_nonneg_right hconst hpow_nn)

/-- **Dragomir–Mabizela trapezoidal error bound on `[0, T]`**: for `0 < T`, `0 < γ ≤ 1`, and
`0 ≤ C`, if `f` has derivative `f'` on `Icc 0 T` satisfying `|f' t - f' s| ≤ C * |t - s| ^ γ` on
`Icc 0 T`, then
`|(f 0 + f T) / 2 - (1 / T) * ∫ x in 0..T, f x| ≤ C / ((γ + 2) * (γ + 3)) * T ^ (1 + γ)`. -/
theorem abs_trapezoidal_avg_sub_integral_zero_le_dragomirMabizela {f f' : ℝ → ℝ} {T C γ : ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc (0 : ℝ) T, HasDerivAt f (f' x) x)
    (hholder : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, |f' t - f' s| ≤ C * |t - s| ^ γ) :
    |(f 0 + f T) / 2 - (1 / T) * ∫ x in (0 : ℝ)..T, f x| ≤
      C / ((γ + 2) * (γ + 3)) * T ^ (1 + γ) := by
  simpa only [sub_zero, one_div] using
    abs_trapezoidal_avg_sub_integral_le_dragomirMabizela hT hγ hγ1 hC hf hholder

end HolderBounds

/-! ### 3. Sharpness, Non-Vacuity, and Counterexample Witnesses -/

section Witnesses

/-- Exact trapezoidal average error for `f x = x ^ 2` on `[0, T]` (`0 < T`):
`((0 ^ 2 + T ^ 2) / 2 - (1 / T) * ∫ x in 0..T, x ^ 2) = T ^ 2 / 6`. -/
theorem trapezoidal_avg_sub_integral_sq_zero {T : ℝ} (hT : 0 < T) :
    ((0 : ℝ) ^ 2 + T ^ 2) / 2 - (1 / T) * ∫ x in (0 : ℝ)..T, x ^ 2 = T ^ 2 / 6 := by
  rw [integral_pow]
  have hT_ne : T ≠ 0 := hT.ne'
  field_simp
  ring

/-- **Exact saturation at `γ = 1`**: for `f x = x ^ 2` on `[0, T]` (`0 < T`), `f'` satisfies the
`γ = 1` Hölder bound with `C = 2`, and the trapezoidal average error attains BOTH the sharp bound
`C / (4 * (γ + 2)) * T ^ (1 + γ)` and the Dragomir–Mabizela bound
`C / ((γ + 2) * (γ + 3)) * T ^ (1 + γ)` with exact equality `T ^ 2 / 6`. -/
theorem abs_trapezoidal_avg_sub_integral_sq_zero_eq_bounds {T : ℝ} (hT : 0 < T) :
    (∀ x ∈ Icc (0 : ℝ) T, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x) ∧
    (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, |2 * t - 2 * s| ≤ 2 * |t - s| ^ (1 : ℝ)) ∧
    |((0 : ℝ) ^ 2 + T ^ 2) / 2 - (1 / T) * ∫ x in (0 : ℝ)..T, x ^ 2| =
      2 / (4 * ((1 : ℝ) + 2)) * T ^ ((1 : ℝ) + 1) ∧
    |((0 : ℝ) ^ 2 + T ^ 2) / 2 - (1 / T) * ∫ x in (0 : ℝ)..T, x ^ 2| =
      2 / (((1 : ℝ) + 2) * ((1 : ℝ) + 3)) * T ^ ((1 : ℝ) + 1) := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) T, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    intro x _
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 x
  have hhold : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      |2 * t - 2 * s| ≤ 2 * |t - s| ^ (1 : ℝ) := by
    intro s _ t _
    rw [Real.rpow_one, show 2 * t - 2 * s = 2 * (t - s) by ring, abs_mul,
      abs_of_nonneg zero_le_two]
  have herr : |((0 : ℝ) ^ 2 + T ^ 2) / 2 - (1 / T) * ∫ x in (0 : ℝ)..T, x ^ 2| = T ^ 2 / 6 := by
    rw [trapezoidal_avg_sub_integral_sq_zero hT, abs_of_nonneg (by positivity)]
  have hpow : T ^ ((1 : ℝ) + 1) = T ^ 2 := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  refine ⟨hderiv, hhold, ?_, ?_⟩
  · rw [herr, hpow]
    ring
  · rw [herr, hpow]
    ring

/-- **Exact saturation of the unnormalized `trapezoidalRule` Hölder bound at `γ = 1`**: for
`f x = x ^ 2` on `[0, T]` (`0 < T`),
`|intervalIntegral.trapezoidalRule (fun x ↦ x ^ 2) 0 T - ∫ x in 0..T, x ^ 2| =
  2 / (4 * (1 + 2)) * (T - 0) ^ (2 + 1)`. -/
theorem abs_trapezoidalRule_sub_integral_sq_zero_eq_bound {T : ℝ} (hT : 0 < T) :
    |trapezoidalRule (fun x : ℝ ↦ x ^ 2) 0 T - ∫ x in (0 : ℝ)..T, x ^ 2| =
      2 / (4 * ((1 : ℝ) + 2)) * (T - 0) ^ (2 + (1 : ℝ)) := by
  rw [trapezoidalRule_def, integral_pow, sub_zero,
    show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have heq : T / 2 * ((0 : ℝ) ^ 2 + T ^ 2) - (T ^ (2 + 1) - (0 : ℝ) ^ (2 + 1)) / ((2 : ℕ) + 1) =
      T ^ 3 / 6 := by
    norm_num
    ring
  rw [heq, abs_of_nonneg (by positivity)]
  ring

/-- For `0 < C` and `0 < γ < 1`, the sharp constant `C / (4 * (γ + 2))` is strictly smaller than
the Dragomir–Mabizela constant `C / ((γ + 2) * (γ + 3))`. -/
theorem sharp_const_lt_dragomirMabizela_const {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hγ1 : γ < 1) :
    C / (4 * (γ + 2)) < C / ((γ + 2) * (γ + 3)) := by
  have hden1 : 0 < (γ + 2) * (γ + 3) := by positivity
  have hlt : (γ + 2) * (γ + 3) < 4 * (γ + 2) := by nlinarith
  exact div_lt_div_of_pos_left hC hden1 hlt

/-- Derivative of the symmetric `C^{1, 1/2}` witness `x ↦ |x| * √|x|` at every `x ∈ ℝ`. -/
private lemma hasDerivAt_abs_mul_sqrt_abs (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| * Real.sqrt |t|)
      (if 0 ≤ x then (3 / 2 : ℝ) * Real.sqrt x else -((3 / 2 : ℝ) * Real.sqrt (-x))) x := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · simp only [not_le.mpr hx_neg, ↓reduceIte]
    have hneg_pos : 0 < -x := neg_pos.mpr hx_neg
    have hsqrt_ne : Real.sqrt (-x) ≠ 0 := (Real.sqrt_pos.mpr hneg_pos).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t))
        ((1 / (2 * Real.sqrt (-x))) * (-1)) x :=
      (Real.hasDerivAt_sqrt hneg_pos.ne').comp x h1
    have hmul : HasDerivAt (fun t : ℝ ↦ -t * Real.sqrt (-t))
        ((-1) * Real.sqrt (-x) + (-x) * (1 / (2 * Real.sqrt (-x)) * -1)) x :=
      h1.mul h2
    have hderiv_eq : (-1) * Real.sqrt (-x) + (-x) * (1 / (2 * Real.sqrt (-x)) * (-1)) =
        -((3 / 2 : ℝ) * Real.sqrt (-x)) := by
      have hsq : Real.sqrt (-x) * Real.sqrt (-x) = -x := Real.mul_self_sqrt hneg_pos.le
      field_simp
      linarith
    rw [hderiv_eq] at hmul
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx_neg] with t ht
    rw [abs_of_neg ht]
  · simp only [le_refl, ↓reduceIte, Real.sqrt_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hzero : |(0 : ℝ)| * Real.sqrt |(0 : ℝ)| = 0 := by simp
    have hlim : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt |t|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ ↦ Real.sqrt |t|) := continuous_abs.sqrt
      have htend : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt |t|) (nhds (0 : ℝ))
          (nhds (Real.sqrt |(0 : ℝ)|)) := hc.continuousAt.tendsto
      rw [abs_zero, Real.sqrt_zero] at htend
      exact htend.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    rw [hzero, sub_zero, zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv,
      abs_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel_left₀ (abs_ne_zero.mpr ht_ne)]
  · simp only [hx_pos.le, ↓reduceIte]
    have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt t)
        (1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))) x :=
      (hasDerivAt_id' x).mul (Real.hasDerivAt_sqrt hx_pos.ne')
    have hderiv_eq : 1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x)) = (3 / 2 : ℝ) * Real.sqrt x := by
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      field_simp
      linarith
    rw [hderiv_eq] at hmul
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx_pos] with t ht
    rw [abs_of_pos ht]

/-- Pointwise `(1 / 2)`-Hölder inequality for the derivative of `x ↦ |x| * √|x|`. -/
private lemma holder_half_deriv_abs_mul_sqrt_abs (s t : ℝ) :
    |(if 0 ≤ t then (3 / 2 : ℝ) * Real.sqrt t else -((3 / 2 : ℝ) * Real.sqrt (-t))) -
      (if 0 ≤ s then (3 / 2 : ℝ) * Real.sqrt s else -((3 / 2 : ℝ) * Real.sqrt (-s)))| ≤
      ((3 / 2 : ℝ) * Real.sqrt 2) * |t - s| ^ (1 / 2 : ℝ) := by
  have hsqrt_half : |t - s| ^ (1 / 2 : ℝ) = Real.sqrt |t - s| := (Real.sqrt_eq_rpow _).symm
  rw [hsqrt_half]
  have hdiff_le : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt 2 * Real.sqrt |u - v| := by
    intro u v hu hv
    have h1 : |Real.sqrt u - Real.sqrt v| ≤ Real.sqrt |u - v| := by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rcases le_total u v with huv | hvu
      · have hsq : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
        rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
        have hsq_u := Real.mul_self_sqrt hu
        have hsq_v := Real.mul_self_sqrt hv
        nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
      · have hsq : Real.sqrt v ≤ Real.sqrt u := Real.sqrt_le_sqrt hvu
        rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
        have hsq_u := Real.mul_self_sqrt hu
        have hsq_v := Real.mul_self_sqrt hv
        nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc
      |Real.sqrt u - Real.sqrt v| ≤ 1 * Real.sqrt |u - v| := by simpa only [one_mul] using h1
      _ ≤ Real.sqrt 2 * Real.sqrt |u - v| :=
        mul_le_mul_of_nonneg_right h1le (Real.sqrt_nonneg _)
  have hsum_le : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      Real.sqrt u + Real.sqrt v ≤ Real.sqrt 2 * Real.sqrt (u + v) := by
    intro u v hu hv
    rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg u)
      (Real.sqrt_nonneg v))]
    refine Real.sqrt_le_sqrt ?_
    have hsq_u := Real.mul_self_sqrt hu
    have hsq_v := Real.mul_self_sqrt hv
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v)]
  by_cases ht : 0 ≤ t <;> by_cases hs : 0 ≤ s
  · simp only [ht, ↓reduceIte, hs, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdiff_le ht hs) (by norm_num)
  · have hs_neg : 0 ≤ -s := by linarith
    simp only [ht, ↓reduceIte, hs]
    rw [sub_neg_eq_add, ← mul_add, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_assoc,
      abs_of_nonneg (by linarith : 0 ≤ t - s), show t - s = t + (-s) by ring]
    exact mul_le_mul_of_nonneg_left (hsum_le ht hs_neg) (by norm_num)
  · have ht_neg : 0 ≤ -t := by linarith
    simp only [ht, ↓reduceIte, hs]
    rw [show -((3 / 2 : ℝ) * Real.sqrt (-t)) - (3 / 2 : ℝ) * Real.sqrt s =
      -((3 / 2 : ℝ) * (Real.sqrt (-t) + Real.sqrt s)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), mul_assoc,
      abs_of_nonpos (by linarith : t - s ≤ 0), show -(t - s) = -t + s by ring]
    exact mul_le_mul_of_nonneg_left (hsum_le ht_neg hs) (by norm_num)
  · have ht_neg : 0 ≤ -t := by linarith
    have hs_neg : 0 ≤ -s := by linarith
    simp only [ht, ↓reduceIte, hs]
    rw [show -((3 / 2 : ℝ) * Real.sqrt (-t)) - -((3 / 2 : ℝ) * Real.sqrt (-s)) =
        (3 / 2 : ℝ) * (Real.sqrt (-s) - Real.sqrt (-t)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_assoc,
      show |t - s| = |-s - -t| by rw [show -s - -t = t - s by ring]]
    exact mul_le_mul_of_nonneg_left (hdiff_le hs_neg ht_neg) (by norm_num)

/-- **Sharpness and strict improvement witness at `γ = 1 / 2`**: for `f(x) = |x| * √|x|` on
`[-1, 1]` with `γ = 1 / 2` and `C = (3 / 2) * √2`, `f` satisfies all hypotheses of the
Hölder-derivative trapezoidal bounds, its trapezoidal average error attains the sharp bound
`C / (4 * (γ + 2)) * (b - a) ^ (1 + γ) = 3 / 5` with exact equality, and this bound is strictly
smaller than the Dragomir–Mabizela bound `C / ((γ + 2) * (γ + 3)) * (b - a) ^ (1 + γ) = 24 / 35`.
-/
theorem trapezoidal_holder_half_sharp_witness :
    let f : ℝ → ℝ := fun x ↦ |x| * Real.sqrt |x|
    let f' : ℝ → ℝ := fun x ↦
      if 0 ≤ x then (3 / 2 : ℝ) * Real.sqrt x else -((3 / 2 : ℝ) * Real.sqrt (-x))
    let C : ℝ := (3 / 2 : ℝ) * Real.sqrt 2
    let γ : ℝ := 1 / 2
    (∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (f' x) x) ∧
    (∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, |f' t - f' s| ≤ C * |t - s| ^ γ) ∧
    |(f (-1) + f 1) / 2 - (1 - (-1 : ℝ))⁻¹ * ∫ x in (-1 : ℝ)..1, f x| =
      C / (4 * (γ + 2)) * (1 - (-1 : ℝ)) ^ (1 + γ) ∧
    C / (4 * (γ + 2)) * (1 - (-1 : ℝ)) ^ (1 + γ) <
      C / ((γ + 2) * (γ + 3)) * (1 - (-1 : ℝ)) ^ (1 + γ) := by
  intro f f' C γ
  have hcont : Continuous f := continuous_abs.mul continuous_abs.sqrt
  have hint_pos : ∫ x in (0 : ℝ)..1, f x = 2 / 5 := by
    have hcongr : ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, x ^ (3 / 2 : ℝ) := by
      refine integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      dsimp only [f]
      rw [abs_of_nonneg hx.1, Real.sqrt_eq_rpow]
      rcases hx.1.eq_or_lt with rfl | hx_pos
      · rw [zero_mul, Real.zero_rpow (by norm_num)]
      · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one]
    rw [hcongr, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 3 / 2))]
    norm_num
  have hint_full : ∫ x in (-1 : ℝ)..1, f x = 4 / 5 := by
    rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable (-1) 0)
      (hcont.intervalIntegrable 0 1)]
    have hneg : ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f x := by
      have hcomp := integral_comp_neg f (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine integral_congr fun x _ ↦ ?_
      dsimp only [f]
      rw [abs_neg]
    rw [hneg, hint_pos]
    norm_num
  have h2pow : (1 - (-1 : ℝ)) ^ (1 + γ) = 2 * Real.sqrt 2 := by
    rw [show (1 : ℝ) - -1 = 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      show γ = 1 / 2 by rfl, ← Real.sqrt_eq_rpow]
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  have hsharp_val : C / (4 * (γ + 2)) * (1 - (-1 : ℝ)) ^ (1 + γ) = 3 / 5 := by
    rw [h2pow]
    dsimp only [C, γ]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    nlinarith
  refine ⟨fun x _ ↦ hasDerivAt_abs_mul_sqrt_abs x,
    fun s _ t _ ↦ holder_half_deriv_abs_mul_sqrt_abs s t, ?_, ?_⟩
  · rw [hint_full, hsharp_val]
    dsimp only [f]
    norm_num
  · refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 - -1) _)
    exact sharp_const_lt_dragomirMabizela_const hC_pos (by norm_num : (0 : ℝ) < γ)
      (by norm_num : γ < 1)

/-- Exact trapezoidal average error for the kinked continuous function `x ↦ |x - 1 / 2|` on
`[0, 1]`: `((|0 - 1 / 2| + |1 - 1 / 2|) / 2 - (1 - 0)⁻¹ * ∫ x in 0..1, |x - 1 / 2|) = 1 / 4`. -/
theorem trapezoidal_avg_sub_integral_abs_sub_half :
    (|(0 : ℝ) - 1 / 2| + |1 - 1 / 2|) / 2 -
      (1 - (0 : ℝ))⁻¹ * ∫ x in (0 : ℝ)..1, |x - 1 / 2| = 1 / 4 := by
  have hcont : Continuous (fun x : ℝ ↦ |x - 1 / 2|) :=
    (continuous_id.sub continuous_const).abs
  have hint_left : ∫ x in (0 : ℝ)..(1 / 2), |x - 1 / 2| = 1 / 8 := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / 2), |x - 1 / 2| =
        ∫ x in (0 : ℝ)..(1 / 2), ((1 / 2 : ℝ) - x) := by
      refine integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
    rw [hcongr, intervalIntegral.integral_sub (f := fun _ ↦ (1 / 2 : ℝ)) (g := fun x : ℝ ↦ x)
      intervalIntegrable_const (continuous_id.intervalIntegrable (0 : ℝ) (1 / 2)),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  have hint_right : ∫ x in (1 / 2 : ℝ)..1, |x - 1 / 2| = 1 / 8 := by
    have hcongr : ∫ x in (1 / 2 : ℝ)..1, |x - 1 / 2| =
        ∫ x in (1 / 2 : ℝ)..1, (x - (1 / 2 : ℝ)) := by
      refine integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      rw [abs_of_nonneg (by linarith [hx.1])]
    rw [hcongr, intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ ↦ (1 / 2 : ℝ))
      (continuous_id.intervalIntegrable (1 / 2 : ℝ) 1) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hint : ∫ x in (0 : ℝ)..1, |x - 1 / 2| = 1 / 4 := by
    rw [← integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1 / 2))
      (hcont.intervalIntegrable (1 / 2) 1), hint_left, hint_right]
    norm_num
  rw [hint]
  norm_num

/-- **Negative witness (kinked derivative)**: `f(x) = |x - 1 / 2|` is continuous on `[0, 1]` and
differentiable everywhere except `x = 1 / 2` with constant (`0`-Hölder) derivatives `-1` on
`[0, 1 / 2)` and `1` on `(1 / 2, 1]`, yet its trapezoidal average error equals `1 / 4`, strictly
exceeding the sharp bound `C / (4 * (γ + 2)) * (1 - 0) ^ (1 + γ)` whenever `0 < γ` and
`C < γ + 2` (in particular for `C = 0`). -/
theorem trapezoidal_holder_counterexample_kink {C γ : ℝ} (hγ : 0 < γ) (hC : C < γ + 2) :
    let f : ℝ → ℝ := fun x ↦ |x - 1 / 2|
    ContinuousOn f (Icc (0 : ℝ) 1) ∧
    (∀ x ∈ Ico (0 : ℝ) (1 / 2), HasDerivAt f (-1) x) ∧
    (∀ x ∈ Ioc (1 / 2 : ℝ) 1, HasDerivAt f 1 x) ∧
    C / (4 * (γ + 2)) * (1 - (0 : ℝ)) ^ (1 + γ) <
      |(f 0 + f 1) / 2 - (1 - (0 : ℝ))⁻¹ * ∫ x in (0 : ℝ)..1, f x| := by
  intro f
  refine ⟨(continuous_id.sub continuous_const).abs.continuousOn, ?_, ?_, ?_⟩
  · intro x hx
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) - t) (-1) x := by
      have h : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) - t) (0 - 1) x :=
        (hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id' x)
      simpa only [zero_sub] using h
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx.2] with t ht
    dsimp only [f]
    rw [abs_of_neg (sub_neg.mpr ht), neg_sub]
  · intro x hx
    have hlin : HasDerivAt (fun t : ℝ ↦ t - (1 / 2 : ℝ)) 1 x :=
      (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx.1] with t ht
    dsimp only [f]
    rw [abs_of_pos (sub_pos.mpr ht)]
  · rw [trapezoidal_avg_sub_integral_abs_sub_half, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      sub_zero, Real.one_rpow, mul_one]
    have hpos : 0 < 4 * (γ + 2) := by linarith
    rw [div_lt_iff₀ hpos]
    linarith

/-- **Negative witness (undersized Hölder constant)**: for `f(x) = x ^ 2` on `[0, T]` (`0 < T`),
any constant `C < 2` (violating the `γ = 1` Hölder bound for `f'(x) = 2 * x`) fails both the sharp
and Dragomir–Mabizela bounds. -/
theorem trapezoidal_holder_counterexample_small_const {T C : ℝ} (hT : 0 < T) (hC : C < 2) :
    C / (4 * ((1 : ℝ) + 2)) * T ^ ((1 : ℝ) + 1) <
      |((0 : ℝ) ^ 2 + T ^ 2) / 2 - (1 / T) * ∫ x in (0 : ℝ)..T, x ^ 2| ∧
    C / (((1 : ℝ) + 2) * ((1 : ℝ) + 3)) * T ^ ((1 : ℝ) + 1) <
      |((0 : ℝ) ^ 2 + T ^ 2) / 2 - (1 / T) * ∫ x in (0 : ℝ)..T, x ^ 2| := by
  have herr : |((0 : ℝ) ^ 2 + T ^ 2) / 2 - (1 / T) * ∫ x in (0 : ℝ)..T, x ^ 2| = T ^ 2 / 6 := by
    rw [trapezoidal_avg_sub_integral_sq_zero hT, abs_of_nonneg (by positivity)]
  have hpow : T ^ ((1 : ℝ) + 1) = T ^ 2 := by
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [herr, hpow]
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
  constructor <;> nlinarith

end Witnesses

end Quadrature
