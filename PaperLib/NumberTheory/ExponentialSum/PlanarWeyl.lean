module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Smoothed van der Corput Method

This module develops the elementary $C^4$ smooth partition machinery, 1D non-stationary-phase
integration by parts, 2D Poisson summation for compactly supported $C^3$ functions, and 2D
Fejér-weighted Weyl differencing used in Titchmarsh's 1934 method for two-dimensional exponential
sums.

## Main definitions

* `PaperLib.ExponentialSum.smoothRamp`: explicit $C^4$ piecewise-polynomial ramp on $\mathbb{R}$,
  equal to $0$ on $(-\infty, 0]$, $1$ on $[1, \infty)$, and
  $x^5 (126 - 420x + 540x^2 - 315x^3 + 70x^4)$ on $(0, 1)$.
* `PaperLib.ExponentialSum.smoothBump`: $C^4$ unit bump `smoothRamp (x + 1) - smoothRamp x`
  supported in $[-1, 1]$.
* `PaperLib.ExponentialSum.dyadicShell`: $C^4$ dyadic shell
  `smoothRamp (2 * u - 1) - smoothRamp (u - 1)` supported in $[1/2, 2]$.

## Main results

* `PaperLib.ExponentialSum.contDiff_smoothRamp`, `PaperLib.ExponentialSum.sum_smoothBump_Icc`,
  `PaperLib.ExponentialSum.sum_dyadicShell_range`: regularity, bounds, and telescoping partitions
  of unity.
* `PaperLib.ExponentialSum.norm_intervalIntegral_exp_le_of_nonstationary`: 1D 3-fold
  non-stationary-phase integration by parts.
* `PaperLib.ExponentialSum.sum_eq_tsum_fourierIntegral_twoDim`: 2D Poisson summation for
  compactly supported $C^3(\mathbb{R}^2)$ functions.
* `PaperLib.ExponentialSum.norm_sum_sq_le_fejer_weyl_twoDim`: 2D Fejér-weighted Weyl
  differencing inequality.

## References

* E. C. Titchmarsh, *On Epstein's Zeta-Function (I)*, Proc. London Math. Soc. (2) **36** (1934),
  485–500.
* S.-H. Min, *On the order of $\zeta(1/2 + it)$*, Trans. Amer. Math. Soc. **65** (1949), 448–472.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, LMS Lecture Note
  Series **126**, Cambridge Univ. Press (1991), Ch. 6.
-/

public section
noncomputable section

open scoped BigOperators Real ComplexConjugate Topology
open Complex MeasureTheory Set

namespace PaperLib.ExponentialSum

/-! ### Section 1: Explicit $C^4$ polynomial cutoff and smooth partitions of unity -/

/-- Explicit $C^4$ piecewise-polynomial ramp on `ℝ`, equal to `0` for `x ≤ 0`, `1` for `x ≥ 1`,
and `x ^ 5 * (126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4)` on `(0, 1)`. -/
def smoothRamp (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else x ^ 5 * (126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4)

lemma smoothRamp_eq_zero_of_le {x : ℝ} (hx : x ≤ 0) : smoothRamp x = 0 := by
  simp [smoothRamp, hx]

lemma smoothRamp_eq_one_of_le {x : ℝ} (hx : 1 ≤ x) : smoothRamp x = 1 := by
  have hx0 : ¬ x ≤ 0 := by linarith
  simp [smoothRamp, hx0, hx]

lemma smoothRamp_eq_poly_of_mem {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    smoothRamp x = x ^ 5 * (126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4) := by
  simp [smoothRamp, not_le.mpr hx0, not_le.mpr hx1]

private def rampP0 (x : ℝ) : ℝ :=
  x ^ 5 * (126 - 420 * x + 540 * x ^ 2 - 315 * x ^ 3 + 70 * x ^ 4)

private def rampP1 (x : ℝ) : ℝ :=
  630 * x ^ 4 * (1 - x) ^ 4

private def rampP2 (x : ℝ) : ℝ :=
  2520 * x ^ 3 * (1 - x) ^ 3 * (1 - 2 * x)

private def rampP3 (x : ℝ) : ℝ :=
  2520 * x ^ 2 * (1 - x) ^ 2 * (3 - 14 * x + 14 * x ^ 2)

private def rampP4 (x : ℝ) : ℝ :=
  5040 * x * (1 - x) * (1 - 2 * x) * (3 - 21 * x + 21 * x ^ 2)

private lemma hasDerivAt_rampP0 (x : ℝ) : HasDerivAt rampP0 (rampP1 x) x := by
  unfold rampP0 rampP1
  have h :=
    (((((hasDerivAt_pow 5 x).const_mul 126).sub ((hasDerivAt_pow 6 x).const_mul 420)).add
      ((hasDerivAt_pow 7 x).const_mul 540)).sub ((hasDerivAt_pow 8 x).const_mul 315)).add
      ((hasDerivAt_pow 9 x).const_mul 70)
  convert h using 1
  · ext t; dsimp; ring
  · ring

private lemma hasDerivAt_rampP1 (x : ℝ) : HasDerivAt rampP1 (rampP2 x) x := by
  unfold rampP1 rampP2
  have h :=
    (((((hasDerivAt_pow 4 x).const_mul 630).sub ((hasDerivAt_pow 5 x).const_mul 2520)).add
      ((hasDerivAt_pow 6 x).const_mul 3780)).sub ((hasDerivAt_pow 7 x).const_mul 2520)).add
      ((hasDerivAt_pow 8 x).const_mul 630)
  convert h using 1
  · ext t; dsimp; ring
  · ring

private lemma hasDerivAt_rampP2 (x : ℝ) : HasDerivAt rampP2 (rampP3 x) x := by
  unfold rampP2 rampP3
  have h :=
    (((((hasDerivAt_pow 3 x).const_mul 2520).sub ((hasDerivAt_pow 4 x).const_mul 12600)).add
      ((hasDerivAt_pow 5 x).const_mul 22680)).sub ((hasDerivAt_pow 6 x).const_mul 17640)).add
      ((hasDerivAt_pow 7 x).const_mul 5040)
  convert h using 1
  · ext t; dsimp; ring
  · ring

private lemma hasDerivAt_rampP3 (x : ℝ) : HasDerivAt rampP3 (rampP4 x) x := by
  unfold rampP3 rampP4
  have h :=
    (((((hasDerivAt_pow 2 x).const_mul 7560).sub ((hasDerivAt_pow 3 x).const_mul 50400)).add
      ((hasDerivAt_pow 4 x).const_mul 113400)).sub ((hasDerivAt_pow 5 x).const_mul 105840)).add
      ((hasDerivAt_pow 6 x).const_mul 35280)
  convert h using 1
  · ext t; dsimp; ring
  · ring

private lemma hasDerivAt_piecewise_unit {f p p' : ℝ → ℝ} {c₀ c₁ : ℝ}
    (h_le : ∀ x ≤ 0, f x = c₀)
    (h_ge : ∀ x ≥ 1, f x = c₁)
    (h_mem : ∀ x, 0 < x → x < 1 → f x = p x)
    (hp : ∀ x, HasDerivAt p (p' x) x)
    (hp0 : p 0 = c₀) (hp1 : p 1 = c₁)
    (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) :
    ∀ x : ℝ, HasDerivAt f (if 0 < x ∧ x < 1 then p' x else 0) x := by
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hnot : ¬ (0 < x ∧ x < 1) := fun h ↦ by linarith [h.1]
    simp only [hnot, ↓reduceIte]
    have hev : f =ᶠ[𝓝 x] fun _ ↦ c₀ :=
      Filter.eventually_of_mem (Iio_mem_nhds hx0) fun y hy ↦ h_le y (le_of_lt hy)
    exact (hasDerivAt_const x c₀).congr_of_eventuallyEq hev
  · have hnot : ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < 1) := fun h ↦ lt_irrefl 0 h.1
    simp only [hnot, ↓reduceIte]
    have hleft : HasDerivWithinAt f 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) c₀).congr (fun y hy ↦ h_le y hy) (h_le 0 le_rfl)
    have hright : HasDerivWithinAt f 0 (Ici 0) 0 := by
      have hp0' : HasDerivWithinAt p 0 (Ici 0) 0 := by
        simpa [hp'0] using (hp 0).hasDerivWithinAt
      have hev : EqOn f p (Ico 0 1) := fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hy0
        · rw [h_le 0 le_rfl, hp0]
        · exact h_mem y hy0 hy.2
      have hnhds : Ico (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 := Ico_mem_nhdsGE one_pos
      exact hp0'.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hev)
        (by rw [h_le 0 le_rfl, hp0])
    exact (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hmem : 0 < x ∧ x < 1 := ⟨hx0, hx1⟩
      simp only [hmem]
      have hev : f =ᶠ[𝓝 x] p :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy ↦ h_mem y hy.1 hy.2
      exact (hp x).congr_of_eventuallyEq hev
    · have hnot : ¬ (0 < (1 : ℝ) ∧ (1 : ℝ) < 1) := fun h ↦ lt_irrefl 1 h.2
      simp only [hnot, ↓reduceIte]
      have hleft : HasDerivWithinAt f 0 (Iic 1) 1 := by
        have hp1' : HasDerivWithinAt p 0 (Iic 1) 1 := by
          simpa [hp'1] using (hp 1).hasDerivWithinAt
        have hev : EqOn f p (Ioc 0 1) := fun y hy ↦ by
          rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · rw [h_ge 1 le_rfl, hp1]
          · exact h_mem y hy.1 hy1
        have hnhds : Ioc (0 : ℝ) 1 ∈ 𝓝[Iic (1 : ℝ)] 1 := Ioc_mem_nhdsLE zero_lt_one
        exact hp1'.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hev)
          (by rw [h_ge 1 le_rfl, hp1])
      have hright : HasDerivWithinAt f 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Ici 1) c₁).congr (fun y hy ↦ h_ge y hy) (h_ge 1 le_rfl)
      exact (hleft.union hright).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
    · have hnot : ¬ (0 < x ∧ x < 1) := fun h ↦ by linarith [h.2]
      simp only [hnot, ↓reduceIte]
      have hev : f =ᶠ[𝓝 x] fun _ ↦ c₁ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun y hy ↦ h_ge y (le_of_lt hy)
      exact (hasDerivAt_const x c₁).congr_of_eventuallyEq hev

private def smoothRampD1 (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then rampP1 x else 0

private def smoothRampD2 (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then rampP2 x else 0

private def smoothRampD3 (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then rampP3 x else 0

private def smoothRampD4 (x : ℝ) : ℝ := if 0 < x ∧ x < 1 then rampP4 x else 0

private lemma hasDerivAt_smoothRamp (x : ℝ) : HasDerivAt smoothRamp (smoothRampD1 x) x :=
  hasDerivAt_piecewise_unit (c₀ := 0) (c₁ := 1)
    (fun _ h ↦ smoothRamp_eq_zero_of_le h)
    (fun _ h ↦ smoothRamp_eq_one_of_le h)
    (fun _ h0 h1 ↦ smoothRamp_eq_poly_of_mem h0 h1)
    hasDerivAt_rampP0
    (by norm_num) (by norm_num) (by simp [rampP1]) (by simp [rampP1]) x

private lemma hasDerivAt_smoothRampD1 (x : ℝ) : HasDerivAt smoothRampD1 (smoothRampD2 x) x :=
  hasDerivAt_piecewise_unit (c₀ := 0) (c₁ := 0)
    (fun y hy ↦ by simp [smoothRampD1, not_lt.mpr hy])
    (fun y hy ↦ by simp [smoothRampD1, not_lt.mpr hy])
    (fun y h0 h1 ↦ by simp [smoothRampD1, h0, h1])
    hasDerivAt_rampP1
    (by simp [rampP1]) (by simp [rampP1]) (by simp [rampP2]) (by simp [rampP2]) x

private lemma hasDerivAt_smoothRampD2 (x : ℝ) : HasDerivAt smoothRampD2 (smoothRampD3 x) x :=
  hasDerivAt_piecewise_unit (c₀ := 0) (c₁ := 0)
    (fun y hy ↦ by simp [smoothRampD2, not_lt.mpr hy])
    (fun y hy ↦ by simp [smoothRampD2, not_lt.mpr hy])
    (fun y h0 h1 ↦ by simp [smoothRampD2, h0, h1])
    hasDerivAt_rampP2
    (by simp [rampP2]) (by simp [rampP2]) (by simp [rampP3]) (by simp [rampP3]) x

private lemma hasDerivAt_smoothRampD3 (x : ℝ) : HasDerivAt smoothRampD3 (smoothRampD4 x) x :=
  hasDerivAt_piecewise_unit (c₀ := 0) (c₁ := 0)
    (fun y hy ↦ by simp [smoothRampD3, not_lt.mpr hy])
    (fun y hy ↦ by simp [smoothRampD3, not_lt.mpr hy])
    (fun y h0 h1 ↦ by simp [smoothRampD3, h0, h1])
    hasDerivAt_rampP3
    (by simp [rampP3]) (by simp [rampP3]) (by simp [rampP4]) (by simp [rampP4]) x

private lemma continuous_smoothRampD4 : Continuous smoothRampD4 := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · have hev : smoothRampD4 =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx0) fun y hy ↦ by
        simp [smoothRampD4, not_lt.mpr hy.le]
    exact continuousAt_const.congr hev.symm
  · have hleft : ContinuousWithinAt smoothRampD4 (Iic 0) 0 :=
      continuousWithinAt_const (b := (0 : ℝ)) |>.congr
        (fun y hy ↦ by simp [smoothRampD4, not_lt.mpr hy]) (by simp [smoothRampD4])
    have hright : ContinuousWithinAt smoothRampD4 (Ici 0) 0 := by
      have hp0 : ContinuousWithinAt rampP4 (Ici 0) 0 := by
        unfold rampP4; fun_prop
      have hev : EqOn smoothRampD4 rampP4 (Ico 0 1) := fun y hy ↦ by
        rcases eq_or_lt_of_le hy.1 with rfl | hy0
        · simp [smoothRampD4, rampP4]
        · simp [smoothRampD4, hy0, hy.2]
      have hnhds : Ico (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 := Ico_mem_nhdsGE one_pos
      exact hp0.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hev)
        (by simp [smoothRampD4, rampP4])
    exact (hleft.union hright).continuousAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hev : smoothRampD4 =ᶠ[𝓝 x] rampP4 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx0 hx1) fun y hy ↦ by
          simp [smoothRampD4, hy.1, hy.2]
      have hc : ContinuousAt rampP4 x := by unfold rampP4; fun_prop
      exact hc.congr hev.symm
    · have hleft : ContinuousWithinAt smoothRampD4 (Iic 1) 1 := by
        have hp1 : ContinuousWithinAt rampP4 (Iic 1) 1 := by
          unfold rampP4; fun_prop
        have hev : EqOn smoothRampD4 rampP4 (Ioc 0 1) := fun y hy ↦ by
          rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · simp [smoothRampD4, rampP4]
          · simp [smoothRampD4, hy.1, hy1]
        have hnhds : Ioc (0 : ℝ) 1 ∈ 𝓝[Iic (1 : ℝ)] 1 := Ioc_mem_nhdsLE zero_lt_one
        exact hp1.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hev)
          (by simp [smoothRampD4, rampP4])
      have hright : ContinuousWithinAt smoothRampD4 (Ici 1) 1 :=
        continuousWithinAt_const (b := (0 : ℝ)) |>.congr
          (fun y hy ↦ by simp [smoothRampD4, not_lt.mpr hy]) (by simp [smoothRampD4])
      exact (hleft.union hright).continuousAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
    · have hev : smoothRampD4 =ᶠ[𝓝 x] fun _ ↦ 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun y hy ↦ by
          simp [smoothRampD4, not_lt.mpr hy.le]
      exact continuousAt_const.congr hev.symm

lemma contDiff_smoothRamp : ContDiff ℝ 4 smoothRamp := by
  have h3 : ContDiff ℝ (1 : ℕ) smoothRampD3 :=
    contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hasDerivAt_smoothRampD3 x).differentiableAt,
        by simpa [funext fun x ↦ (hasDerivAt_smoothRampD3 x).deriv] using continuous_smoothRampD4⟩
  have h2 : ContDiff ℝ (2 : ℕ) smoothRampD2 :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
      ⟨fun x ↦ (hasDerivAt_smoothRampD2 x).differentiableAt, by simp,
        by simpa [funext fun x ↦ (hasDerivAt_smoothRampD2 x).deriv] using h3⟩
  have h1 : ContDiff ℝ (3 : ℕ) smoothRampD1 :=
    (contDiff_succ_iff_deriv (n := (2 : ℕ))).mpr
      ⟨fun x ↦ (hasDerivAt_smoothRampD1 x).differentiableAt, by simp,
        by simpa [funext fun x ↦ (hasDerivAt_smoothRampD1 x).deriv] using h2⟩
  exact (contDiff_succ_iff_deriv (n := (3 : ℕ))).mpr
    ⟨fun x ↦ (hasDerivAt_smoothRamp x).differentiableAt, by simp,
      by simpa [funext fun x ↦ (hasDerivAt_smoothRamp x).deriv] using h1⟩

lemma monotone_smoothRamp : Monotone smoothRamp := by
  refine monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_smoothRamp x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_smoothRamp x).deriv]
  unfold smoothRampD1 rampP1
  split_ifs <;> positivity

lemma smoothRamp_nonneg (x : ℝ) : 0 ≤ smoothRamp x := by
  by_cases hx : x ≤ 0
  · rw [smoothRamp_eq_zero_of_le hx]
  · rw [← smoothRamp_eq_zero_of_le (le_refl 0)]
    exact monotone_smoothRamp (le_of_not_ge hx)

lemma smoothRamp_le_one (x : ℝ) : smoothRamp x ≤ 1 := by
  by_cases hx : 1 ≤ x
  · rw [smoothRamp_eq_one_of_le hx]
  · rw [← smoothRamp_eq_one_of_le (le_refl 1)]
    exact monotone_smoothRamp (le_of_not_ge hx)

lemma abs_iteratedDeriv_smoothRamp_le (j : ℕ) (hj : j ≤ 4) (x : ℝ) :
    |iteratedDeriv j smoothRamp x| ≤ 15120 := by
  have hd1 : deriv smoothRamp = smoothRampD1 := funext fun y ↦ (hasDerivAt_smoothRamp y).deriv
  have hd2 : deriv smoothRampD1 = smoothRampD2 := funext fun y ↦ (hasDerivAt_smoothRampD1 y).deriv
  have hd3 : deriv smoothRampD2 = smoothRampD3 := funext fun y ↦ (hasDerivAt_smoothRampD2 y).deriv
  have hd4 : deriv smoothRampD3 = smoothRampD4 := funext fun y ↦ (hasDerivAt_smoothRampD3 y).deriv
  rcases Nat.le_iff_lt_or_eq.mp hj with hj4 | rfl
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hj4) with hj3 | rfl
    · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hj3) with hj2 | rfl
      · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hj2) with hj1 | rfl
        · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj1
          rw [iteratedDeriv_zero, abs_of_nonneg (smoothRamp_nonneg x)]
          exact (smoothRamp_le_one x).trans (by norm_num)
        · rw [iteratedDeriv_one, hd1]
          unfold smoothRampD1 rampP1
          split_ifs with h
          · rw [abs_of_nonneg (by positivity)]
            have hx1 : x ^ 4 ≤ 1 := pow_le_one₀ h.1.le h.2.le
            have hx2 : (1 - x) ^ 4 ≤ 1 := pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])
            calc 630 * x ^ 4 * (1 - x) ^ 4 ≤ 630 * 1 * 1 := by gcongr
              _ ≤ 15120 := by norm_num
          · norm_num
      · rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
        unfold smoothRampD2 rampP2
        split_ifs with h
        · have hx1 : x ^ 3 ≤ 1 := pow_le_one₀ h.1.le h.2.le
          have hx2 : (1 - x) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])
          have hx2nn : 0 ≤ (1 - x) ^ 3 := pow_nonneg (by linarith [h.2]) 3
          have h12 : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
          have hnn : 0 ≤ 2520 * x ^ 3 * (1 - x) ^ 3 :=
            mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg h.1.le 3)) hx2nn
          rw [abs_mul, abs_of_nonneg hnn]
          calc 2520 * x ^ 3 * (1 - x) ^ 3 * |1 - 2 * x| ≤ 2520 * 1 * 1 * 1 := by gcongr
            _ ≤ 15120 := by norm_num
        · norm_num
    · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]
      unfold smoothRampD3 rampP3
      split_ifs with h
      · have hx1 : x ^ 2 ≤ 1 := pow_le_one₀ h.1.le h.2.le
        have hx2 : (1 - x) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])
        have h3 : |3 - 14 * x + 14 * x ^ 2| ≤ 3 := by
          have hs : 0 ≤ x * (1 - x) := mul_nonneg h.1.le (by linarith [h.2])
          have hs2 : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
          rw [abs_le]
          constructor <;> nlinarith
        have hnn : 0 ≤ 2520 * x ^ 2 * (1 - x) ^ 2 := by positivity
        rw [abs_mul, abs_of_nonneg hnn]
        calc 2520 * x ^ 2 * (1 - x) ^ 2 * |3 - 14 * x + 14 * x ^ 2| ≤ 2520 * 1 * 1 * 3 := by
              gcongr
          _ ≤ 15120 := by norm_num
      · norm_num
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hd1, hd2, hd3, hd4]
    unfold smoothRampD4 rampP4
    split_ifs with h
    · have h1 : |x * (1 - x)| ≤ 1 := abs_le.mpr ⟨by nlinarith [h.1, h.2], by nlinarith [h.1, h.2]⟩
      have h2 : |1 - 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
      have h3 : |3 - 21 * x + 21 * x ^ 2| ≤ 3 := by
        have hs : 0 ≤ x * (1 - x) := mul_nonneg h.1.le (by linarith [h.2])
        have hs2 : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
        rw [abs_le]
        constructor <;> nlinarith
      calc |5040 * x * (1 - x) * (1 - 2 * x) * (3 - 21 * x + 21 * x ^ 2)|
          = 5040 * |x * (1 - x)| * |1 - 2 * x| * |3 - 21 * x + 21 * x ^ 2| := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5040)]
            ring
        _ ≤ 5040 * 1 * 1 * 3 := by gcongr
        _ = 15120 := by norm_num
    · norm_num

/-- Explicit $C^4$ unit bump supported in `[-1, 1]`, forming an integer partition of unity. -/
def smoothBump (x : ℝ) : ℝ :=
  smoothRamp (x + 1) - smoothRamp x

lemma smoothBump_nonneg (x : ℝ) : 0 ≤ smoothBump x := by
  unfold smoothBump
  linarith [monotone_smoothRamp (by linarith : x ≤ x + 1)]

lemma smoothBump_le_one (x : ℝ) : smoothBump x ≤ 1 := by
  unfold smoothBump
  linarith [smoothRamp_le_one (x + 1), smoothRamp_nonneg x]

lemma smoothBump_eq_zero_of_le {x : ℝ} (hx : x ≤ -1) : smoothBump x = 0 := by
  unfold smoothBump
  rw [smoothRamp_eq_zero_of_le (by linarith), smoothRamp_eq_zero_of_le (by linarith), sub_self]

lemma smoothBump_eq_zero_of_ge {x : ℝ} (hx : 1 ≤ x) : smoothBump x = 0 := by
  unfold smoothBump
  rw [smoothRamp_eq_one_of_le (by linarith), smoothRamp_eq_one_of_le hx, sub_self]

@[fun_prop]
lemma contDiff_smoothBump : ContDiff ℝ 4 smoothBump :=
  (contDiff_smoothRamp.comp (contDiff_id.add contDiff_const)).sub contDiff_smoothRamp

lemma abs_iteratedDeriv_smoothBump_le (j : ℕ) (hj : j ≤ 4) (x : ℝ) :
    |iteratedDeriv j smoothBump x| ≤ 30240 := by
  have h1 : ContDiff ℝ 4 (fun t : ℝ ↦ smoothRamp (t + 1)) :=
    contDiff_smoothRamp.comp (contDiff_id.add contDiff_const)
  have hsub :
      iteratedDeriv j smoothBump x =
        iteratedDeriv j (fun t : ℝ ↦ smoothRamp (t + 1)) x - iteratedDeriv j smoothRamp x := by
    unfold smoothBump
    have hj' : (j : WithTop ℕ∞) ≤ (4 : ℕ) := by exact_mod_cast hj
    exact iteratedDeriv_sub (h1.contDiffAt.of_le hj') (contDiff_smoothRamp.contDiffAt.of_le hj')
  have hshift : iteratedDeriv j (fun t : ℝ ↦ smoothRamp (t + 1)) x =
      iteratedDeriv j smoothRamp (x + 1) := by
    simpa using congr_fun (iteratedDeriv_comp_add_const j smoothRamp 1) x
  rw [hsub, hshift]
  have b1 := abs_iteratedDeriv_smoothRamp_le j hj (x + 1)
  have b2 := abs_iteratedDeriv_smoothRamp_le j hj x
  calc |iteratedDeriv j smoothRamp (x + 1) - iteratedDeriv j smoothRamp x|
      ≤ |iteratedDeriv j smoothRamp (x + 1)| + |iteratedDeriv j smoothRamp x| := abs_sub _ _
    _ ≤ 15120 + 15120 := add_le_add b1 b2
    _ = 30240 := by norm_num

/-- Telescoping integer partition of unity for `smoothBump`. -/
theorem sum_smoothBump_Icc (A B : ℤ) (hAB : A ≤ B) (x : ℝ) (hxA : (A : ℝ) ≤ x) (hxB : x ≤ (B : ℝ)) :
    ∑ a ∈ Finset.Icc A B, smoothBump (x - a) = 1 := by
  set n : ℕ := (B - A).toNat
  have hBn : (A : ℝ) + (n : ℝ) = (B : ℝ) := by
    have : A + (n : ℤ) = B := by omega
    exact_mod_cast this
  have hbij :
      ∑ a ∈ Finset.Icc A B, smoothBump (x - a) =
        ∑ k ∈ Finset.range (n + 1),
          (smoothRamp (x - A - k + 1) - smoothRamp (x - A - k)) := by
    refine Finset.sum_nbij' (fun a : ℤ ↦ (a - A).toNat) (fun k : ℕ ↦ A + k)
      (fun a ha ↦ ?_) (fun k hk ↦ ?_) (fun a ha ↦ ?_) (fun k hk ↦ ?_) (fun a ha ↦ ?_)
    · simp only [Finset.mem_Icc] at ha
      simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_Icc] at ha; omega
    · simp only [Finset.mem_range] at hk; omega
    · simp only [Finset.mem_Icc] at ha
      have hcast : ((a - A).toNat : ℝ) = (a : ℝ) - (A : ℝ) := by
        have : ((a - A).toNat : ℤ) = a - A := by omega
        exact_mod_cast this
      unfold smoothBump
      rw [hcast]
      ring_nf
  rw [hbij]
  have htele :
      ∑ k ∈ Finset.range (n + 1),
        (smoothRamp (x - A - k + 1) - smoothRamp (x - A - k)) =
      smoothRamp (x - A + 1) - smoothRamp (x - A - n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [htele]
  rw [smoothRamp_eq_one_of_le (by linarith), smoothRamp_eq_zero_of_le (by linarith)]
  ring

/-- Explicit $C^4$ dyadic shell supported in `[1/2, 2]`. -/
def dyadicShell (u : ℝ) : ℝ :=
  smoothRamp (2 * u - 1) - smoothRamp (u - 1)

lemma dyadicShell_nonneg (u : ℝ) : 0 ≤ dyadicShell u := by
  unfold dyadicShell
  by_cases hu : 0 ≤ u
  · linarith [monotone_smoothRamp (by linarith : u - 1 ≤ 2 * u - 1)]
  · rw [smoothRamp_eq_zero_of_le (by linarith), smoothRamp_eq_zero_of_le (by linarith), sub_self]

lemma dyadicShell_le_one (u : ℝ) : dyadicShell u ≤ 1 := by
  unfold dyadicShell
  linarith [smoothRamp_le_one (2 * u - 1), smoothRamp_nonneg (u - 1)]

lemma dyadicShell_eq_zero_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : dyadicShell u = 0 := by
  unfold dyadicShell
  rw [smoothRamp_eq_zero_of_le (by linarith), smoothRamp_eq_zero_of_le (by linarith), sub_self]

lemma dyadicShell_eq_zero_of_two_le {u : ℝ} (hu : 2 ≤ u) : dyadicShell u = 0 := by
  unfold dyadicShell
  rw [smoothRamp_eq_one_of_le (by linarith), smoothRamp_eq_one_of_le (by linarith), sub_self]

lemma contDiff_dyadicShell : ContDiff ℝ 4 dyadicShell :=
  (contDiff_smoothRamp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (contDiff_smoothRamp.comp (contDiff_id.sub contDiff_const))

lemma abs_iteratedDeriv_dyadicShell_le (j : ℕ) (hj : j ≤ 4) (u : ℝ) :
    |iteratedDeriv j dyadicShell u| ≤ 257040 := by
  have h1 : ContDiff ℝ 4 (fun t : ℝ ↦ smoothRamp (2 * t - 1)) :=
    contDiff_smoothRamp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ 4 (fun t : ℝ ↦ smoothRamp (t - 1)) :=
    contDiff_smoothRamp.comp (contDiff_id.sub contDiff_const)
  have hsub :
      iteratedDeriv j dyadicShell u =
        iteratedDeriv j (fun t : ℝ ↦ smoothRamp (2 * t - 1)) u -
          iteratedDeriv j (fun t : ℝ ↦ smoothRamp (t - 1)) u := by
    unfold dyadicShell
    have hj' : (j : WithTop ℕ∞) ≤ (4 : ℕ) := by exact_mod_cast hj
    exact iteratedDeriv_sub (h1.contDiffAt.of_le hj') (h2.contDiffAt.of_le hj')
  have hs1 :
      iteratedDeriv j (fun t : ℝ ↦ smoothRamp (2 * t - 1)) u =
        (2 : ℝ) ^ j * iteratedDeriv j smoothRamp (2 * u - 1) := by
    have hg : ContDiff ℝ j (fun z : ℝ ↦ smoothRamp (z + (-1 : ℝ))) :=
      (contDiff_smoothRamp.of_le (by exact_mod_cast hj)).comp (contDiff_id.add contDiff_const)
    have hcomp :
        (fun t : ℝ ↦ smoothRamp (2 * t - 1)) =
          fun t : ℝ ↦ (fun z : ℝ ↦ smoothRamp (z + (-1 : ℝ))) (2 * t) := by
      ext t; dsimp; ring
    rw [hcomp, iteratedDeriv_comp_const_mul hg 2]
    dsimp only
    rw [congr_fun (iteratedDeriv_comp_add_const j smoothRamp (-1)) (2 * u)]
    ring_nf
  have hs2 :
      iteratedDeriv j (fun t : ℝ ↦ smoothRamp (t - 1)) u =
        iteratedDeriv j smoothRamp (u - 1) := by
    have hcomp : (fun t : ℝ ↦ smoothRamp (t - 1)) = fun t : ℝ ↦ smoothRamp (t + (-1 : ℝ)) := by
      ext t; ring
    rw [hcomp, congr_fun (iteratedDeriv_comp_add_const j smoothRamp (-1)) u]
    ring_nf
  rw [hsub, hs1, hs2]
  have b1 := abs_iteratedDeriv_smoothRamp_le j hj (2 * u - 1)
  have b2 := abs_iteratedDeriv_smoothRamp_le j hj (u - 1)
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 4 := by
    gcongr; norm_num
  calc |(2 : ℝ) ^ j * iteratedDeriv j smoothRamp (2 * u - 1) -
          iteratedDeriv j smoothRamp (u - 1)|
      ≤ |(2 : ℝ) ^ j * iteratedDeriv j smoothRamp (2 * u - 1)| +
          |iteratedDeriv j smoothRamp (u - 1)| := abs_sub _ _
    _ = (2 : ℝ) ^ j * |iteratedDeriv j smoothRamp (2 * u - 1)| +
          |iteratedDeriv j smoothRamp (u - 1)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 : ℝ) ^ 4 * 15120 + 15120 := by gcongr
    _ = 257040 := by norm_num

/-- Telescoping dyadic partition identity for `dyadicShell`. -/
theorem sum_dyadicShell_range (J : ℕ) (u : ℝ) (hu : 1 ≤ u) :
    ∑ j ∈ Finset.range (J + 1), dyadicShell (u / (2 : ℝ) ^ j) =
      1 - smoothRamp (u / (2 : ℝ) ^ J - 1) := by
  induction J with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, div_one, dyadicShell]
    rw [smoothRamp_eq_one_of_le (by linarith : 1 ≤ 2 * u - 1)]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dyadicShell
    have hmul : 2 * (u / (2 : ℝ) ^ (k + 1)) = u / (2 : ℝ) ^ k := by
      rw [pow_succ]
      ring
    rw [hmul]
    ring

lemma sum_dyadicShell_range_eq_one (J : ℕ) (u : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ (2 : ℝ) ^ J) :
    ∑ j ∈ Finset.range (J + 1), dyadicShell (u / (2 : ℝ) ^ j) = 1 := by
  rw [sum_dyadicShell_range J u hu1]
  have hle : u / (2 : ℝ) ^ J - 1 ≤ 0 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
    rw [sub_nonpos, div_le_one hpos]
    exact hu2
  rw [smoothRamp_eq_zero_of_le hle, sub_zero]

/-! ### Section 2: 1D 3-fold non-stationary-phase integration by parts -/

/-- Auxiliary single-step oscillatory integration by parts on `[a, b]` with vanishing endpoints. -/
private lemma intervalIntegral_exp_ibp_step {a b : ℝ} (hab : a ≤ b)
    {u u' φ φ' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hφ'ne : ∀ x ∈ Icc a b, φ' x ≠ 0)
    (hu'c : ContinuousOn u' (Icc a b))
    (hφ'd : ∀ x ∈ Icc a b, DifferentiableAt ℝ φ' x)
    (hφ''c : ContinuousOn (deriv φ') (Icc a b))
    (hua : u a = 0) (hub : u b = 0) :
    ∫ x in a..b, (u x : ℂ) * cexp (2 * π * I * (φ x : ℂ)) =
      (I / (2 * π : ℂ)) *
        ∫ x in a..b,
          (((u' x * φ' x - u x * deriv φ' x) / (φ' x) ^ 2 : ℝ) : ℂ) *
            cexp (2 * π * I * (φ x : ℂ)) := by
  set c : ℂ := 2 * π * I
  have hc_ne : c ≠ 0 := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [c, hpi, Complex.I_ne_zero]
  set f : ℝ → ℂ := fun x ↦ (u x : ℂ) / (c * (φ' x : ℂ))
  set g : ℝ → ℂ := fun x ↦ cexp (c * (φ x : ℂ))
  set f' : ℝ → ℂ := fun x ↦
    (((u' x * φ' x - u x * deriv φ' x) / (φ' x) ^ 2 : ℝ) : ℂ) / c
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hφ'c : ContinuousOn φ' (Icc a b) := fun x hx ↦ (hφ'd x hx).continuousAt.continuousWithinAt
  have huc : ContinuousOn u (Icc a b) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc a b) := fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  have hf_deriv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := fun x hx ↦ by
    rw [huIcc] at hx
    have hφ'x : φ' x ≠ 0 := hφ'ne x hx
    have hq : HasDerivAt (fun t ↦ u t / φ' t)
        ((u' x * φ' x - u x * deriv φ' x) / (φ' x) ^ 2) x :=
      (hu x hx).div (hφ'd x hx).hasDerivAt hφ'x
    have hqc : HasDerivAt (fun t : ℝ ↦ ((u t / φ' t : ℝ) : ℂ))
        (((u' x * φ' x - u x * deriv φ' x) / (φ' x) ^ 2 : ℝ) : ℂ) x :=
      hq.ofReal_comp
    have hdiv : HasDerivAt (fun t : ℝ ↦ ((u t / φ' t : ℝ) : ℂ) / c) (f' x) x :=
      hqc.div_const c
    refine hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [f, Complex.ofReal_div]
    ring
  have hg_deriv : ∀ x ∈ uIcc a b,
      HasDerivAt g ((c * (φ' x : ℂ)) * g x) x := fun x hx ↦ by
    rw [huIcc] at hx
    have h1 : HasDerivAt (fun t : ℝ ↦ (φ t : ℂ)) (φ' x : ℂ) x := (hφ x hx).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ ↦ c * (φ t : ℂ)) (c * (φ' x : ℂ)) x := h1.const_mul c
    simpa [g, mul_comm] using h2.cexp
  have hf'_int : IntervalIntegrable f' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    have hnum : ContinuousOn (fun x ↦ u' x * φ' x - u x * deriv φ' x) (Icc a b) :=
      (hu'c.mul hφ'c).sub (huc.mul hφ''c)
    have hden : ContinuousOn (fun x ↦ (φ' x) ^ 2) (Icc a b) := hφ'c.pow 2
    have hdiv : ContinuousOn (fun x ↦ (u' x * φ' x - u x * deriv φ' x) / (φ' x) ^ 2) (Icc a b) :=
      hnum.div hden fun x hx ↦ pow_ne_zero 2 (hφ'ne x hx)
    exact (Complex.continuous_ofReal.comp_continuousOn hdiv).div_const c
  have hg'_int : IntervalIntegrable (fun x ↦ (c * (φ' x : ℂ)) * g x) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    have h1 : ContinuousOn (fun x : ℝ ↦ c * (φ' x : ℂ)) (Icc a b) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ'c)
    have h2 : ContinuousOn g (Icc a b) :=
      Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφc))
    exact h1.mul h2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_deriv hg_deriv hf'_int hg'_int
  have hlhs :
      ∫ x in a..b, f x * ((c * (φ' x : ℂ)) * g x) =
        ∫ x in a..b, (u x : ℂ) * g x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc] at hx
    have hne : c * (φ' x : ℂ) ≠ 0 :=
      mul_ne_zero hc_ne (Complex.ofReal_ne_zero.mpr (hφ'ne x hx))
    simp only [f]
    rw [← mul_assoc, div_mul_cancel₀ _ hne]
  have hfa : f a = 0 := by simp [f, hua]
  have hfb : f b = 0 := by simp [f, hub]
  rw [hlhs, hfa, hfb, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  rw [hibp]
  have hfactor :
      -(∫ x in a..b, f' x * g x) =
        (-(1 / c)) *
          ∫ x in a..b,
            (((u' x * φ' x - u x * deriv φ' x) / (φ' x) ^ 2 : ℝ) : ℂ) * g x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [f']
    ring
  rw [hfactor]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [c]
  rw [show -(1 / (2 * (π : ℂ) * I)) = (-1 : ℂ) / (2 * (π : ℂ) * I) by ring,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
      (mul_ne_zero (by norm_num) hpi)]
  calc (-1 : ℂ) * (2 * (π : ℂ)) = 2 * (π : ℂ) * (-1) := by ring
    _ = 2 * (π : ℂ) * Complex.I ^ 2 := by rw [Complex.I_sq]
    _ = Complex.I * (2 * (π : ℂ) * Complex.I) := by ring

/-- Pointwise algebraic bound on the 3-fold IBP integrand. -/
private lemma nonstationary_u3_pointwise_bound {B r Λ D w0 w1 w2 w3 p1 p2 p3 p4 : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r) (hΛ : 0 < Λ) (hD : 0 ≤ D)
    (hw0 : |w0| ≤ B) (hw1 : |w1| ≤ B / r) (hw2 : |w2| ≤ B / r ^ 2) (hw3 : |w3| ≤ B / r ^ 3)
    (hp1 : Λ ≤ |p1|) (hp2 : |p2| ≤ D * Λ / r) (hp3 : |p3| ≤ D * Λ / r ^ 2)
    (hp4 : |p4| ≤ D * Λ / r ^ 3) :
    |(w3 * p1 ^ 3 - 6 * w2 * p1 ^ 2 * p2 + 15 * w1 * p1 * p2 ^ 2 - 4 * w1 * p1 ^ 2 * p3 -
      w0 * p1 ^ 2 * p4 + 10 * w0 * p1 * p2 * p3 - 15 * w0 * p2 ^ 3) / p1 ^ 6| ≤
      (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) * (B / (r * Λ) ^ 3) := by
  have hp1_pos : 0 < |p1| := lt_of_lt_of_le hΛ hp1
  have hne : p1 ≠ 0 := abs_pos.mp hp1_pos
  have hr2 : |p2| / |p1| ≤ D / r := by
    rw [div_le_iff₀ hp1_pos]
    calc |p2| ≤ D * Λ / r := hp2
      _ = (D / r) * Λ := by ring
      _ ≤ (D / r) * |p1| := by gcongr
  have hr3 : |p3| / |p1| ≤ D / r ^ 2 := by
    rw [div_le_iff₀ hp1_pos]
    calc |p3| ≤ D * Λ / r ^ 2 := hp3
      _ = (D / r ^ 2) * Λ := by ring
      _ ≤ (D / r ^ 2) * |p1| := by gcongr
  have hr4 : |p4| / |p1| ≤ D / r ^ 3 := by
    rw [div_le_iff₀ hp1_pos]
    calc |p4| ≤ D * Λ / r ^ 3 := hp4
      _ = (D / r ^ 3) * Λ := by ring
      _ ≤ (D / r ^ 3) * |p1| := by gcongr
  have hexp :
      (w3 * p1 ^ 3 - 6 * w2 * p1 ^ 2 * p2 + 15 * w1 * p1 * p2 ^ 2 - 4 * w1 * p1 ^ 2 * p3 -
        w0 * p1 ^ 2 * p4 + 10 * w0 * p1 * p2 * p3 - 15 * w0 * p2 ^ 3) / p1 ^ 6 =
        w3 / p1 ^ 3 - 6 * (w2 / p1 ^ 3) * (p2 / p1) + 15 * (w1 / p1 ^ 3) * (p2 / p1) ^ 2 -
          4 * (w1 / p1 ^ 3) * (p3 / p1) - (w0 / p1 ^ 3) * (p4 / p1) +
          10 * (w0 / p1 ^ 3) * (p2 / p1) * (p3 / p1) - 15 * (w0 / p1 ^ 3) * (p2 / p1) ^ 3 := by
    field_simp [hne]
  have hinv3 : (|p1| ^ 3)⁻¹ ≤ (Λ ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hΛ 3) (pow_le_pow_left₀ hΛ.le hp1 3)
  have ht1 : |w3 / p1 ^ 3| ≤ B / (r * Λ) ^ 3 := by
    rw [abs_div, abs_pow, div_eq_mul_inv]
    calc |w3| * (|p1| ^ 3)⁻¹ ≤ (B / r ^ 3) * (Λ ^ 3)⁻¹ := by gcongr
      _ = B / (r * Λ) ^ 3 := by ring
  have ht2 : |6 * (w2 / p1 ^ 3) * (p2 / p1)| ≤ 6 * D * (B / (r * Λ) ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_div, abs_pow, abs_div,
      div_eq_mul_inv |w2|]
    calc 6 * (|w2| * (|p1| ^ 3)⁻¹) * (|p2| / |p1|) ≤ 6 * ((B / r ^ 2) * (Λ ^ 3)⁻¹) * (D / r) := by
          gcongr
      _ = 6 * D * (B / (r * Λ) ^ 3) := by ring
  have ht3 : |15 * (w1 / p1 ^ 3) * (p2 / p1) ^ 2| ≤ 15 * D ^ 2 * (B / (r * Λ) ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_div, abs_pow, abs_pow,
      abs_div, div_eq_mul_inv |w1|]
    calc 15 * (|w1| * (|p1| ^ 3)⁻¹) * (|p2| / |p1|) ^ 2
        ≤ 15 * ((B / r) * (Λ ^ 3)⁻¹) * (D / r) ^ 2 := by gcongr
      _ = 15 * D ^ 2 * (B / (r * Λ) ^ 3) := by ring
  have ht4 : |4 * (w1 / p1 ^ 3) * (p3 / p1)| ≤ 4 * D * (B / (r * Λ) ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_div, abs_pow, abs_div,
      div_eq_mul_inv |w1|]
    calc 4 * (|w1| * (|p1| ^ 3)⁻¹) * (|p3| / |p1|)
        ≤ 4 * ((B / r) * (Λ ^ 3)⁻¹) * (D / r ^ 2) := by gcongr
      _ = 4 * D * (B / (r * Λ) ^ 3) := by ring
  have ht5 : |(w0 / p1 ^ 3) * (p4 / p1)| ≤ D * (B / (r * Λ) ^ 3) := by
    rw [abs_mul, abs_div, abs_pow, abs_div, div_eq_mul_inv |w0|]
    calc (|w0| * (|p1| ^ 3)⁻¹) * (|p4| / |p1|) ≤ (B * (Λ ^ 3)⁻¹) * (D / r ^ 3) := by gcongr
      _ = D * (B / (r * Λ) ^ 3) := by ring
  have ht6 : |10 * (w0 / p1 ^ 3) * (p2 / p1) * (p3 / p1)| ≤ 10 * D ^ 2 * (B / (r * Λ) ^ 3) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_div, abs_pow,
      abs_div, abs_div, div_eq_mul_inv |w0|]
    calc 10 * (|w0| * (|p1| ^ 3)⁻¹) * (|p2| / |p1|) * (|p3| / |p1|)
        ≤ 10 * (B * (Λ ^ 3)⁻¹) * (D / r) * (D / r ^ 2) := by gcongr
      _ = 10 * D ^ 2 * (B / (r * Λ) ^ 3) := by ring
  have ht7 : |15 * (w0 / p1 ^ 3) * (p2 / p1) ^ 3| ≤ 15 * D ^ 3 * (B / (r * Λ) ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_div, abs_pow, abs_pow,
      abs_div, div_eq_mul_inv |w0|]
    calc 15 * (|w0| * (|p1| ^ 3)⁻¹) * (|p2| / |p1|) ^ 3
        ≤ 15 * (B * (Λ ^ 3)⁻¹) * (D / r) ^ 3 := by gcongr
      _ = 15 * D ^ 3 * (B / (r * Λ) ^ 3) := by ring
  rw [hexp]
  have htri : ∀ x1 x2 x3 x4 x5 x6 x7 : ℝ,
      |x1 - x2 + x3 - x4 - x5 + x6 - x7| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by
    intro x1 x2 x3 x4 x5 x6 x7
    have := abs_sub (x1 - x2 + x3 - x4 - x5 + x6) x7
    have := abs_add_le (x1 - x2 + x3 - x4 - x5) x6
    have := abs_sub (x1 - x2 + x3 - x4) x5
    have := abs_sub (x1 - x2 + x3) x4
    have := abs_add_le (x1 - x2) x3
    have := abs_sub x1 x2
    linarith
  have hsum := htri (w3 / p1 ^ 3) (6 * (w2 / p1 ^ 3) * (p2 / p1))
    (15 * (w1 / p1 ^ 3) * (p2 / p1) ^ 2) (4 * (w1 / p1 ^ 3) * (p3 / p1))
    ((w0 / p1 ^ 3) * (p4 / p1)) (10 * (w0 / p1 ^ 3) * (p2 / p1) * (p3 / p1))
    (15 * (w0 / p1 ^ 3) * (p2 / p1) ^ 3)
  have hD2_nn : 0 ≤ D ^ 2 * (B / (r * Λ) ^ 3) := by positivity
  have hD3_nn : 0 ≤ D ^ 3 * (B / (r * Λ) ^ 3) := by positivity
  have hcomb :
      B / (r * Λ) ^ 3 + 6 * D * (B / (r * Λ) ^ 3) + 15 * D ^ 2 * (B / (r * Λ) ^ 3) +
          4 * D * (B / (r * Λ) ^ 3) + D * (B / (r * Λ) ^ 3) +
          10 * D ^ 2 * (B / (r * Λ) ^ 3) + 15 * D ^ 3 * (B / (r * Λ) ^ 3) ≤
        (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) * (B / (r * Λ) ^ 3) := by
    have hD1 : 11 * D * (B / (r * Λ) ^ 3) ≤ 20 * D * (B / (r * Λ) ^ 3) := by gcongr; norm_num
    linarith
  linarith

private lemma contDiffAt_deriv {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right le_rfl
  have happ : ContDiffAt ℝ n (fun y ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ f y)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffAt x hfd
  simpa only [ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] using happ

/-- **1D 3-fold non-stationary-phase integration by parts**: if `w` is $C^3$ on `[a, b]` with
`w = w' = w'' = 0` at `a` and `b` and `|w^{(j)}| ≤ B / r^j` (`0 ≤ j ≤ 3`), and `φ` is $C^4$ at
every point of `[a, b]` with `|φ'| ≥ Λ > 0` and `|φ^{(j)}| ≤ D * Λ / r^{j-1}` (`j = 2, 3, 4`),
then `‖∫ x in a..b, w(x) e(φ(x))‖ ≤
  (1 + 20 * D + 60 * D^2 + 30 * D^3) * B * (b - a) / ((2π)^3 * (r * Λ)^3)`. -/
theorem norm_intervalIntegral_exp_le_of_nonstationary {a b B r Λ D : ℝ}
    (hab : a ≤ b) (hB : 0 ≤ B) (hr : 0 < r) (hΛ : 0 < Λ) (hD : 0 ≤ D)
    {w φ : ℝ → ℝ}
    (hw : ContDiff ℝ 3 w) (hφ : ∀ x ∈ Icc a b, ContDiffAt ℝ 4 φ x)
    (hwa0 : w a = 0) (hwb0 : w b = 0)
    (hwa1 : deriv w a = 0) (hwb1 : deriv w b = 0)
    (hwa2 : iteratedDeriv 2 w a = 0) (hwb2 : iteratedDeriv 2 w b = 0)
    (hw_bd : ∀ j ≤ 3, ∀ x ∈ Icc a b, |iteratedDeriv j w x| ≤ B / r ^ j)
    (hφ1 : ∀ x ∈ Icc a b, Λ ≤ |deriv φ x|)
    (hφ_bd : ∀ j, 2 ≤ j → j ≤ 4 → ∀ x ∈ Icc a b,
      |iteratedDeriv j φ x| ≤ D * Λ / r ^ (j - 1)) :
    ‖∫ x in a..b, (w x : ℂ) * cexp (2 * π * I * (φ x : ℂ))‖ ≤
      (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) / (2 * π) ^ 3 * (B * (b - a) / (r * Λ) ^ 3) := by
  let w1 : ℝ → ℝ := deriv w
  let w2 : ℝ → ℝ := deriv w1
  let w3 : ℝ → ℝ := deriv w2
  let p1 : ℝ → ℝ := deriv φ
  let p2 : ℝ → ℝ := deriv p1
  let p3 : ℝ → ℝ := deriv p2
  let p4 : ℝ → ℝ := deriv p3
  have hw1_cd : ContDiff ℝ 2 w1 := ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hw).2.2
  have hw2_cd : ContDiff ℝ 1 w2 := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hw1_cd).2.2
  have hp1_cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 3 p1 x := fun x hx ↦
    contDiffAt_deriv (n := 3) (hφ x hx)
  have hp2_cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 p2 x := fun x hx ↦
    contDiffAt_deriv (n := 2) (hp1_cd x hx)
  have hp3_cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 p3 x := fun x hx ↦
    contDiffAt_deriv (n := 1) (hp2_cd x hx)
  have hp4_cd : ∀ x ∈ Icc a b, ContDiffAt ℝ 0 p4 x := fun x hx ↦
    contDiffAt_deriv (n := 0) (hp3_cd x hx)
  have hw_d : ∀ x, HasDerivAt w (w1 x) x := fun x ↦ (hw.differentiable (by norm_num) x).hasDerivAt
  have hw1_d : ∀ x, HasDerivAt w1 (w2 x) x :=
    fun x ↦ (hw1_cd.differentiable (by norm_num) x).hasDerivAt
  have hw2_d : ∀ x, HasDerivAt w2 (w3 x) x :=
    fun x ↦ (hw2_cd.differentiable (by norm_num) x).hasDerivAt
  have hφ_d : ∀ x ∈ Icc a b, HasDerivAt φ (p1 x) x := fun x hx ↦
    ((hφ x hx).differentiableAt (by norm_num)).hasDerivAt
  have hp1_d : ∀ x ∈ Icc a b, HasDerivAt p1 (p2 x) x := fun x hx ↦
    ((hp1_cd x hx).differentiableAt (by norm_num)).hasDerivAt
  have hp2_d : ∀ x ∈ Icc a b, HasDerivAt p2 (p3 x) x := fun x hx ↦
    ((hp2_cd x hx).differentiableAt (by norm_num)).hasDerivAt
  have hp3_d : ∀ x ∈ Icc a b, HasDerivAt p3 (p4 x) x := fun x hx ↦
    ((hp3_cd x hx).differentiableAt (by norm_num)).hasDerivAt
  have hp1_ne : ∀ x ∈ Icc a b, p1 x ≠ 0 := fun x hx h0 ↦ by
    have := hφ1 x hx
    change Λ ≤ |p1 x| at this
    rw [h0, abs_zero] at this
    linarith
  let u₁ : ℝ → ℝ := fun x ↦ (w1 x * p1 x - w x * p2 x) / (p1 x) ^ 2
  let u₁' : ℝ → ℝ := fun x ↦
    ((w2 x * p1 x - w x * p3 x) * p1 x - 2 * (w1 x * p1 x - w x * p2 x) * p2 x) / (p1 x) ^ 3
  have hu₁_d : ∀ x ∈ Icc a b, HasDerivAt u₁ (u₁' x) x := fun x hx ↦ by
    have hne : p1 x ≠ 0 := hp1_ne x hx
    have hnum : HasDerivAt (fun t ↦ w1 t * p1 t - w t * p2 t) (w2 x * p1 x - w x * p3 x) x := by
      have h1 := ((hw1_d x).mul (hp1_d x hx)).sub ((hw_d x).mul (hp2_d x hx))
      convert h1 using 1; ring
    have hden : HasDerivAt (fun t ↦ (p1 t) ^ 2) (2 * p1 x * p2 x) x := by
      convert (hp1_d x hx).pow 2 using 1; ring
    have hq := hnum.div hden (pow_ne_zero 2 hne)
    convert hq using 1
    simp only [u₁']; field_simp [hne]
  let u₂ : ℝ → ℝ := fun x ↦ (u₁' x * p1 x - u₁ x * p2 x) / (p1 x) ^ 2
  let N₂ : ℝ → ℝ := fun x ↦
    w2 x * (p1 x) ^ 2 - 3 * w1 x * p1 x * p2 x - w x * p1 x * p3 x + 3 * w x * (p2 x) ^ 2
  let N₂' : ℝ → ℝ := fun x ↦
    w3 x * (p1 x) ^ 2 - w2 x * p1 x * p2 x - 4 * w1 x * p1 x * p3 x - w x * p1 x * p4 x +
      5 * w x * p2 x * p3 x
  have hu₂_eq : ∀ x ∈ Icc a b, u₂ x = N₂ x / (p1 x) ^ 4 := fun x hx ↦ by
    have hne : p1 x ≠ 0 := hp1_ne x hx
    simp only [u₂, u₁', u₁, N₂]; field_simp [hne]; ring
  let u₂' : ℝ → ℝ := fun x ↦ (N₂' x * p1 x - 4 * N₂ x * p2 x) / (p1 x) ^ 5
  have hN₂_d : ∀ x ∈ Icc a b, HasDerivAt N₂ (N₂' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun t ↦ w2 t * (p1 t) ^ 2)
        (w3 x * (p1 x) ^ 2 + w2 x * (2 * p1 x * p2 x)) x := by
      have hp1sq : HasDerivAt (fun t ↦ (p1 t) ^ 2) (2 * p1 x * p2 x) x := by
        convert (hp1_d x hx).pow 2 using 1; ring
      exact (hw2_d x).mul hp1sq
    have h2 : HasDerivAt (fun t ↦ 3 * w1 t * p1 t * p2 t)
        (((3 * w2 x * p1 x + 3 * w1 x * p2 x) * p2 x) + (3 * w1 x * p1 x) * p3 x) x :=
      ((((hw1_d x).const_mul 3).mul (hp1_d x hx)).mul (hp2_d x hx))
    have h3 : HasDerivAt (fun t ↦ w t * p1 t * p3 t)
        (((w1 x * p1 x + w x * p2 x) * p3 x) + (w x * p1 x) * p4 x) x :=
      (((hw_d x).mul (hp1_d x hx)).mul (hp3_d x hx))
    have h4 : HasDerivAt (fun t ↦ 3 * w t * (p2 t) ^ 2)
        ((3 * w1 x) * (p2 x) ^ 2 + (3 * w x) * (2 * p2 x * p3 x)) x := by
      have hp2sq : HasDerivAt (fun t ↦ (p2 t) ^ 2) (2 * p2 x * p3 x) x := by
        convert (hp2_d x hx).pow 2 using 1; ring
      exact ((hw_d x).const_mul 3).mul hp2sq
    convert ((h1.sub h2).sub h3).add h4 using 1
    simp only [N₂']; ring
  have hN₂_div_d : ∀ x ∈ Icc a b, HasDerivAt (fun t ↦ N₂ t / (p1 t) ^ 4) (u₂' x) x := fun x hx ↦ by
    have hne : p1 x ≠ 0 := hp1_ne x hx
    have hden : HasDerivAt (fun t ↦ (p1 t) ^ 4) (4 * (p1 x) ^ 3 * p2 x) x := by
      convert (hp1_d x hx).pow 4 using 1
    convert (hN₂_d x hx).div hden (pow_ne_zero 4 hne) using 1
    simp only [u₂']; field_simp [hne]
  have hwc : ContinuousOn w (Icc a b) := hw.continuous.continuousOn
  have hw1c : ContinuousOn w1 (Icc a b) := hw1_cd.continuous.continuousOn
  have hw2c : ContinuousOn w2 (Icc a b) := hw2_cd.continuous.continuousOn
  have hw3c : ContinuousOn w3 (Icc a b) := (contDiff_one_iff_deriv.mp hw2_cd).2.continuousOn
  have hp1c : ContinuousOn p1 (Icc a b) := fun x hx ↦
    (hp1_cd x hx).continuousAt.continuousWithinAt
  have hp2c : ContinuousOn p2 (Icc a b) := fun x hx ↦
    (hp2_cd x hx).continuousAt.continuousWithinAt
  have hp3c : ContinuousOn p3 (Icc a b) := fun x hx ↦
    (hp3_cd x hx).continuousAt.continuousWithinAt
  have hp4c : ContinuousOn p4 (Icc a b) := fun x hx ↦
    (hp4_cd x hx).continuousAt.continuousWithinAt
  have hu₁'c : ContinuousOn u₁' (Icc a b) := by
    refine ContinuousOn.div ?_ (hp1c.pow 3) (fun x hx ↦ pow_ne_zero 3 (hp1_ne x hx))
    exact ((((hw2c.mul hp1c).sub (hwc.mul hp3c)).mul hp1c).sub
      (((continuousOn_const.mul ((hw1c.mul hp1c).sub (hwc.mul hp2c)))).mul hp2c))
  have hN₂c : ContinuousOn N₂ (Icc a b) := by
    refine (((hw2c.mul (hp1c.pow 2)).sub (((continuousOn_const.mul hw1c).mul hp1c).mul hp2c)).sub
      ((hwc.mul hp1c).mul hp3c)).add ((continuousOn_const.mul hwc).mul (hp2c.pow 2))
  have hN₂'c : ContinuousOn N₂' (Icc a b) := by
    refine ((((hw3c.mul (hp1c.pow 2)).sub ((hw2c.mul hp1c).mul hp2c)).sub
      (((continuousOn_const.mul hw1c).mul hp1c).mul hp3c)).sub ((hwc.mul hp1c).mul hp4c)).add
      (((continuousOn_const.mul hwc).mul hp2c).mul hp3c)
  have hu₂'c : ContinuousOn u₂' (Icc a b) := by
    refine ContinuousOn.div ?_ (hp1c.pow 5) (fun x hx ↦ pow_ne_zero 5 (hp1_ne x hx))
    exact (hN₂'c.mul hp1c).sub ((continuousOn_const.mul hN₂c).mul hp2c)
  have hw2a : w2 a = 0 := by simpa [w2, w1, iteratedDeriv_succ, iteratedDeriv_one] using hwa2
  have hw2b : w2 b = 0 := by simpa [w2, w1, iteratedDeriv_succ, iteratedDeriv_one] using hwb2
  have hu₁a : u₁ a = 0 := by simp [u₁, hwa0, hwa1, w1]
  have hu₁b : u₁ b = 0 := by simp [u₁, hwb0, hwb1, w1]
  have hN₂a : N₂ a = 0 := by simp [N₂, hwa0, hwa1, hw2a, w1]
  have hN₂b : N₂ b = 0 := by simp [N₂, hwb0, hwb1, hw2b, w1]
  have hstep1 := intervalIntegral_exp_ibp_step hab
    (fun x _ ↦ hw_d x) hφ_d hp1_ne hw1c
    (fun x hx ↦ (hp1_d x hx).differentiableAt) hp2c hwa0 hwb0
  have hstep2 := intervalIntegral_exp_ibp_step hab
    hu₁_d hφ_d hp1_ne hu₁'c
    (fun x hx ↦ (hp1_d x hx).differentiableAt) hp2c hu₁a hu₁b
  have hstep2_eq :
      ∫ x in a..b, (u₂ x : ℂ) * cexp (2 * π * I * (φ x : ℂ)) =
        ∫ x in a..b, ((N₂ x / (p1 x) ^ 4 : ℝ) : ℂ) * cexp (2 * π * I * (φ x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    rw [hu₂_eq x hx]
  have hstep3 := intervalIntegral_exp_ibp_step hab
    hN₂_div_d hφ_d hp1_ne hu₂'c
    (fun x hx ↦ (hp1_d x hx).differentiableAt) hp2c
    (by simp [hN₂a]) (by simp [hN₂b])
  let u₃ : ℝ → ℝ := fun x ↦ (u₂' x * p1 x - (N₂ x / (p1 x) ^ 4) * p2 x) / (p1 x) ^ 2
  have hchain :
      ∫ x in a..b, (w x : ℂ) * cexp (2 * π * I * (φ x : ℂ)) =
        (I / (2 * π : ℂ)) ^ 3 *
          ∫ x in a..b, (u₃ x : ℂ) * cexp (2 * π * I * (φ x : ℂ)) := by
    rw [hstep1, hstep2, hstep2_eq, hstep3]
    ring
  rw [hchain, norm_mul, norm_pow, norm_div, Complex.norm_I, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    one_div, inv_pow]
  have hu₃_bd : ∀ x ∈ Icc a b,
      |u₃ x| ≤ (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) * (B / (r * Λ) ^ 3) := fun x hx ↦ by
    have hne : p1 x ≠ 0 := hp1_ne x hx
    have hu₃_eq :
        u₃ x = (w3 x * p1 x ^ 3 - 6 * w2 x * p1 x ^ 2 * p2 x + 15 * w1 x * p1 x * p2 x ^ 2 -
          4 * w1 x * p1 x ^ 2 * p3 x - w x * p1 x ^ 2 * p4 x + 10 * w x * p1 x * p2 x * p3 x -
          15 * w x * p2 x ^ 3) / p1 x ^ 6 := by
      simp only [u₃, u₂', N₂', N₂]; field_simp [hne]; ring
    rw [hu₃_eq]
    exact nonstationary_u3_pointwise_bound hB hr hΛ hD
      (by simpa [iteratedDeriv_zero] using hw_bd 0 (by omega) x hx)
      (by simpa [w1, iteratedDeriv_one] using hw_bd 1 (by omega) x hx)
      (by simpa [w2, w1, iteratedDeriv_succ, iteratedDeriv_one] using hw_bd 2 (by omega) x hx)
      (by simpa [w3, w2, w1, iteratedDeriv_succ, iteratedDeriv_one] using hw_bd 3 (by omega) x hx)
      (hφ1 x hx)
      (by simpa [p2, p1, iteratedDeriv_succ, iteratedDeriv_one] using
        hφ_bd 2 (by omega) (by omega) x hx)
      (by simpa [p3, p2, p1, iteratedDeriv_succ, iteratedDeriv_one] using
        hφ_bd 3 (by omega) (by omega) x hx)
      (by simpa [p4, p3, p2, p1, iteratedDeriv_succ, iteratedDeriv_one] using
        hφ_bd 4 (by omega) (by omega) x hx)
  have hint_bd :
      ‖∫ x in a..b, (u₃ x : ℂ) * cexp (2 * π * I * (φ x : ℂ))‖ ≤
        (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) * (B / (r * Λ) ^ 3) * (b - a) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) * (B / (r * Λ) ^ 3))
      (f := fun x ↦ (u₃ x : ℂ) * cexp (2 * π * I * (φ x : ℂ)))
      fun x hx ↦ by
        have hx' : x ∈ Icc a b := by rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp1 : ‖cexp (2 * π * I * (φ x : ℂ))‖ = 1 := by
          rw [show (2 : ℂ) * π * I * (φ x : ℂ) = ((2 * π * φ x : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp1, mul_one]
        exact hu₃_bd x hx'
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
  calc ((2 * π) ^ 3)⁻¹ * ‖∫ x in a..b, (u₃ x : ℂ) * cexp (2 * π * I * (φ x : ℂ))‖
      ≤ ((2 * π) ^ 3)⁻¹ *
          ((1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) * (B / (r * Λ) ^ 3) * (b - a)) := by gcongr
    _ = (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) / (2 * π) ^ 3 * (B * (b - a) / (r * Λ) ^ 3) := by
        ring

/-! ### Section 3: 2D Poisson summation for compactly supported $C^3(\mathbb{R}^2)$ functions -/

private lemma eq_zero_of_continuous_eq_zero_on_Iio {g : ℝ → ℂ} (hg : Continuous g) (a : ℝ)
    (h0 : ∀ x < a, g x = 0) : g a = 0 := by
  by_contra h
  rcases Metric.eventually_nhds_iff.mp
    (hg.continuousAt.eventually (Metric.ball_mem_nhds (g a) (norm_pos_iff.mpr h))) with ⟨δ, hδ, hb⟩
  have hdist : dist (a - δ / 2) a < δ := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have hball := hb hdist
  rw [h0 (a - δ / 2) (by linarith), dist_zero_left] at hball
  exact lt_irrefl _ hball

private lemma eq_zero_of_continuous_eq_zero_on_Ioi {g : ℝ → ℂ} (hg : Continuous g) (b : ℝ)
    (h0 : ∀ x > b, g x = 0) : g b = 0 := by
  by_contra h
  rcases Metric.eventually_nhds_iff.mp
    (hg.continuousAt.eventually (Metric.ball_mem_nhds (g b) (norm_pos_iff.mpr h))) with ⟨δ, hδ, hb⟩
  have hdist : dist (b + δ / 2) b < δ := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hball := hb hdist
  rw [h0 (b + δ / 2) (by linarith), dist_zero_left] at hball
  exact lt_irrefl _ hball

/-- Auxiliary 1D Fourier decay and summability for compactly supported $C^2(\mathbb{R}, \mathbb{C})$
functions supported in `[a, b]`. -/
private lemma summable_fourier_oneDim_of_contDiff_two {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : ∀ x, x ∉ Icc a b → f x = 0) :
    Summable fun u : ℤ ↦ ∫ x in a..b, f x * cexp (-2 * π * I * ((u : ℝ) * x : ℂ)) := by
  have hfc : Continuous f := hf.continuous
  have hf1_cd : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf).2.2
  have hf2_c : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp hf1_cd).2
  have hfa : f a = 0 := eq_zero_of_continuous_eq_zero_on_Iio hfc a
    fun x hx ↦ hsupp x fun hm ↦ by linarith [hm.1]
  have hfb : f b = 0 := eq_zero_of_continuous_eq_zero_on_Ioi hfc b
    fun x hx ↦ hsupp x fun hm ↦ by linarith [hm.2]
  have hdf_zero_left : ∀ x < a, deriv f x = 0 := fun x hx ↦ by
    have hev : f =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
        hsupp y fun hm ↦ by linarith [hm.1, show y < a from hy]
    exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev |>.deriv
  have hdf_zero_right : ∀ x > b, deriv f x = 0 := fun x hx ↦ by
    have hev : f =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
        hsupp y fun hm ↦ by linarith [hm.2, show b < y from hy]
    exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev |>.deriv
  have hdfa : deriv f a = 0 :=
    eq_zero_of_continuous_eq_zero_on_Iio hf1_cd.continuous a hdf_zero_left
  have hdf_b : deriv f b = 0 :=
    eq_zero_of_continuous_eq_zero_on_Ioi hf1_cd.continuous b hdf_zero_right
  obtain ⟨M2, hM2_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv (deriv f)) (s := Icc a b) hf2_c.continuousOn
  have hF_decay : ∀ u : ℤ, u ≠ 0 →
      ‖∫ x in a..b, f x * cexp (-2 * π * I * ((u : ℝ) * x : ℂ))‖ ≤
        M2 * (b - a) / ((2 * π) ^ 2 * (u : ℝ) ^ 2) := by
    intro u hu
    set c : ℂ := -2 * π * I * (u : ℂ)
    have hc_ne : c ≠ 0 := by
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hu' : (u : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hu
      simp [c, hpi, Complex.I_ne_zero, hu']
    have hf_d : ∀ x ∈ uIcc a b, HasDerivAt f (deriv f x) x := fun x _ ↦
      (hf.differentiable (by norm_num) x).hasDerivAt
    have hdf_d : ∀ x ∈ uIcc a b, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x _ ↦
      (hf1_cd.differentiable (by norm_num) x).hasDerivAt
    have he_d : ∀ x ∈ uIcc a b,
        HasDerivAt (fun t : ℝ ↦ cexp (c * (t : ℂ)) / c) (cexp (c * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      convert h2 using 1
      field_simp [hc_ne]
    have hexp_c : Continuous fun x : ℝ ↦ cexp (c * (x : ℂ)) := by fun_prop
    have hexp_int : IntervalIntegrable (fun x : ℝ ↦ cexp (c * (x : ℂ))) volume a b :=
      hexp_c.intervalIntegrable a b
    have hstep1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_d he_d
      (hf1_cd.continuous.intervalIntegrable a b) hexp_int
    have hstep2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdf_d he_d
      (hf2_c.intervalIntegrable a b) hexp_int
    rw [hfa, hfb, zero_mul, zero_mul, sub_zero, zero_sub] at hstep1
    rw [hdfa, hdf_b, zero_mul, zero_mul, sub_zero, zero_sub] at hstep2
    have hrew :
        ∫ x in a..b, f x * cexp (-2 * π * I * ((u : ℝ) * x : ℂ)) =
          (1 / c ^ 2) * ∫ x in a..b, deriv (deriv f) x * cexp (c * (x : ℂ)) := by
      have h1 :
          ∫ x in a..b, f x * cexp (-2 * π * I * ((u : ℝ) * x : ℂ)) =
            ∫ x in a..b, f x * cexp (c * (x : ℂ)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        congr 2; simp only [c]; push_cast; ring
      rw [h1, hstep1]
      have h2 :
          -(∫ x in a..b, deriv f x * (cexp (c * (x : ℂ)) / c)) =
            -(1 / c) * ∫ x in a..b, deriv f x * cexp (c * (x : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring
      rw [h2, hstep2]
      have h3 :
          -(∫ x in a..b, deriv (deriv f) x * (cexp (c * (x : ℂ)) / c)) =
            -(1 / c) * ∫ x in a..b, deriv (deriv f) x * cexp (c * (x : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_; ring
      rw [h3]
      ring
    rw [hrew, norm_mul, one_div, norm_inv, norm_pow]
    have hcnorm : ‖c‖ = 2 * π * |(u : ℝ)| := by
      simp only [c, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
    have hint : ‖∫ x in a..b, deriv (deriv f) x * cexp (c * (x : ℂ))‖ ≤ M2 * (b - a) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M2)
        (f := fun x ↦ deriv (deriv f) x * cexp (c * (x : ℂ)))
        fun x hx ↦ by
          rw [uIoc_of_le hab] at hx
          rw [norm_mul]
          have he1 : ‖cexp (c * (x : ℂ))‖ = 1 := by
            rw [show c * (x : ℂ) = ((-2 * π * (u : ℝ) * x : ℝ) : ℂ) * I by
              simp only [c]; push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [he1, mul_one]
          exact hM2_bd x ⟨hx.1.le, hx.2⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
    rw [hcnorm, inv_mul_eq_div]
    have hsq : (2 * π * |(u : ℝ)|) ^ 2 = (2 * π) ^ 2 * (u : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [hsq]
    gcongr
  refine Summable.of_norm ?_
  have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
    simp [Real.summable_nat_pow_inv]
  have hint_sq : Summable fun u : ℤ ↦ if u = 0 then (0 : ℝ) else 1 / (u : ℝ) ^ 2 := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine hnat.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      split_ifs <;> simp
    · refine hnat.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
      split_ifs <;> simp
  set g0 : ℝ := ‖∫ x in a..b, f x * cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x : ℂ))‖
  have hdom : Summable fun u : ℤ ↦
      if u = 0 then g0 else (M2 * (b - a) / (2 * π) ^ 2) * (1 / (u : ℝ) ^ 2) := by
    have h1 := hint_sq.mul_left (M2 * (b - a) / (2 * π) ^ 2)
    have h2 : Summable (fun u : ℤ ↦ if u = 0 then g0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun u hu ↦ by simp_all
    refine (h2.add h1).congr fun u ↦ ?_
    split_ifs <;> simp
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun u ↦ ?_
  by_cases hu : u = 0
  · subst hu; simp [g0]
  · simp only [hu, ↓reduceIte]
    calc ‖∫ x in a..b, f x * cexp (-2 * π * I * ((u : ℝ) * x : ℂ))‖
        ≤ M2 * (b - a) / ((2 * π) ^ 2 * (u : ℝ) ^ 2) := hF_decay u hu
      _ = (M2 * (b - a) / (2 * π) ^ 2) * (1 / (u : ℝ) ^ 2) := by ring

/-- Auxiliary 1D Poisson summation for compactly supported $C^2(\mathbb{R}, \mathbb{C})$
functions supported in `[a, b]`. -/
private lemma sum_eq_tsum_fourier_oneDim {a b : ℝ} (hab : a ≤ b) {M₁ M₂ : ℤ}
    (hM₁ : (M₁ : ℝ) ≤ a) (hM₂ : b ≤ (M₂ : ℝ))
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hsupp : ∀ x, x ∉ Icc a b → f x = 0) :
    (∑ m ∈ Finset.Icc M₁ M₂, f m) =
      ∑' u : ℤ, ∫ x in a..b, f x * cexp (-2 * π * I * ((u : ℝ) * x : ℂ)) := by
  have hfc : Continuous f := hf.continuous
  have hF_eq (u : ℤ) :
      FourierTransform.fourier f (u : ℝ) =
        ∫ x in a..b, f x * cexp (-2 * π * I * ((u : ℝ) * x : ℂ)) := by
    rw [Real.fourier_eq', intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      rw [mul_comm]
      congr 2
      push_cast; ring
    · intro x hx
      rw [hsupp x hx, zero_mul]
  have hsum_F : Summable fun u : ℤ ↦ FourierTransform.fourier f (u : ℝ) :=
    (summable_fourier_oneDim_of_contDiff_two hab hf hsupp).congr fun u ↦ (hF_eq u).symm
  have hnorm_comp :
      ∀ K : TopologicalSpace.Compacts ℝ,
        Summable fun n : ℤ ↦
          ‖ContinuousMap.restrict (↑K)
            ((⟨f, hfc⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight (n : ℝ)))‖ := by
    intro K
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
    set N : ℤ := ⌈max (|a|) (|b|) + max R 0⌉ + 1
    refine summable_of_ne_finset_zero (s := Finset.Icc (-N) N) fun n hn ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    rw [norm_eq_zero]
    ext ⟨x, hx⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_addRight, ContinuousMap.coe_mk, ContinuousMap.zero_apply]
    refine hsupp (x + n) fun hmem ↦ ?_
    have hxR : |x| ≤ max R 0 := by
      have := mem_closedBall_zero_iff.mp (hR hx)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    have hN : max (|a|) (|b|) + max R 0 < (N : ℝ) := by
      have : max (|a|) (|b|) + max R 0 ≤ (⌈max (|a|) (|b|) + max R 0⌉ : ℝ) := Int.le_ceil _
      push_cast [N]; linarith
    have habx : |x + n| ≤ max (|a|) (|b|) := by
      rw [abs_le]
      constructor
      · linarith [hmem.1, neg_abs_le a, le_max_left (|a|) (|b|)]
      · linarith [hmem.2, le_abs_self b, le_max_right (|a|) (|b|)]
    rcases hn with hlt | hgt
    · have : (n : ℝ) ≤ -(N : ℝ) := by exact_mod_cast (by omega : n ≤ -N)
      have : x + n ≤ |x| + n := by linarith [le_abs_self x]
      have : -(max (|a|) (|b|)) ≤ x + n := (abs_le.mp habx).1
      linarith
    · have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N ≤ n)
      have : -|x| + n ≤ x + n := by linarith [neg_abs_le x]
      have : x + n ≤ max (|a|) (|b|) := (abs_le.mp habx).2
      linarith
  have hpoiss := Real.tsum_eq_tsum_fourier (f := ⟨f, hfc⟩) hnorm_comp hsum_F 0
  simp only [ContinuousMap.coe_mk, zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero,
    mul_one] at hpoiss
  have hlhs : ∑' m : ℤ, f m = ∑ m ∈ Finset.Icc M₁ M₂, f m := by
    refine tsum_eq_sum fun m hm ↦ hsupp m fun hmem ↦ hm ?_
    simp only [Finset.mem_Icc]
    exact ⟨by exact_mod_cast (hM₁.trans hmem.1), by exact_mod_cast (hmem.2.trans hM₂)⟩
  rw [← hlhs, hpoiss]
  congr 1 with u
  exact hF_eq u

/-- **2D Poisson summation** for a compactly supported smooth function `F : ℝ × ℝ → ℂ` on
`[a, b] × [c, d]` whose 2D Fourier transform is summable over `ℤ × ℤ`, with $C^2$ slices in `x`
and $C^2$ partial Fourier transforms in `y`. -/
theorem sum_eq_tsum_fourierIntegral_twoDim {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {M₁ M₂ N₁ N₂ : ℤ} (hM₁ : (M₁ : ℝ) ≤ a) (hM₂ : b ≤ (M₂ : ℝ))
    (hN₁ : (N₁ : ℝ) ≤ c) (hN₂ : d ≤ (N₂ : ℝ))
    {F : ℝ × ℝ → ℂ}
    (hsupp : ∀ x y, (x ∉ Icc a b ∨ y ∉ Icc c d) → F (x, y) = 0)
    (hFx : ∀ y, ContDiff ℝ 2 (fun x ↦ F (x, y)))
    (hFy_hat : ∀ u : ℤ, ContDiff ℝ 2
      (fun y ↦ ∫ x in a..b, F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x : ℂ))))
    (hF_sum : Summable fun p : ℤ × ℤ ↦
      ∫ x in a..b, ∫ y in c..d,
        F (x, y) * cexp (-2 * π * I * ((p.1 : ℝ) * x + (p.2 : ℝ) * y : ℂ)))
    (hF_cont : Continuous F) :
    (∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, F (m, n)) =
      ∑' p : ℤ × ℤ,
        ∫ x in a..b, ∫ y in c..d,
          F (x, y) * cexp (-2 * π * I * ((p.1 : ℝ) * x + (p.2 : ℝ) * y : ℂ)) := by
  set G : ℤ → ℝ → ℂ := fun u y ↦ ∫ x in a..b, F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x : ℂ))
  have hG_supp : ∀ u y, y ∉ Icc c d → G u y = 0 := fun u y hy ↦ by
    simp only [G]
    have h0 : ∀ x, F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x : ℂ)) = 0 := fun x ↦ by
      rw [hsupp x y (Or.inr hy), zero_mul]
    simp_rw [h0]
    simp
  have h1 :
      ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂, F (m, n) =
        ∑ n ∈ Finset.Icc N₁ N₂, ∑' u : ℤ, G u n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact sum_eq_tsum_fourier_oneDim hab hM₁ hM₂ (hFx n) fun x hx ↦ hsupp x n (Or.inl hx)
  have hG_sum_n : ∀ n : ℤ, Summable fun u : ℤ ↦ G u n := fun n ↦
    summable_fourier_oneDim_of_contDiff_two hab (hFx n) fun x hx ↦ hsupp x n (Or.inl hx)
  have h2 :
      ∑ n ∈ Finset.Icc N₁ N₂, ∑' u : ℤ, G u n =
        ∑' u : ℤ, ∑ n ∈ Finset.Icc N₁ N₂, G u n :=
    (Summable.tsum_finsetSum fun n _ ↦ hG_sum_n n).symm
  have h3 (u : ℤ) :
      ∑ n ∈ Finset.Icc N₁ N₂, G u n =
        ∑' v : ℤ, ∫ y in c..d, G u y * cexp (-2 * π * I * ((v : ℝ) * y : ℂ)) :=
    sum_eq_tsum_fourier_oneDim hcd hN₁ hN₂ (hFy_hat u) fun y hy ↦ hG_supp u y hy
  have hswap (u v : ℤ) :
      (∫ y in c..d, G u y * cexp (-2 * π * I * ((v : ℝ) * y : ℂ))) =
        ∫ x in a..b, ∫ y in c..d,
          F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)) := by
    have hint : Integrable
        (Function.uncurry fun (x y : ℝ) ↦
          F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
      have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
      have hcont : Continuous fun z : ℝ × ℝ ↦
          F z * cexp (-2 * π * I * ((u : ℝ) * z.1 + (v : ℝ) * z.2 : ℂ)) := by
        refine hF_cont.mul (Complex.continuous_exp.comp ?_)
        fun_prop
      have hint_cc :
          IntegrableOn
            (Function.uncurry fun (x y : ℝ) ↦
              F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)))
            (Icc a b ×ˢ Icc c d) volume :=
        hcont.continuousOn.integrableOn_compact hcomp
      have hint_sub :
          IntegrableOn
            (Function.uncurry fun (x y : ℝ) ↦
              F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)))
            (Ioc a b ×ˢ Ioc c d) volume :=
        hint_cc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      simpa only [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict] using hint_sub
    simp only [G, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
    have hpull : ∀ y,
        (∫ x in Ioc a b, F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x : ℂ))) *
          cexp (-2 * π * I * ((v : ℝ) * y : ℂ)) =
        ∫ x in Ioc a b,
          F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)) := fun y ↦ by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpull]
    exact (MeasureTheory.integral_integral_swap hint).symm
  rw [h1, h2]
  simp_rw [h3, hswap]
  exact (hF_sum.tsum_prod' fun u ↦ hF_sum.comp_injective fun v₁ v₂ hv ↦ by simpa using hv).symm

/-! ### Section 4: 2D Fejér-weighted Weyl differencing -/

/-- **2D Fejér-weighted Weyl differencing**: for any `K ≥ 1` and any function `F : ℤ × ℤ → ℂ`
supported in `[A₁, B₁] × [A₂, B₂]` with `B₁ - A₁ ≤ L` and `B₂ - A₂ ≤ L` (`K ≤ L`),
`‖∑ p, F p‖^2 ≤ 9 * (L^2 / K^2) * (∑ p, ‖F p‖^2 + ∑_{h ≠ 0, |h| ≤
  2K} ‖∑ p, F(p+h) * star(F p)‖)`. -/
theorem norm_sum_sq_le_fejer_weyl_twoDim {A₁ B₁ A₂ B₂ : ℤ} (hA₁ : A₁ ≤ B₁) (hA₂ : A₂ ≤ B₂)
    {K : ℕ} (hK : 1 ≤ K) {L : ℝ} (hL₁ : (B₁ - A₁ : ℝ) ≤ L) (hL₂ : (B₂ - A₂ : ℝ) ≤ L)
    (hKL : (K : ℝ) ≤ L)
    (F : ℤ × ℤ → ℂ)
    (hsupp : ∀ p : ℤ × ℤ, p ∉ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂ → F p = 0) :
    ‖∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, F p‖ ^ 2 ≤
      9 * (L ^ 2 / (K : ℝ) ^ 2) *
        ((∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, ‖F p‖ ^ 2) +
          ∑ h ∈ (Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ)) ×ˢ
            Finset.Icc (-(2 * (K : ℤ))) (2 * (K : ℤ))) \ {(0, 0)},
            ‖∑ p ∈ Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂, F (p + h) * star (F p)‖) := by
  set S : Finset (ℤ × ℤ) := Finset.Icc A₁ B₁ ×ˢ Finset.Icc A₂ B₂
  set Kz : ℤ := (K : ℤ)
  set Q₁ : Finset ℤ := Finset.Ico 0 Kz
  set Q : Finset (ℤ × ℤ) := Q₁ ×ˢ Q₁
  set S' : Finset (ℤ × ℤ) := Finset.Icc A₁ (B₁ + Kz) ×ˢ Finset.Icc A₂ (B₂ + Kz)
  have hQ_card : Q.card = K ^ 2 := by
    simp only [Q, Q₁, Finset.card_product, Int.card_Ico, sub_zero, Kz, Int.toNat_natCast, sq]
  have hshift :
      ((K ^ 2 : ℕ) : ℂ) * ∑ p ∈ S, F p = ∑ q ∈ S', ∑ k ∈ Q, F (q - k) := by
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Q, ∑ q ∈ S', F (q - k) = ∑ p ∈ S, F p := fun k hk ↦ by
      simp only [Q, Q₁, Finset.mem_product, Finset.mem_Ico] at hk
      let emb : ℤ × ℤ ↪ ℤ × ℤ := ⟨fun p ↦ p + k, fun _ _ h ↦ add_right_cancel h⟩
      have hsub : S.map emb ⊆ S' := by
        intro q hq
        simp only [Finset.mem_map] at hq
        rcases hq with ⟨p, hp, rfl⟩
        change p + k ∈ S'
        simp only [S, S', Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add] at hp ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hzero : ∀ q ∈ S', q ∉ S.map emb → F (q - k) = 0 := fun q _ hq ↦
        hsupp (q - k) fun hmem ↦ hq (Finset.mem_map.mpr ⟨q - k, hmem, sub_add_cancel q k⟩)
      rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change F (p + k - k) = F p
      rw [add_sub_cancel_right]
    rw [Finset.sum_congr rfl fun k hk ↦ hinner k hk, Finset.sum_const, hQ_card, nsmul_eq_mul]
  have hCS :
      ‖∑ q ∈ S', ∑ k ∈ Q, F (q - k)‖ ^ 2 ≤
        (S'.card : ℝ) * ∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖ ^ 2 := by
    have h1 : ‖∑ q ∈ S', ∑ k ∈ Q, F (q - k)‖ ≤ ∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖ :=
      norm_sum_le _ _
    have h2 :
        (∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖) ^ 2 ≤
          (∑ _q ∈ S', (1 : ℝ) ^ 2) * ∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S' (fun _ ↦ (1 : ℝ))
        (fun q ↦ ‖∑ k ∈ Q, F (q - k)‖)
    have hcard : ∑ _q ∈ S', (1 : ℝ) ^ 2 = (S'.card : ℝ) := by simp
    rw [hcard] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hexpand :
      ((∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ Q, ∑ k₂ ∈ Q, ∑ p ∈ S, F (p + (k₂ - k₁)) * star (F p) := by
    have hq_sq (q : ℤ × ℤ) :
        ((‖∑ k ∈ Q, F (q - k)‖ : ℝ) : ℂ) ^ 2 =
          ∑ k₁ ∈ Q, ∑ k₂ ∈ Q, F (q - k₁) * star (F (q - k₂)) := by
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ by simp only [star_def]
    push_cast
    simp_rw [hq_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    simp only [Q, Q₁, Finset.mem_product, Finset.mem_Ico] at hk₂
    let emb : ℤ × ℤ ↪ ℤ × ℤ := ⟨fun p ↦ p + k₂, fun _ _ h ↦ add_right_cancel h⟩
    have hsub : S.map emb ⊆ S' := by
      intro q hq
      simp only [Finset.mem_map] at hq
      rcases hq with ⟨p, hp, rfl⟩
      change p + k₂ ∈ S'
      simp only [S, S', Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hzero : ∀ q ∈ S', q ∉ S.map emb → F (q - k₁) * star (F (q - k₂)) = 0 := fun q _ hq ↦ by
      have h0 : F (q - k₂) = 0 :=
        hsupp (q - k₂) fun hmem ↦ hq (Finset.mem_map.mpr ⟨q - k₂, hmem, sub_add_cancel q k₂⟩)
      simp [h0]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change F (p + k₂ - k₁) * star (F (p + k₂ - k₂)) = F (p + (k₂ - k₁)) * star (F p)
    have heq : p + k₂ - k₁ = p + (k₂ - k₁) := by abel
    rw [heq, add_sub_cancel_right]
  set Box_2K : Finset (ℤ × ℤ) :=
    Finset.Icc (-(2 * Kz)) (2 * Kz) ×ˢ Finset.Icc (-(2 * Kz)) (2 * Kz)
  set Hset : Finset (ℤ × ℤ) := Box_2K \ {(0, 0)}
  have hsum_le :
      ∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖ ^ 2 ≤
        (K : ℝ) ^ 2 *
          ((∑ p ∈ S, ‖F p‖ ^ 2) + ∑ h ∈ Hset, ‖∑ p ∈ S, F (p + h) * star (F p)‖) := by
    have hnorm_eq :
        ∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖ ^ 2 =
          ‖((∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hnorm_eq, hexpand]
    have htri :
        ‖∑ k₁ ∈ Q, ∑ k₂ ∈ Q, ∑ p ∈ S, F (p + (k₂ - k₁)) * star (F p)‖ ≤
          ∑ k₁ ∈ Q, ∑ k₂ ∈ Q, ‖∑ p ∈ S, F (p + (k₂ - k₁)) * star (F p)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    refine htri.trans ?_
    have hsplit_k1 : ∀ k₁ ∈ Q,
        ∑ k₂ ∈ Q, ‖∑ p ∈ S, F (p + (k₂ - k₁)) * star (F p)‖ ≤
          (∑ p ∈ S, ‖F p‖ ^ 2) + ∑ h ∈ Hset, ‖∑ p ∈ S, F (p + h) * star (F p)‖ := by
      intro k₁ hk₁
      rw [← Finset.add_sum_erase Q _ hk₁]
      refine add_le_add ?_ ?_
      · have h0eq :
            ∑ p ∈ S, F (p + (k₁ - k₁)) * star (F p) = ((∑ p ∈ S, ‖F p‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [sub_self, add_zero, star_def, Complex.mul_conj']
        rw [h0eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      · let emb : ℤ × ℤ ↪ ℤ × ℤ := ⟨fun k₂ ↦ k₂ - k₁, fun _ _ hab ↦ sub_left_injective hab⟩
        have hsub : (Q.erase k₁).map emb ⊆ Hset := by
          intro h hh
          simp only [Finset.mem_map, Finset.mem_erase] at hh
          rcases hh with ⟨k₂, ⟨hne, hk₂⟩, rfl⟩
          change k₂ - k₁ ∈ Hset
          simp only [Hset, Box_2K, Q, Q₁, Finset.mem_sdiff, Finset.mem_singleton,
            Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico, Prod.fst_sub,
            Prod.snd_sub] at hk₁ hk₂ ⊢
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, fun h0 ↦ hne ?_⟩
          exact sub_eq_zero.mp h0
        have hreidx :
            ∑ k₂ ∈ Q.erase k₁, ‖∑ p ∈ S, F (p + (k₂ - k₁)) * star (F p)‖ =
              ∑ h ∈ (Q.erase k₁).map emb, ‖∑ p ∈ S, F (p + h) * star (F p)‖ := by
          rw [Finset.sum_map]; rfl
        rw [hreidx]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    calc ∑ k₁ ∈ Q, ∑ k₂ ∈ Q, ‖∑ p ∈ S, F (p + (k₂ - k₁)) * star (F p)‖
        ≤ ∑ _k₁ ∈ Q,
            ((∑ p ∈ S, ‖F p‖ ^ 2) + ∑ h ∈ Hset, ‖∑ p ∈ S, F (p + h) * star (F p)‖) :=
          Finset.sum_le_sum hsplit_k1
      _ = (K : ℝ) ^ 2 *
            ((∑ p ∈ S, ‖F p‖ ^ 2) + ∑ h ∈ Hset, ‖∑ p ∈ S, F (p + h) * star (F p)‖) := by
          rw [Finset.sum_const, hQ_card, nsmul_eq_mul]; push_cast; ring
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hL_ge_one : 1 ≤ L := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hS'_card : (S'.card : ℝ) ≤ 9 * L ^ 2 := by
    have hcard_eq :
        S'.card = ((B₁ + Kz + 1 - A₁).toNat) * ((B₂ + Kz + 1 - A₂).toNat) := by
      simp only [S', Finset.card_product, Int.card_Icc]
    have h1 : (((B₁ + Kz + 1 - A₁).toNat : ℕ) : ℝ) ≤ 3 * L := by
      have hcast : (((B₁ + Kz + 1 - A₁).toNat : ℕ) : ℤ) = B₁ - A₁ + Kz + 1 := by omega
      have hcastR : (((B₁ + Kz + 1 - A₁).toNat : ℕ) : ℝ) =
          (B₁ - A₁ : ℝ) + (K : ℝ) + 1 := by exact_mod_cast hcast
      linarith
    have h2 : (((B₂ + Kz + 1 - A₂).toNat : ℕ) : ℝ) ≤ 3 * L := by
      have hcast : (((B₂ + Kz + 1 - A₂).toNat : ℕ) : ℤ) = B₂ - A₂ + Kz + 1 := by omega
      have hcastR : (((B₂ + Kz + 1 - A₂).toNat : ℕ) : ℝ) =
          (B₂ - A₂ : ℝ) + (K : ℝ) + 1 := by exact_mod_cast hcast
      linarith
    rw [hcard_eq, Nat.cast_mul]
    calc (((B₁ + Kz + 1 - A₁).toNat : ℕ) : ℝ) * (((B₂ + Kz + 1 - A₂).toNat : ℕ) : ℝ)
        ≤ (3 * L) * (3 * L) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 9 * L ^ 2 := by ring
  have hK4_pos : (0 : ℝ) < (K : ℝ) ^ 4 := pow_pos hK_pos 4
  have hmain :
      (K : ℝ) ^ 4 * ‖∑ p ∈ S, F p‖ ^ 2 ≤
        (9 * L ^ 2) * ((K : ℝ) ^ 2 *
          ((∑ p ∈ S, ‖F p‖ ^ 2) + ∑ h ∈ Hset, ‖∑ p ∈ S, F (p + h) * star (F p)‖)) := by
    have hlhs_eq : (K : ℝ) ^ 4 * ‖∑ p ∈ S, F p‖ ^ 2 = ‖∑ q ∈ S', ∑ k ∈ Q, F (q - k)‖ ^ 2 := by
      rw [← hshift, norm_mul, mul_pow, Complex.norm_natCast]
      push_cast; ring
    rw [hlhs_eq]
    have hsum_nn : 0 ≤ ∑ q ∈ S', ‖∑ k ∈ Q, F (q - k)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact hCS.trans (mul_le_mul hS'_card hsum_le hsum_nn (by positivity))
  have hdiv :
      ‖∑ p ∈ S, F p‖ ^ 2 ≤
        ((9 * L ^ 2) * ((K : ℝ) ^ 2 *
          ((∑ p ∈ S, ‖F p‖ ^ 2) + ∑ h ∈ Hset, ‖∑ p ∈ S, F (p + h) * star (F p)‖))) /
          (K : ℝ) ^ 4 :=
    (le_div_iff₀' hK4_pos).mpr hmain
  refine hdiv.trans_eq ?_
  have hKne : (K : ℝ) ≠ 0 := hK_pos.ne'
  field_simp [hKne]

end PaperLib.ExponentialSum

