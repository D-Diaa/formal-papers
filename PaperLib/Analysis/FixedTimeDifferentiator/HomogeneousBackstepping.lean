/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedTimeDifferentiator.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Homogeneous Backstepping Integral for Arbitrary-Order Differentiators

Analytic properties and $C^1$ Fréchet differentiability of the Cruz-Zavala–Moreno homogeneous
backstepping integral
$$I_{\mu,\nu}(y, b) = \int_{\lfloor b \rceil^\mu}^{y}
  \bigl\lfloor \lfloor s \rceil^{1/\mu} - b \bigr\rceil^\nu \, ds$$
for exponents `1 < μ` and `2 < ν`:

1. **Signed-power scaling and inversion** (`PaperLib.ODE.signedRpow_mul_pos`,
   `PaperLib.ODE.signedRpow_inv_comp`, `PaperLib.ODE.signedRpow_comp_inv`):
   positive homogeneous scaling `signedRpow p (ρ * u) = ρ ^ p * signedRpow p u` and exact mutual
   inverses `signedRpow (1 / μ) (signedRpow μ x) = x` and
   `signedRpow μ (signedRpow (1 / μ) x) = x`.
2. **Strict positivity, weighted homogeneity, and coercivity**
   (`PaperLib.ODE.levantIntegral_nonneg_and_pos`, `PaperLib.ODE.levantIntegral_eq_zero_iff`,
   `PaperLib.ODE.levantIntegral_scale`, `PaperLib.ODE.gt_one_levantIntegral_of_abs_sigma_ge`):
   `I_{\mu,\nu}(y, b) ≥ 0` with equality iff `y = signedRpow μ b`, exact weighted homogeneity
   `I_{d/m', (p - d)/m'}(ρ^d y, ρ^{m'} b) = ρ^p I_{d/m', (p - d)/m'}(y, b)` for nonzero real
   `d, m'` and arbitrary `p : ℝ`, and coercivity in `σ` when `y = signedRpow μ (b + σ)` with
   `|b| ≤ B`.
3. **Global $C^1$ Fréchet differentiability** (`PaperLib.ODE.hasFDerivAt_levantIntegral`,
   `PaperLib.ODE.continuous_levantIntegralDerivB`):
   joint Fréchet derivative of `I_{\mu,\nu}` on `ℝ × ℝ` without differentiating the non-$C^1$
   integrand argument `signedRpow (1 / μ) s` at `s = 0`, by exploiting vanishing of the integrand
   at the lower limit `s = signedRpow μ b`.

## Main declarations

- `PaperLib.ODE.signedRpow_mul_pos`, `PaperLib.ODE.signedRpow_inv_comp`,
  `PaperLib.ODE.signedRpow_comp_inv`.
- `PaperLib.ODE.levantIntegral`, `PaperLib.ODE.levantIntegral_def`,
  `PaperLib.ODE.levantIntegral_self`, `PaperLib.ODE.levantIntegralDerivY`,
  `PaperLib.ODE.levantIntegralDerivY_def`, `PaperLib.ODE.levantIntegralDerivY_zero_zero`,
  `PaperLib.ODE.levantIntegralDerivB`, `PaperLib.ODE.levantIntegralDerivB_def`,
  `PaperLib.ODE.levantIntegralDerivB_self`.
- `PaperLib.ODE.levantIntegral_nonneg_and_pos`, `PaperLib.ODE.levantIntegral_eq_zero_iff`,
  `PaperLib.ODE.levantIntegral_scale`, `PaperLib.ODE.gt_one_levantIntegral_of_abs_sigma_ge`.
- `PaperLib.ODE.hasFDerivAt_levantIntegral`, `PaperLib.ODE.continuous_levantIntegralDerivB`.
-/

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

namespace PaperLib.ODE

/-! ## 1. Signed-Power Calculus, Scaling, and Inversion -/

/-- Positive homogeneous scaling of `PaperLib.ODE.signedRpow`:
`signedRpow p (ρ * u) = ρ ^ p * signedRpow p u` for `0 < ρ`. -/
public theorem signedRpow_mul_pos (p : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    signedRpow p (ρ * u) = ρ ^ p * signedRpow p u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hρu : ρ * u < 0 := mul_neg_of_pos_of_neg hρ hu
    rw [signedRpow_of_neg hρu, signedRpow_of_neg hu, show -(ρ * u) = ρ * (-u) by ring,
      Real.mul_rpow hρ.le (neg_pos.mpr hu).le, mul_neg]
  · rw [mul_zero, signedRpow_zero_right, mul_zero]
  · rw [signedRpow_of_pos (mul_pos hρ hu), signedRpow_of_pos hu, Real.mul_rpow hρ.le hu.le]

/-- Reciprocal-exponent inversion for `PaperLib.ODE.signedRpow`:
`signedRpow (1 / μ) (signedRpow μ x) = x` whenever `0 < μ`. -/
public theorem signedRpow_inv_comp {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    signedRpow (1 / μ) (signedRpow μ x) = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg : signedRpow μ x < 0 := (signedRpow_neg_iff hμ).mpr hx
    rw [signedRpow_of_neg hneg, signedRpow_of_neg hx, neg_neg,
      ← Real.rpow_mul (neg_pos.mpr hx).le, mul_one_div_cancel hμ.ne', Real.rpow_one, neg_neg]
  · simp
  · have hpos : 0 < signedRpow μ x := (signedRpow_pos_iff hμ).mpr hx
    rw [signedRpow_of_pos hpos, signedRpow_of_pos hx, ← Real.rpow_mul hx.le,
      mul_one_div_cancel hμ.ne', Real.rpow_one]

/-- Reverse reciprocal-exponent inversion for `PaperLib.ODE.signedRpow`:
`signedRpow μ (signedRpow (1 / μ) x) = x` whenever `0 < μ`. -/
public theorem signedRpow_comp_inv {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    signedRpow μ (signedRpow (1 / μ) x) = x := by
  simpa only [one_div_one_div] using signedRpow_inv_comp (one_div_pos.mpr hμ) x

private lemma hasDerivAt_signedRpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (signedRpow p) (p * |x| ^ (p - 1)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx]
    have hd := (HasDerivAt.comp (h₂ := fun u : ℝ ↦ u ^ p) (h := Neg.neg) x
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_pos.mpr hx).ne')) (hasDerivAt_neg x)).neg
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hx)
      fun y hy ↦ signedRpow_of_neg hy p)).congr_deriv (by ring)
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero,
      hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [signedRpow_zero_right, sub_zero, zero_add, smul_eq_mul]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp).le).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hne
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_signedRpow hp0, ← Real.rpow_neg_one,
      ← Real.rpow_add (abs_pos.mpr hne) (-1) p, show -1 + p = p - 1 by ring]
  · rw [abs_of_pos hx]
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ signedRpow_of_pos hy p)

private lemma abs_signedRpow_sub_le {p B x y : ℝ} (hp : 1 < p) (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |signedRpow p x - signedRpow p y| ≤ p * B ^ (p - 1) * |x - y| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hasDerivAt_signedRpow hp u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (abs_nonneg u) _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg u) (abs_le.mpr hu) (sub_pos.mpr hp).le) hp0.le)
    (convex_Icc (-B) B) (abs_le.mp hy) (abs_le.mp hx)

/-! ## 2. Homogeneous Backstepping Integral, Positivity, Scaling, and Coercivity -/

/-- Cruz-Zavala–Moreno homogeneous backstepping integral
`∫ s in (signedRpow μ b)..y, signedRpow ν (signedRpow (1 / μ) s - b)`. -/
public noncomputable def levantIntegral (μ ν y b : ℝ) : ℝ :=
  ∫ s in (signedRpow μ b)..y, signedRpow ν (signedRpow (1 / μ) s - b)

public theorem levantIntegral_def (μ ν y b : ℝ) :
    levantIntegral μ ν y b =
      ∫ s in (signedRpow μ b)..y, signedRpow ν (signedRpow (1 / μ) s - b) := by rfl

@[simp]
public theorem levantIntegral_self (μ ν b : ℝ) :
    levantIntegral μ ν (signedRpow μ b) b = 0 :=
  intervalIntegral.integral_same

/-- Partial derivative of `PaperLib.ODE.levantIntegral` with respect to the first variable `y`. -/
public noncomputable def levantIntegralDerivY (μ ν y b : ℝ) : ℝ :=
  signedRpow ν (signedRpow (1 / μ) y - b)

public theorem levantIntegralDerivY_def (μ ν y b : ℝ) :
    levantIntegralDerivY μ ν y b = signedRpow ν (signedRpow (1 / μ) y - b) := by rfl

@[simp]
public theorem levantIntegralDerivY_zero_zero (μ ν : ℝ) :
    levantIntegralDerivY μ ν 0 0 = 0 := by
  simp [levantIntegralDerivY_def]

/-- Partial derivative of `PaperLib.ODE.levantIntegral` with respect to the second variable `b`. -/
public noncomputable def levantIntegralDerivB (μ ν y b : ℝ) : ℝ :=
  ∫ s in (signedRpow μ b)..y, (-ν * |signedRpow (1 / μ) s - b| ^ (ν - 1))

public theorem levantIntegralDerivB_def (μ ν y b : ℝ) :
    levantIntegralDerivB μ ν y b =
      ∫ s in (signedRpow μ b)..y, (-ν * |signedRpow (1 / μ) s - b| ^ (ν - 1)) := by rfl

@[simp]
public theorem levantIntegralDerivB_self (μ ν b : ℝ) :
    levantIntegralDerivB μ ν (signedRpow μ b) b = 0 :=
  intervalIntegral.integral_same

/-- Nonnegativity and off-manifold strict positivity of `PaperLib.ODE.levantIntegral` when
`1 < μ` and `2 < ν`. -/
public theorem levantIntegral_nonneg_and_pos {μ ν : ℝ} (hμ : 1 < μ) (hν : 2 < ν) (y b : ℝ) :
    0 ≤ levantIntegral μ ν y b ∧ (y ≠ signedRpow μ b → 0 < levantIntegral μ ν y b) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hν0 : 0 < ν := by linarith
  let a : ℝ := signedRpow μ b
  let f : ℝ → ℝ := fun s ↦ signedRpow ν (signedRpow (1 / μ) s - b)
  have hf_cont : Continuous f :=
    (continuous_signedRpow hν0).comp
      ((continuous_signedRpow (one_div_pos.mpr hμ0)).sub continuous_const)
  have hf_mono : StrictMono f := fun s₁ s₂ hlt ↦
    strictMono_signedRpow hν0
      (sub_lt_sub_right (strictMono_signedRpow (one_div_pos.mpr hμ0) hlt) b)
  have hfa : f a = 0 := by
    dsimp only [f, a]
    rw [signedRpow_inv_comp hμ0, sub_self, signedRpow_zero_right]
  change 0 ≤ ∫ s in a..y, f s ∧ (y ≠ a → 0 < ∫ s in a..y, f s)
  rcases lt_trichotomy y a with hlt | rfl | hgt
  · have hpos : 0 < ∫ s in a..y, f s := by
      rw [intervalIntegral.integral_symm]
      set mid : ℝ := (y + a) / 2
      have hym : y < mid := by dsimp only [mid]; linarith
      have hma : mid < a := by dsimp only [mid]; linarith
      have hf_mid : f mid < 0 := (hf_mono hma).trans_eq hfa
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) y mid)
        (hf_cont.intervalIntegrable (μ := volume) mid a)
      have hint1 : ∫ s in y..mid, f s ≤ (mid - y) * f mid := by
        calc ∫ s in y..mid, f s
            ≤ ∫ _s in y..mid, f mid :=
              intervalIntegral.integral_mono_on hym.le
                (hf_cont.intervalIntegrable (μ := volume) y mid) intervalIntegrable_const
                fun s hs ↦ hf_mono.monotone hs.2
          _ = (mid - y) * f mid := by rw [intervalIntegral.integral_const, smul_eq_mul]
      have hint2 : ∫ s in mid..a, f s ≤ 0 := by
        simpa only [intervalIntegral.integral_zero] using
          intervalIntegral.integral_mono_on hma.le
            (hf_cont.intervalIntegrable (μ := volume) mid a) intervalIntegrable_const
            fun s hs ↦ (hf_mono.monotone hs.2).trans_eq hfa
      have hneg1 : (mid - y) * f mid < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hym) hf_mid
      rw [← hsplit]
      exact neg_pos.mpr (add_lt_of_lt_of_nonpos (hint1.trans_lt hneg1) hint2)
    exact ⟨hpos.le, fun _ ↦ hpos⟩
  · simp [intervalIntegral.integral_same]
  · have hpos : 0 < ∫ s in a..y, f s := by
      set mid : ℝ := (a + y) / 2
      have ham : a < mid := by dsimp only [mid]; linarith
      have hmy : mid < y := by dsimp only [mid]; linarith
      have hf_mid : 0 < f mid := hfa.symm.trans_lt (hf_mono ham)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) a mid)
        (hf_cont.intervalIntegrable (μ := volume) mid y)
      have hint1 : 0 ≤ ∫ s in a..mid, f s :=
        intervalIntegral.integral_nonneg ham.le fun s hs ↦ hfa ▸ hf_mono.monotone hs.1
      have hint2 : (y - mid) * f mid ≤ ∫ s in mid..y, f s := by
        calc (y - mid) * f mid
            = ∫ _s in mid..y, f mid := by rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ s in mid..y, f s :=
              intervalIntegral.integral_mono_on hmy.le intervalIntegrable_const
                (hf_cont.intervalIntegrable (μ := volume) mid y) fun s hs ↦ hf_mono.monotone hs.1
      have hpos2 : 0 < (y - mid) * f mid := mul_pos (sub_pos.mpr hmy) hf_mid
      rw [← hsplit]
      exact add_pos_of_nonneg_of_pos hint1 (hpos2.trans_le hint2)
    exact ⟨hpos.le, fun _ ↦ hpos⟩

/-- Zero-locus characterization of `PaperLib.ODE.levantIntegral` when `1 < μ` and `2 < ν`. -/
public theorem levantIntegral_eq_zero_iff {μ ν : ℝ} (hμ : 1 < μ) (hν : 2 < ν) (y b : ℝ) :
    levantIntegral μ ν y b = 0 ↔ y = signedRpow μ b :=
  ⟨fun h0 ↦ by_contra fun hne ↦ ((levantIntegral_nonneg_and_pos hμ hν y b).2 hne).ne' h0,
   fun hy ↦ by rw [levantIntegral, hy, intervalIntegral.integral_same]⟩

private lemma levantIntegral_neg {μ ν : ℝ} (y b : ℝ) :
    levantIntegral μ ν (-y) (-b) = levantIntegral μ ν y b := by
  dsimp only [levantIntegral]
  rw [signedRpow_neg μ b]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s ↦ signedRpow ν (signedRpow (1 / μ) s - (-b))) (c := (-1 : ℝ)) (by norm_num)
    (a := signedRpow μ b) (b := y)
  have hjac : (-1 : ℝ)⁻¹ • ∫ x in ((-1 : ℝ) * signedRpow μ b)..((-1 : ℝ) * y),
      signedRpow ν (signedRpow (1 / μ) x - (-b)) =
      ∫ x in (signedRpow μ b)..y,
        signedRpow ν (signedRpow (1 / μ) ((-1 : ℝ) * x) - (-b)) := hsub.symm
  simp only [inv_neg, inv_one, neg_one_smul, neg_one_mul] at hjac
  have hrhs : (∫ x in (signedRpow μ b)..y,
      signedRpow ν (signedRpow (1 / μ) (-x) - (-b))) =
      -(∫ x in (signedRpow μ b)..y, signedRpow ν (signedRpow (1 / μ) x - b)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [signedRpow_neg, show -signedRpow (1 / μ) s - -b = -(signedRpow (1 / μ) s - b) by ring,
      signedRpow_neg]
  exact neg_inj.mp (hjac.trans hrhs)

/-- Weighted homogeneous scaling of `PaperLib.ODE.levantIntegral`: for real `d ≠ 0`, `m' ≠ 0`,
`p : ℝ`, `μ = d / m'`, `ν = (p - d) / m'`, and `0 < ρ`,
`levantIntegral μ ν (ρ ^ d * y) (ρ ^ m' * b) = ρ ^ p * levantIntegral μ ν y b`. -/
public theorem levantIntegral_scale {d m' p : ℝ} (hd : d ≠ 0) (hm' : m' ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (y b : ℝ) :
    let μ : ℝ := d / m'
    let ν : ℝ := (p - d) / m'
    levantIntegral μ ν (ρ ^ d * y) (ρ ^ m' * b) = ρ ^ p * levantIntegral μ ν y b := by
  intro μ ν
  have hρd_pos : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hρm_pos : 0 < ρ ^ m' := Real.rpow_pos_of_pos hρ m'
  have hpow_m_μ : (ρ ^ m') ^ μ = ρ ^ d := by
    rw [← Real.rpow_mul hρ.le]
    dsimp only [μ]; rw [mul_div_cancel₀ _ hm']
  have hpow_d_invμ : (ρ ^ d) ^ (1 / μ) = ρ ^ m' := by
    rw [← Real.rpow_mul hρ.le]
    dsimp only [μ]; rw [one_div_div, mul_div_cancel₀ _ hd]
  have hpow_m_ν : (ρ ^ m') ^ ν = ρ ^ (p - d) := by
    rw [← Real.rpow_mul hρ.le]
    dsimp only [ν]; rw [mul_div_cancel₀ _ hm']
  have hlow : signedRpow μ (ρ ^ m' * b) = ρ ^ d * signedRpow μ b := by
    rw [signedRpow_mul_pos μ hρm_pos, hpow_m_μ]
  dsimp only [levantIntegral]
  rw [hlow]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s ↦ signedRpow ν (signedRpow (1 / μ) s - ρ ^ m' * b)) hρd_pos.ne'
    (a := signedRpow μ b) (b := y)
  have hjac : (ρ ^ d)⁻¹ • ∫ x in (ρ ^ d * signedRpow μ b)..(ρ ^ d * y),
      signedRpow ν (signedRpow (1 / μ) x - ρ ^ m' * b) =
      ∫ x in (signedRpow μ b)..y,
        signedRpow ν (signedRpow (1 / μ) (ρ ^ d * x) - ρ ^ m' * b) := hsub.symm
  have hint_eq : (∫ x in (signedRpow μ b)..y,
      signedRpow ν (signedRpow (1 / μ) (ρ ^ d * x) - ρ ^ m' * b)) =
      ρ ^ (p - d) * ∫ x in (signedRpow μ b)..y,
        signedRpow ν (signedRpow (1 / μ) x - b) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [signedRpow_mul_pos (1 / μ) hρd_pos, hpow_d_invμ, ← mul_sub,
      signedRpow_mul_pos ν hρm_pos, hpow_m_ν]
  rw [hint_eq, smul_eq_mul] at hjac
  have hmul : ρ ^ d * ((ρ ^ d)⁻¹ * ∫ x in (ρ ^ d * signedRpow μ b)..(ρ ^ d * y),
      signedRpow ν (signedRpow (1 / μ) x - ρ ^ m' * b)) =
      ρ ^ d * (ρ ^ (p - d) * ∫ x in (signedRpow μ b)..y,
        signedRpow ν (signedRpow (1 / μ) x - b)) :=
    congrArg (fun z ↦ ρ ^ d * z) hjac
  rw [← mul_assoc, mul_inv_cancel₀ hρd_pos.ne', one_mul, ← mul_assoc,
    ← Real.rpow_add hρ, add_sub_cancel] at hmul
  exact hmul

/-- Coercivity of `PaperLib.ODE.levantIntegral` along `y = signedRpow μ (b + σ)`: if `|b| ≤ B` and
`2 * B + 3 ≤ |σ|`, then `1 < levantIntegral μ ν (signedRpow μ (b + σ)) b`. -/
public theorem gt_one_levantIntegral_of_abs_sigma_ge {μ ν B b σ : ℝ}
    (hμ : 1 < μ) (hν : 2 < ν) (hb : |b| ≤ B) (hσ : 2 * B + 3 ≤ |σ|) :
    1 < levantIntegral μ ν (signedRpow μ (b + σ)) b := by
  have haux : ∀ {b' σ' : ℝ}, |b'| ≤ B → 2 * B + 3 ≤ σ' →
      1 < levantIntegral μ ν (signedRpow μ (b' + σ')) b' := by
    intro b' σ' hb' hσ'
    have hμ0 : 0 < μ := zero_lt_one.trans hμ
    have hν0 : 0 < ν := by linarith
    have hb'_bounds := abs_le.mp hb'
    set u₁ : ℝ := b' + σ' / 2
    set u₂ : ℝ := b' + σ'
    have hu₁_ge1 : 1 ≤ u₁ := by dsimp only [u₁]; linarith
    have hu₁_pos : 0 < u₁ := zero_lt_one.trans_le hu₁_ge1
    have hu₂_gt : u₁ < u₂ := by dsimp only [u₁, u₂]; linarith
    have hu₂_pos : 0 < u₂ := hu₁_pos.trans hu₂_gt
    have hb_lt_u₁ : b' < u₁ := by dsimp only [u₁]; linarith
    let a : ℝ := signedRpow μ b'
    let s₁ : ℝ := signedRpow μ u₁
    let s₂ : ℝ := signedRpow μ u₂
    have ha_lt_s₁ : a < s₁ := strictMono_signedRpow hμ0 hb_lt_u₁
    have hs₁_lt_s₂ : s₁ < s₂ := strictMono_signedRpow hμ0 hu₂_gt
    let f : ℝ → ℝ := fun s ↦ signedRpow ν (signedRpow (1 / μ) s - b')
    have hf_cont : Continuous f :=
      (continuous_signedRpow hν0).comp
        ((continuous_signedRpow (one_div_pos.mpr hμ0)).sub continuous_const)
    have hf_mono : StrictMono f := fun z₁ z₂ hlt ↦
      strictMono_signedRpow hν0
        (sub_lt_sub_right (strictMono_signedRpow (one_div_pos.mpr hμ0) hlt) b')
    have hfa : f a = 0 := by
      dsimp only [f, a]; rw [signedRpow_inv_comp hμ0, sub_self, signedRpow_zero_right]
    have hfs₁_ge1 : 1 ≤ f s₁ := by
      dsimp only [f, s₁]
      rw [signedRpow_inv_comp hμ0]
      have hdiff_ge1 : 1 ≤ u₁ - b' := by dsimp only [u₁]; linarith
      rw [signedRpow_of_pos (zero_lt_one.trans_le hdiff_ge1)]
      exact Real.one_le_rpow hdiff_ge1 hν0.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) a s₁)
      (hf_cont.intervalIntegrable (μ := volume) s₁ s₂)
    have hint1 : 0 ≤ ∫ s in a..s₁, f s :=
      intervalIntegral.integral_nonneg ha_lt_s₁.le fun s hs ↦ hfa ▸ hf_mono.monotone hs.1
    have hint2 : s₂ - s₁ ≤ ∫ s in s₁..s₂, f s := by
      calc s₂ - s₁ = ∫ _s in s₁..s₂, (1 : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ s in s₁..s₂, f s :=
            intervalIntegral.integral_mono_on hs₁_lt_s₂.le intervalIntegrable_const
              (hf_cont.intervalIntegrable (μ := volume) s₁ s₂) fun s hs ↦
              hfs₁_ge1.trans (hf_mono.monotone hs.1)
    have hs_diff : u₂ - u₁ ≤ s₂ - s₁ := by
      dsimp only [s₁, s₂]
      rw [signedRpow_of_pos hu₁_pos, signedRpow_of_pos hu₂_pos]
      have h1 : u₂ ^ μ = u₂ * u₂ ^ (μ - 1) := by
        rw [← Real.rpow_one_add' hu₂_pos.le (by linarith), show 1 + (μ - 1) = μ by ring]
      have h2 : u₁ ^ μ = u₁ * u₁ ^ (μ - 1) := by
        rw [← Real.rpow_one_add' hu₁_pos.le (by linarith), show 1 + (μ - 1) = μ by ring]
      have hpow_mono : u₁ ^ (μ - 1) ≤ u₂ ^ (μ - 1) :=
        Real.rpow_le_rpow hu₁_pos.le hu₂_gt.le (sub_pos.mpr hμ).le
      have hpow_ge1 : 1 ≤ u₁ ^ (μ - 1) := Real.one_le_rpow hu₁_ge1 (sub_pos.mpr hμ).le
      rw [h1, h2]
      calc u₂ - u₁ ≤ (u₂ - u₁) * u₁ ^ (μ - 1) :=
            le_mul_of_one_le_right (sub_pos.mpr hu₂_gt).le hpow_ge1
        _ = u₂ * u₁ ^ (μ - 1) - u₁ * u₁ ^ (μ - 1) := by ring
        _ ≤ u₂ * u₂ ^ (μ - 1) - u₁ * u₁ ^ (μ - 1) :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left hpow_mono hu₂_pos.le) _
    have hu_diff : 1 < u₂ - u₁ := by dsimp only [u₁, u₂]; linarith
    change 1 < ∫ s in a..s₂, f s
    rw [← hsplit]
    exact (hu_diff.trans_le (hs_diff.trans hint2)).trans_le (le_add_of_nonneg_left hint1)
  rcases le_or_gt 0 σ with hσ_nn | hσ_neg
  · rw [abs_of_nonneg hσ_nn] at hσ
    exact haux hb hσ
  · rw [abs_of_neg hσ_neg] at hσ
    have hneg_eq : levantIntegral μ ν (signedRpow μ (-b + -σ)) (-b) =
        levantIntegral μ ν (signedRpow μ (b + σ)) b := by
      rw [show -b + -σ = -(b + σ) by ring, signedRpow_neg, levantIntegral_neg]
    rw [← hneg_eq]
    exact haux (by simpa only [abs_neg] using hb) hσ

/-! ## 3. Global $C^1$ Fréchet Differentiability of the Homogeneous Integral -/

private lemma param_integral_decomp {a : ℝ → ℝ} {g h : ℝ → ℝ → ℝ} {b₀ : ℝ}
    (hg_s : ∀ b : ℝ, Continuous (fun s ↦ g s b))
    (hh_s : Continuous (fun s ↦ h s b₀)) (y₀ dy db : ℝ) :
    (∫ s in (a (b₀ + db))..(y₀ + dy), g s (b₀ + db)) - (∫ s in (a b₀)..y₀, g s b₀) -
      (dy * g y₀ b₀ + db * ∫ s in (a b₀)..y₀, h s b₀) =
      (∫ s in (a (b₀ + db))..(a b₀), g s (b₀ + db)) +
        (∫ s in (a b₀)..y₀, (g s (b₀ + db) - g s b₀ - db * h s b₀)) +
        (∫ s in y₀..(y₀ + dy), (g s (b₀ + db) - g y₀ b₀)) := by
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    ((hg_s (b₀ + db)).intervalIntegrable (μ := volume) (a (b₀ + db)) (a b₀))
    ((hg_s (b₀ + db)).intervalIntegrable (μ := volume) (a b₀) y₀)
  have h23 := intervalIntegral.integral_add_adjacent_intervals
    ((hg_s (b₀ + db)).intervalIntegrable (μ := volume) (a (b₀ + db)) y₀)
    ((hg_s (b₀ + db)).intervalIntegrable (μ := volume) y₀ (y₀ + dy))
  have hi1 := (hg_s (b₀ + db)).intervalIntegrable (μ := volume) (a b₀) y₀
  have hi2 := (hg_s b₀).intervalIntegrable (μ := volume) (a b₀) y₀
  have hi3 := (hh_s.const_mul db).intervalIntegrable (μ := volume) (a b₀) y₀
  have hmid : (∫ s in (a b₀)..y₀, (g s (b₀ + db) - g s b₀ - db * h s b₀)) =
      (∫ s in (a b₀)..y₀, g s (b₀ + db)) - (∫ s in (a b₀)..y₀, g s b₀) -
        db * ∫ s in (a b₀)..y₀, h s b₀ := by
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
  have htop : (∫ s in y₀..(y₀ + dy), (g s (b₀ + db) - g y₀ b₀)) =
      (∫ s in y₀..(y₀ + dy), g s (b₀ + db)) - dy * g y₀ b₀ := by
    rw [intervalIntegral.integral_sub
        ((hg_s (b₀ + db)).intervalIntegrable (μ := volume) y₀ (y₀ + dy))
        intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  rw [← h23, ← h12, hmid, htop]
  ring

private lemma abs_integral_taylor_le {g h : ℝ → ℝ → ℝ} {a₀ y₀ b₀ db η : ℝ}
    (hg_deriv_b : ∀ s b : ℝ, HasDerivAt (fun β ↦ g s β) (h s b) b)
    (hh_diff : ∀ s ∈ uIcc a₀ y₀, ∀ β ∈ uIcc b₀ (b₀ + db), |h s β - h s b₀| ≤ η) :
    |∫ s in a₀..y₀, (g s (b₀ + db) - g s b₀ - db * h s b₀)| ≤ (η * |db|) * |y₀ - a₀| := by
  have hpt : ∀ s ∈ uIoc a₀ y₀, ‖g s (b₀ + db) - g s b₀ - db * h s b₀‖ ≤ η * |db| := by
    intro s hs
    have hs_u : s ∈ uIcc a₀ y₀ := uIoc_subset_uIcc hs
    let φs : ℝ → ℝ := fun β ↦ g s β - β * h s b₀
    have hφ_deriv : ∀ β ∈ uIcc b₀ (b₀ + db),
        HasDerivWithinAt φs (h s β - h s b₀) (uIcc b₀ (b₀ + db)) β := fun β _ ↦
      ((hg_deriv_b s β).sub ((hasDerivAt_id β).mul_const (h s b₀) |>.congr_deriv
        (one_mul _))).hasDerivWithinAt
    have hφ_bdd : ∀ β ∈ uIcc b₀ (b₀ + db), ‖h s β - h s b₀‖ ≤ η := fun β hβ ↦ by
      rw [Real.norm_eq_abs]; exact hh_diff s hs_u β hβ
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bdd
      (convex_uIcc b₀ (b₀ + db)) left_mem_uIcc right_mem_uIcc
    have heq_φ : φs (b₀ + db) - φs b₀ = g s (b₀ + db) - g s b₀ - db * h s b₀ := by
      dsimp only [φs]; ring
    rwa [heq_φ, Real.norm_eq_abs (b₀ + db - b₀), add_sub_cancel_left] at hmvt
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt

private lemma hasFDerivAt_param_integral {a : ℝ → ℝ} {g h : ℝ → ℝ → ℝ} {y₀ b₀ La : ℝ}
    (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hh_cont : Continuous (fun p : ℝ × ℝ ↦ h p.1 p.2))
    (hg_deriv_b : ∀ s b : ℝ, HasDerivAt (fun β ↦ g s β) (h s b) b)
    (hga0 : g (a b₀) b₀ = 0)
    (hLa_pos : 0 < La)
    (ha_lip : ∀ db : ℝ, |db| ≤ 1 → |a (b₀ + db) - a b₀| ≤ La * |db|) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ s in (a p.2)..p.1, g s p.2)
      ((g y₀ b₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ s in (a b₀)..y₀, h s b₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (y₀, b₀) := by
  have hg_s : ∀ b : ℝ, Continuous (fun s ↦ g s b) := fun b ↦
    hg_cont.comp (continuous_id.prodMk continuous_const)
  have hh_s : Continuous (fun s ↦ h s b₀) :=
    hh_cont.comp (continuous_id.prodMk continuous_const)
  set Len : ℝ := |y₀ - a b₀| + 1
  have hLen_pos : 0 < Len := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    (hg_cont.continuousAt (x := (a b₀, b₀))) (ε / (3 * La)) (by positivity)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp
    (hg_cont.continuousAt (x := (y₀, b₀))) (ε / 3) (by positivity)
  let Krect : Set (ℝ × ℝ) := uIcc (a b₀) y₀ ×ˢ Icc (b₀ - 1) (b₀ + 1)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_uIcc.prod isCompact_Icc : IsCompact Krect).uniformContinuousOn_of_continuous
      hh_cont.continuousOn)
    (ε / (3 * Len)) (by positivity)
  set r : ℝ := min (min 1 (δ₂ / 2)) (min (min δ₁ (δ₁ / La)) δ₃)
  have hr_pos : 0 < r := lt_min (lt_min zero_lt_one (half_pos hδ₂_pos))
    (lt_min (lt_min hδ₁_pos (by positivity)) hδ₃_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr_pos] with ⟨dy, db⟩ hdp
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hdp
  have hdy_lt : |dy| < r := (le_max_left _ _).trans_lt hdp
  have hdb_lt : |db| < r := (le_max_right _ _).trans_lt hdp
  have hr_le1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_δ₂ : r ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_δ₁ : r ≤ δ₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_δ₁La : r ≤ δ₁ / La :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_δ₃ : r ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hnp : |dy| ≤ ‖(dy, db)‖ ∧ |db| ≤ ‖(dy, db)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hlin : ((g y₀ b₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (∫ s in (a b₀)..y₀, h s b₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (dy, db) =
      dy * g y₀ b₀ + db * ∫ s in (a b₀)..y₀, h s b₀ := by
    change g y₀ b₀ * dy + (∫ s in (a b₀)..y₀, h s b₀) * db = _; ring
  have hdecomp := param_integral_decomp (a := a) hg_s hh_s y₀ dy db
  have hR₁_le : |∫ s in (a (b₀ + db))..(a b₀), g s (b₀ + db)| ≤ (ε / 3) * ‖(dy, db)‖ := by
    have ha_diff : |a b₀ - a (b₀ + db)| ≤ La * |db| := by
      rw [abs_sub_comm]; exact ha_lip db (hdb_lt.le.trans hr_le1)
    have hpt : ∀ s ∈ uIoc (a (b₀ + db)) (a b₀), ‖g s (b₀ + db)‖ ≤ ε / (3 * La) := fun s hs ↦ by
      have hsu := mem_uIcc.mp (uIoc_subset_uIcc hs)
      have hs_dist : |s - a b₀| ≤ |a b₀ - a (b₀ + db)| := by
        rcases hsu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          constructor <;> linarith [le_abs_self (a b₀ - a (b₀ + db)),
            neg_le_abs (a b₀ - a (b₀ + db))]
      have h1 : La * |db| < δ₁ := by
        calc La * |db| < La * (δ₁ / La) := mul_lt_mul_of_pos_left (hdb_lt.trans_le hr_δ₁La) hLa_pos
          _ = δ₁ := mul_div_cancel₀ _ hLa_pos.ne'
      have hd_pair : dist (s, b₀ + db) (a b₀, b₀) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact max_lt (hs_dist.trans_lt (ha_diff.trans_lt h1)) (hdb_lt.trans_le hr_δ₁)
      have hg_lt := hδ₁ hd_pair
      rw [hga0, Real.dist_eq, sub_zero] at hg_lt
      rw [Real.norm_eq_abs]; exact hg_lt.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hint
    calc |∫ s in (a (b₀ + db))..(a b₀), g s (b₀ + db)|
        ≤ (ε / (3 * La)) * (La * |db|) :=
          hint.trans (mul_le_mul_of_nonneg_left ha_diff (by positivity))
      _ = (ε / 3) * |db| := by field_simp [hLa_pos.ne']
      _ ≤ (ε / 3) * ‖(dy, db)‖ := mul_le_mul_of_nonneg_left hnp.2 (by positivity)
  have hR₂_le :
      |∫ s in (a b₀)..y₀, (g s (b₀ + db) - g s b₀ - db * h s b₀)| ≤ (ε / 3) * ‖(dy, db)‖ := by
    have htay := abs_integral_taylor_le hg_deriv_b (η := ε / (3 * Len))
      (a₀ := a b₀) (y₀ := y₀) (b₀ := b₀) (db := db) fun s hs_u β hβ ↦ by
        have hβ_dist : |β - b₀| ≤ |db| := by
          rw [mem_uIcc] at hβ
          rcases hβ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
            constructor <;> linarith [le_abs_self db, neg_le_abs db]
        obtain ⟨h1, h2⟩ := abs_le.mp (hβ_dist.trans (hdb_lt.le.trans hr_le1))
        have hd_rect : dist (s, β) (s, b₀) < δ₂ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_lt hδ₂_pos (hβ_dist.trans_lt (hdb_lt.trans_le (by linarith)))
        have hh_lt := hδ₂ (s, β) ⟨hs_u, ⟨by linarith, by linarith⟩⟩
          (s, b₀) ⟨hs_u, ⟨by linarith, by linarith⟩⟩ hd_rect
        rw [Real.dist_eq] at hh_lt; exact hh_lt.le
    have hlen_le : |y₀ - a b₀| ≤ Len := by dsimp only [Len]; linarith
    calc |∫ s in (a b₀)..y₀, (g s (b₀ + db) - g s b₀ - db * h s b₀)|
        ≤ ((ε / (3 * Len)) * |db|) * Len :=
          htay.trans (mul_le_mul_of_nonneg_left hlen_le (by positivity))
      _ = (ε / 3) * |db| := by field_simp [hLen_pos.ne']
      _ ≤ (ε / 3) * ‖(dy, db)‖ := mul_le_mul_of_nonneg_left hnp.2 (by positivity)
  have hR₃_le : |∫ s in y₀..(y₀ + dy), (g s (b₀ + db) - g y₀ b₀)| ≤ (ε / 3) * ‖(dy, db)‖ := by
    have hpt : ∀ s ∈ uIoc y₀ (y₀ + dy), ‖g s (b₀ + db) - g y₀ b₀‖ ≤ ε / 3 := fun s hs ↦ by
      have hsu := mem_uIcc.mp (uIoc_subset_uIcc hs)
      have hs_dist : |s - y₀| ≤ |dy| := by
        rcases hsu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
          constructor <;> linarith [le_abs_self dy, neg_le_abs dy]
      have hd_pair : dist (s, b₀ + db) (y₀, b₀) < δ₃ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact max_lt (hs_dist.trans_lt (hdy_lt.trans_le hr_δ₃)) (hdb_lt.trans_le hr_δ₃)
      have hg_lt := hδ₃ hd_pair
      rw [Real.dist_eq] at hg_lt; rw [Real.norm_eq_abs]; exact hg_lt.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hint
    exact hint.trans (mul_le_mul_of_nonneg_left hnp.1 (by positivity))
  simp only [Prod.fst_add, Prod.snd_add]
  rw [hlin, Real.norm_eq_abs, hdecomp]
  calc |(∫ s in (a (b₀ + db))..(a b₀), g s (b₀ + db)) +
          (∫ s in (a b₀)..y₀, (g s (b₀ + db) - g s b₀ - db * h s b₀)) +
          (∫ s in y₀..(y₀ + dy), (g s (b₀ + db) - g y₀ b₀))|
      ≤ |(∫ s in (a (b₀ + db))..(a b₀), g s (b₀ + db)) +
          (∫ s in (a b₀)..y₀, (g s (b₀ + db) - g s b₀ - db * h s b₀))| +
          |∫ s in y₀..(y₀ + dy), (g s (b₀ + db) - g y₀ b₀)| := abs_add_le _ _
    _ ≤ |∫ s in (a (b₀ + db))..(a b₀), g s (b₀ + db)| +
          |∫ s in (a b₀)..y₀, (g s (b₀ + db) - g s b₀ - db * h s b₀)| +
          |∫ s in y₀..(y₀ + dy), (g s (b₀ + db) - g y₀ b₀)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (ε / 3) * ‖(dy, db)‖ + (ε / 3) * ‖(dy, db)‖ + (ε / 3) * ‖(dy, db)‖ :=
        add_le_add (add_le_add hR₁_le hR₂_le) hR₃_le
    _ = ε * ‖(dy, db)‖ := by ring

private lemma continuous_param_integral {a : ℝ → ℝ} {h : ℝ → ℝ → ℝ}
    (ha_cont : Continuous a)
    (hh_cont : Continuous (fun p : ℝ × ℝ ↦ h p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in (a p.2)..p.1, h s p.2) := by
  have hh_s : ∀ b : ℝ, Continuous (fun s ↦ h s b) := fun b ↦
    hh_cont.comp (continuous_id.prodMk continuous_const)
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, b₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let Kbig : Set (ℝ × ℝ) :=
    Icc (min (a b₀) y₀ - 1) (max (a b₀) y₀ + 1) ×ˢ Icc (b₀ - 1) (b₀ + 1)
  have hKbig : IsCompact Kbig := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mh_raw, hMh_raw⟩ := hKbig.exists_bound_of_continuousOn hh_cont.continuousOn
  set Mh : ℝ := max 1 Mh_raw
  have hMh_pos : 0 < Mh := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set Len : ℝ := |y₀ - a b₀| + 1
  have hLen_pos : 0 < Len := by positivity
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := Metric.uniformContinuousOn_iff.mp
    (hKbig.uniformContinuousOn_of_continuous hh_cont.continuousOn)
    (ε / (3 * Len)) (by positivity)
  obtain ⟨δ_a, hδ_a_pos, hδ_a⟩ := Metric.continuousAt_iff.mp
    (ha_cont.continuousAt (x := b₀))
    (min 1 (ε / (3 * Mh))) (lt_min zero_lt_one (by positivity))
  set δ : ℝ := min 1 (min δ_a (min (δ_u / 2) (ε / (3 * Mh))))
  have hδ_pos : 0 < δ := lt_min zero_lt_one
    (lt_min hδ_a_pos (lt_min (half_pos hδ_u_pos) (by positivity)))
  refine ⟨δ, hδ_pos, fun ⟨y, b⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  have hy_lt : |y - y₀| < δ := (le_max_left _ _).trans_lt hdist
  have hb_lt : |b - b₀| < δ := (le_max_right _ _).trans_lt hdist
  have hb_Icc : b ∈ Icc (b₀ - 1) (b₀ + 1) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hb_lt.le.trans (min_le_left _ _))
    exact ⟨by linarith, by linarith⟩
  have hb0_Icc : b₀ ∈ Icc (b₀ - 1) (b₀ + 1) := ⟨by linarith, by linarith⟩
  have ha_lt : |a b - a b₀| < min 1 (ε / (3 * Mh)) := by
    have hd := hδ_a (by
      rw [Real.dist_eq]; exact hb_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq] at hd
  have ha_le1 : |a b - a b₀| ≤ 1 := ha_lt.le.trans (min_le_left _ _)
  have ha_eps : |a b - a b₀| ≤ ε / (3 * Mh) := ha_lt.le.trans (min_le_right _ _)
  have hy_le1 : |y - y₀| ≤ 1 := hy_lt.le.trans (min_le_left _ _)
  have hy_eps : |y - y₀| < ε / (3 * Mh) :=
    hy_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmem_s : ∀ s : ℝ, min (a b₀) y₀ - 1 ≤ s → s ≤ max (a b₀) y₀ + 1 →
      (s, b) ∈ Kbig ∧ (s, b₀) ∈ Kbig := fun s hs1 hs2 ↦
    ⟨⟨⟨hs1, hs2⟩, hb_Icc⟩, ⟨⟨hs1, hs2⟩, hb0_Icc⟩⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    ((hh_s b).intervalIntegrable (μ := volume) (a b) (a b₀))
    ((hh_s b).intervalIntegrable (μ := volume) (a b₀) y₀)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    ((hh_s b).intervalIntegrable (μ := volume) (a b) y₀)
    ((hh_s b).intervalIntegrable (μ := volume) y₀ y)
  have hdiff_eq : (∫ s in (a b)..y, h s b) - (∫ s in (a b₀)..y₀, h s b₀) =
      (∫ s in (a b)..(a b₀), h s b) + (∫ s in (a b₀)..y₀, (h s b - h s b₀)) +
        (∫ s in y₀..y, h s b) := by
    rw [← hsplit2, ← hsplit1, intervalIntegral.integral_sub
      ((hh_s b).intervalIntegrable (μ := volume) (a b₀) y₀)
      ((hh_s b₀).intervalIntegrable (μ := volume) (a b₀) y₀)]
    ring
  have hI₁_le : |∫ s in (a b)..(a b₀), h s b| ≤ ε / 3 := by
    have hpt : ∀ s ∈ uIoc (a b) (a b₀), ‖h s b‖ ≤ Mh := fun s hs ↦ by
      have hsu := mem_uIcc.mp (uIoc_subset_uIcc hs)
      obtain ⟨h1, h2⟩ := abs_le.mp ha_le1
      have hs_lo : min (a b₀) y₀ - 1 ≤ s := by
        rcases hsu with ⟨hs_a, _⟩ | ⟨hs_a, _⟩ <;> linarith [min_le_left (a b₀) y₀]
      have hs_hi : s ≤ max (a b₀) y₀ + 1 := by
        rcases hsu with ⟨_, hs_b⟩ | ⟨_, hs_b⟩ <;> linarith [le_max_left (a b₀) y₀]
      exact (hMh_raw (s, b) (hmem_s s hs_lo hs_hi).1).trans (le_max_right _ _)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_sub_comm] at hint
    exact (hint.trans (mul_le_mul_of_nonneg_left ha_eps hMh_pos.le)).trans_eq
      (by field_simp [hMh_pos.ne'])
  have hI₂_le : |∫ s in (a b₀)..y₀, (h s b - h s b₀)| ≤ ε / 3 := by
    have hpt : ∀ s ∈ uIoc (a b₀) y₀, ‖h s b - h s b₀‖ ≤ ε / (3 * Len) := fun s hs ↦ by
      have hsu := mem_uIcc.mp (uIoc_subset_uIcc hs)
      have hs_lo : min (a b₀) y₀ - 1 ≤ s := by
        rcases hsu with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          linarith [min_le_left (a b₀) y₀, min_le_right (a b₀) y₀]
      have hs_hi : s ≤ max (a b₀) y₀ + 1 := by
        rcases hsu with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
          linarith [le_max_left (a b₀) y₀, le_max_right (a b₀) y₀]
      obtain ⟨hm1, hm2⟩ := hmem_s s hs_lo hs_hi
      have hb_du : |b - b₀| < δ_u / 2 :=
        hb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hd_pair : dist (s, b) (s, b₀) < δ_u := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hδ_u_pos (by linarith)
      have hh_lt := hδ_u (s, b) hm1 (s, b₀) hm2 hd_pair
      rw [Real.dist_eq] at hh_lt; rw [Real.norm_eq_abs]; exact hh_lt.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hint
    have hlen_le : |y₀ - a b₀| ≤ Len := by dsimp only [Len]; linarith
    exact (hint.trans (mul_le_mul_of_nonneg_left hlen_le
      (by positivity))).trans_eq (by field_simp [hLen_pos.ne'])
  have hI₃_le : |∫ s in y₀..y, h s b| < ε / 3 := by
    have hpt : ∀ s ∈ uIoc y₀ y, ‖h s b‖ ≤ Mh := fun s hs ↦ by
      have hsu := mem_uIcc.mp (uIoc_subset_uIcc hs)
      obtain ⟨h1, h2⟩ := abs_le.mp hy_le1
      have hs_lo : min (a b₀) y₀ - 1 ≤ s := by
        rcases hsu with ⟨hs_a, _⟩ | ⟨hs_a, _⟩ <;> linarith [min_le_right (a b₀) y₀]
      have hs_hi : s ≤ max (a b₀) y₀ + 1 := by
        rcases hsu with ⟨_, hs_b⟩ | ⟨_, hs_b⟩ <;> linarith [le_max_right (a b₀) y₀]
      exact (hMh_raw (s, b) (hmem_s s hs_lo hs_hi).1).trans (le_max_right _ _)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hint
    exact (hint.trans_lt (mul_lt_mul_of_pos_left hy_eps hMh_pos)).trans_eq
      (by field_simp [hMh_pos.ne'])
  dsimp only
  rw [Real.dist_eq, hdiff_eq]
  calc |(∫ s in (a b)..(a b₀), h s b) + (∫ s in (a b₀)..y₀, (h s b - h s b₀)) +
          (∫ s in y₀..y, h s b)|
      ≤ |(∫ s in (a b)..(a b₀), h s b) + (∫ s in (a b₀)..y₀, (h s b - h s b₀))| +
          |∫ s in y₀..y, h s b| := abs_add_le _ _
    _ ≤ |∫ s in (a b)..(a b₀), h s b| + |∫ s in (a b₀)..y₀, (h s b - h s b₀)| +
          |∫ s in y₀..y, h s b| := add_le_add (abs_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add_of_le_of_lt (add_le_add hI₁_le hI₂_le) hI₃_le
    _ = ε := by ring

/-- Joint Fréchet differentiability of `PaperLib.ODE.levantIntegral` on `ℝ × ℝ` when
`1 < μ` and `2 < ν`. -/
public theorem hasFDerivAt_levantIntegral {μ ν : ℝ} (hμ : 1 < μ) (hν : 2 < ν) (y₀ b₀ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ levantIntegral μ ν p.1 p.2)
      (levantIntegralDerivY μ ν y₀ b₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        levantIntegralDerivB μ ν y₀ b₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (y₀, b₀) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 < ν - 1 := by linarith
  have hg_cont : Continuous
      (fun p : ℝ × ℝ ↦ signedRpow ν (signedRpow (1 / μ) p.1 - p.2)) :=
    (continuous_signedRpow hν0).comp
      (((continuous_signedRpow (one_div_pos.mpr hμ0)).comp continuous_fst).sub continuous_snd)
  have hh_cont : Continuous
      (fun p : ℝ × ℝ ↦ -ν * |signedRpow (1 / μ) p.1 - p.2| ^ (ν - 1)) :=
    continuous_const.mul
      ((continuous_abs.comp
        (((continuous_signedRpow (one_div_pos.mpr hμ0)).comp continuous_fst).sub
          continuous_snd)).rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hν1).le)
  have hg_deriv_b : ∀ s b : ℝ,
      HasDerivAt (fun β ↦ signedRpow ν (signedRpow (1 / μ) s - β))
        (-ν * |signedRpow (1 / μ) s - b| ^ (ν - 1)) b := fun s b ↦
    ((hasDerivAt_signedRpow (by linarith : 1 < ν) (signedRpow (1 / μ) s - b)).comp b
      ((hasDerivAt_const b _).sub (hasDerivAt_id b))).congr_deriv (by ring)
  have ha_lip : ∀ db : ℝ, |db| ≤ 1 →
      |signedRpow μ (b₀ + db) - signedRpow μ b₀| ≤ (μ * (|b₀| + 1) ^ (μ - 1) + 1) * |db| :=
    fun db hdb ↦ by
      have hb1 : |b₀ + db| ≤ |b₀| + 1 := (abs_add_le _ _).trans (by linarith)
      have hb2 : |b₀| ≤ |b₀| + 1 := by linarith
      have hsr := abs_signedRpow_sub_le hμ hb1 hb2
      rw [add_sub_cancel_left] at hsr
      exact hsr.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg db))
  exact hasFDerivAt_param_integral (a := signedRpow μ) hg_cont hh_cont hg_deriv_b
    (by rw [signedRpow_inv_comp hμ0, sub_self, signedRpow_zero_right])
    (by positivity) ha_lip

/-- Joint continuity of `PaperLib.ODE.levantIntegralDerivB` on `ℝ × ℝ` when
`1 < μ` and `2 < ν`. -/
public theorem continuous_levantIntegralDerivB {μ ν : ℝ} (hμ : 1 < μ) (hν : 2 < ν) :
    Continuous (fun p : ℝ × ℝ ↦ levantIntegralDerivB μ ν p.1 p.2) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hν1 : 1 < ν - 1 := by linarith
  exact continuous_param_integral (a := signedRpow μ)
    (h := fun s b ↦ -ν * |signedRpow (1 / μ) s - b| ^ (ν - 1))
    (continuous_signedRpow hμ0)
    (continuous_const.mul ((continuous_abs.comp
      (((continuous_signedRpow (one_div_pos.mpr hμ0)).comp continuous_fst).sub
        continuous_snd)).rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hν1).le))

end PaperLib.ODE
