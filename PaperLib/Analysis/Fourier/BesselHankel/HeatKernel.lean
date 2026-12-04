/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Plancherel
public import PaperLib.Analysis.SemigroupMultiplier.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bessel Heat Kernel: Gaussian Bounds `(UG)`/`(LG)` and Chapman–Kolmogorov Identity

Proves the fundamental Gaussian heat kernel estimates and semigroup convolution identity for the
multidimensional Bessel heat kernel `besselHeatKernel α` on `(PosOrthant N, besselMeasure α)` for
all `∀ j, -1 < α j`:

* **1D & `N`-D Gaussian upper and lower bounds**: combining `Real.exists_besselI_bounds` with the
  ball-volume comparability `besselMeasure_ball_volume_bounds` yields global upper `(UG)` and lower
  `(LG)` Gaussian bounds `HasUpperGaussianBound (besselMeasure α) (besselHeatKernel α) C₂ c₂` and
  `HasLowerGaussianBound (besselMeasure α) (besselHeatKernel α) C₁ c₁`.
* **Hankel representation of the heat kernel**: for `t > 0` and `x > 0`, the function
  `y ↦ besselHeatKernel1D α t x y` is the 1D unitary Hankel transform of
  `ξ ↦ exp (-t ξ^2) * hankelKernel1D α (x ξ)` (`hankelTransform1D_exp_mul_hankelKernel1D`).
* **Pointwise Chapman–Kolmogorov identity**: combining Plancherel (`inner_hankelTransform1D`) with
  Weber's second exponential integral (`integral_exp_neg_mul_sq_mul_hankelKernel1D_mul`) proves
  the pointwise 1D and `N`-dimensional Chapman–Kolmogorov identities `besselHeatKernel1D_add` and
  `besselHeatKernel_add`, and hence `HasChapmanKolmogorov (besselMeasure α) (besselHeatKernel α)`.

## Main declarations

* `MeasureTheory.exists_besselHeatKernel1D_upper_bound`,
  `MeasureTheory.exists_besselHeatKernel1D_lower_bound`.
* `MeasureTheory.exists_hasUpperGaussianBound_besselHeatKernel`,
  `MeasureTheory.exists_hasLowerGaussianBound_besselHeatKernel`.
* `MeasureTheory.memLp_exp_neg_mul_sq_mul_hankelKernel1D`,
  `MeasureTheory.hankelTransform1D_exp_mul_hankelKernel1D`.
* `MeasureTheory.besselHeatKernel1D_add`, `MeasureTheory.besselHeatKernel_add`,
  `MeasureTheory.hasChapmanKolmogorov_besselHeatKernel`.
-/

@[expose] public section

noncomputable section

open Filter Metric MeasureTheory Set Topology
open PaperLib.MeasureTheory
open scoped ENNReal NNReal Nat Real ComplexInnerProductSpace

namespace MeasureTheory

/-! ### 1. Elementary Polynomial-vs-Gaussian Absorption Inequalities -/

private lemma exists_one_add_rpow_mul_exp_neg_sq_le (p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 ≤ u → (1 + u) ^ p * Real.exp (-c * u ^ 2) ≤ K := by
  let k : ℕ := Nat.ceil (p / 2)
  have hk : p ≤ 2 * (k : ℝ) := by
    have := Nat.le_ceil (p / 2)
    linarith
  let K : ℝ := max ((2 : ℝ) ^ (2 * k)) ((2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) / c ^ k)
  refine ⟨K, by positivity, fun u hu ↦ ?_⟩
  have h1u : 1 ≤ 1 + u := by linarith
  have hp_le : (1 + u) ^ p ≤ (1 + u) ^ (2 * k) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1u (by push_cast; linarith)
  by_cases hu1 : u ≤ 1
  · have hpow : (1 + u) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (2 * k)
    have hexp : Real.exp (-c * u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    calc (1 + u) ^ p * Real.exp (-c * u ^ 2)
        ≤ (1 + u) ^ (2 * k) * 1 := mul_le_mul hp_le hexp (Real.exp_pos _).le (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * k) := by linarith
      _ ≤ K := le_max_left _ _
  · push Not at hu1
    have hpow : (1 + u) ^ (2 * k) ≤ (2 * u) ^ (2 * k) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (2 * k)
    have hpow' : (2 * u) ^ (2 * k) = (2 : ℝ) ^ (2 * k) * (u ^ 2) ^ k := by
      rw [mul_pow, pow_mul u 2 k]
    have hexp_ge : (c * u ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * u ^ 2) :=
      Real.pow_div_factorial_le_exp (c * u ^ 2) (by positivity) k
    have hexp_le : Real.exp (-c * u ^ 2) ≤ (k.factorial : ℝ) / (c * u ^ 2) ^ k := by
      rw [show -c * u ^ 2 = -(c * u ^ 2) by ring, Real.exp_neg]
      rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hexp_ge (by positivity : 0 ≤ (k.factorial : ℝ))
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith
    calc (1 + u) ^ p * Real.exp (-c * u ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * (u ^ 2) ^ k * ((k.factorial : ℝ) / (c * u ^ 2) ^ k) :=
          mul_le_mul (hp_le.trans (hpow.trans_eq hpow')) hexp_le (Real.exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) / c ^ k := by
          rw [mul_pow]
          have hu2 : (u ^ 2) ^ k ≠ 0 := by positivity
          have hc' : c ^ k ≠ 0 := by positivity
          field_simp [hu2, hc']
      _ ≤ K := le_max_right _ _

/-! ### 2. 1D Bessel Heat Kernel Gaussian Bounds -/

private lemma besselHeatKernel1D_eq_scaled {α t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    besselHeatKernel1D α t x y =
      (2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2) *
        Real.exp (-(x - y) ^ 2 / (4 * t)) *
        ((x * y / (2 * t)) ^ (-((α - 1) / 2)) *
          (1 + x * y / (2 * t)) ^ (α / 2) *
          Real.exp (-(x * y / (2 * t))) * Real.besselI ((α - 1) / 2) (x * y / (2 * t))) := by
  have hxy : 0 < x * y := mul_pos hx hy
  have h2t : 0 < 2 * t := mul_pos two_pos ht
  have hu : 0 < x * y / (2 * t) := div_pos hxy h2t
  have h1u : 0 < 1 + x * y / (2 * t) := by positivity
  rw [besselHeatKernel1D_def]
  have h1 : (x * y) ^ (-((α - 1) / 2)) =
      (2 * t) ^ (-((α - 1) / 2)) * (x * y / (2 * t)) ^ (-((α - 1) / 2)) := by
    rw [Real.div_rpow hxy.le h2t.le]
    have hne : (2 * t) ^ (-((α - 1) / 2)) ≠ 0 := (Real.rpow_pos_of_pos h2t _).ne'
    field_simp [hne]
  have h2 : (2 * t)⁻¹ * (2 * t) ^ (-((α - 1) / 2)) = (2 * t) ^ (-((α + 1) / 2)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h2t]; congr 1; ring
  have h3 : (1 + x * y / (2 * t)) ^ (-α / 2) * (1 + x * y / (2 * t)) ^ (α / 2) = 1 := by
    rw [← Real.rpow_add h1u, show -α / 2 + α / 2 = 0 by ring, Real.rpow_zero]
  have h4 : Real.exp (-(x - y) ^ 2 / (4 * t)) * Real.exp (-(x * y / (2 * t))) =
      Real.exp (-(x ^ 2 + y ^ 2) / (4 * t)) := by
    rw [← Real.exp_add]; congr 1; field_simp [ht.ne']; ring
  have hneg : -(α - 1) / 2 = -((α - 1) / 2) := by ring
  rw [hneg]
  calc (2 * t)⁻¹ * (x * y) ^ (-((α - 1) / 2)) * Real.besselI ((α - 1) / 2) (x * y / (2 * t)) *
        Real.exp (-(x ^ 2 + y ^ 2) / (4 * t))
      = ((2 * t)⁻¹ * (2 * t) ^ (-((α - 1) / 2))) *
          ((1 + x * y / (2 * t)) ^ (-α / 2) * (1 + x * y / (2 * t)) ^ (α / 2)) *
          (Real.exp (-(x - y) ^ 2 / (4 * t)) * Real.exp (-(x * y / (2 * t)))) *
          ((x * y / (2 * t)) ^ (-((α - 1) / 2)) *
            Real.besselI ((α - 1) / 2) (x * y / (2 * t))) := by
        rw [h1, h3, h4]; ring
    _ = (2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2) *
          Real.exp (-(x - y) ^ 2 / (4 * t)) *
          ((x * y / (2 * t)) ^ (-((α - 1) / 2)) * (1 + x * y / (2 * t)) ^ (α / 2) *
            Real.exp (-(x * y / (2 * t))) * Real.besselI ((α - 1) / 2) (x * y / (2 * t))) := by
        rw [h2]; ring

private lemma two_mul_t_add_xy_ratio_le {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (α : ℝ) :
    (y + Real.sqrt t) ^ α * (2 * t + x * y) ^ (-α / 2) ≤
      max (4 ^ |α|) (2 ^ |α|) * (1 + |x - y| / Real.sqrt t) ^ |α| := by
  set s : ℝ := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  set u : ℝ := |x - y| / s
  have hu0 : 0 ≤ u := by positivity
  have hys : 0 < y + s := by positivity
  have h2txy : 0 < 2 * t + x * y := by positivity
  by_cases hα0 : 0 ≤ α
  · rw [abs_of_nonneg hα0]
    have hratio_sq : (y + s) ^ 2 / (2 * t + x * y) ≤ 4 * (1 + u) ^ 2 := by
      rw [div_le_iff₀ h2txy]
      by_cases hxy2 : y / 2 ≤ x
      · have h1 : (y + s) ^ 2 ≤ 4 * (2 * t + x * y) := by nlinarith [hs2, sq_nonneg (y - 2 * s)]
        have h2 : (1 : ℝ) ≤ (1 + u) ^ 2 := by nlinarith [hu0]
        nlinarith
      · push Not at hxy2
        have hy_le : y / 2 ≤ |x - y| := by rw [abs_of_neg (by linarith)]; linarith
        have hsu : s * u = |x - y| := mul_div_cancel₀ _ hs.ne'
        have hys_le : y + s ≤ 2 * s * (1 + u) := by linarith
        have h1 : (y + s) ^ 2 ≤ 4 * t * (1 + u) ^ 2 := by
          have := pow_le_pow_left₀ hys.le hys_le 2
          nlinarith [hs2]
        nlinarith [mul_pos hx hy, sq_nonneg (1 + u)]
    have hpow_le := Real.rpow_le_rpow (by positivity) hratio_sq (by linarith : 0 ≤ α / 2)
    rw [Real.div_rpow (by positivity) h2txy.le, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (y + s) 2, ← Real.rpow_mul hys.le,
      ← Real.rpow_natCast (1 + u) 2, ← Real.rpow_mul (by positivity : 0 ≤ 1 + u)] at hpow_le
    simp only [Nat.cast_ofNat, show (2 : ℝ) * (α / 2) = α by ring] at hpow_le
    have h4le : (4 : ℝ) ^ (α / 2) ≤ (4 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hrew : (y + s) ^ α * (2 * t + x * y) ^ (-α / 2) =
        (y + s) ^ α / (2 * t + x * y) ^ (α / 2) := by
      rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg h2txy.le, ← div_eq_mul_inv]
    rw [hrew]
    exact hpow_le.trans (mul_le_mul_of_nonneg_right
      (h4le.trans (le_max_left _ _)) (by positivity))
  · push Not at hα0
    set β : ℝ := -α
    have hβ : 0 < β := neg_pos.mpr hα0
    rw [abs_of_neg hα0]
    have h2txy_le : 2 * t + x * y ≤ 2 * (y + s) ^ 2 * (1 + u) := by
      have hsu : s * u = |x - y| := mul_div_cancel₀ _ hs.ne'
      have hx_le : x ≤ y + s * u := by linarith [le_abs_self (x - y)]
      have hxy_le : x * y ≤ y ^ 2 + s * y * u := by nlinarith [hx_le]
      have h1 : 2 * t + y ^ 2 + s * y * u ≤ 2 * (y + s) ^ 2 * (1 + u) := by
        nlinarith [hs2, sq_nonneg y, sq_nonneg s, mul_nonneg (sq_nonneg y) hu0,
          mul_nonneg (sq_nonneg s) hu0, mul_nonneg (mul_nonneg hs.le hy.le) hu0]
      linarith
    have hdiv_le : (2 * t + x * y) / (y + s) ^ 2 ≤ 2 * (1 + u) := by
      rw [div_le_iff₀ (by positivity : 0 < (y + s) ^ 2)]
      linarith
    have hpow_le := Real.rpow_le_rpow (by positivity) hdiv_le (by positivity : 0 ≤ β / 2)
    rw [Real.div_rpow h2txy.le (by positivity), Real.mul_rpow two_pos.le (by positivity),
      ← Real.rpow_natCast (y + s) 2, ← Real.rpow_mul hys.le] at hpow_le
    simp only [Nat.cast_ofNat, show (2 : ℝ) * (β / 2) = β by ring] at hpow_le
    have h2le : (2 : ℝ) ^ (β / 2) ≤ (2 : ℝ) ^ β :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h1ule : (1 + u) ^ (β / 2) ≤ (1 + u) ^ β :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hrew : (y + s) ^ α * (2 * t + x * y) ^ (-α / 2) =
        (2 * t + x * y) ^ (β / 2) / (y + s) ^ β := by
      rw [show α = -β by dsimp [β]; ring, Real.rpow_neg hys.le, show -(-β) / 2 = β / 2 by ring,
        mul_comm, ← div_eq_mul_inv]
    rw [hrew]
    exact hpow_le.trans (mul_le_mul (h2le.trans (le_max_right _ _)) h1ule (by positivity)
      (by positivity))

private lemma two_mul_t_rpow_rewrite {α t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    (2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2) =
      (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2) * (Real.sqrt t)⁻¹ *
        (2 * t + x * y) ^ (-α / 2) := by
  have h2t : 0 < 2 * t := mul_pos two_pos ht
  have h2txy : 0 < 2 * t + x * y := by positivity
  have h1 : 1 + x * y / (2 * t) = (2 * t + x * y) / (2 * t) := by field_simp [h2t.ne']
  rw [h1, Real.div_rpow h2txy.le h2t.le, Real.mul_rpow two_pos.le ht.le,
    Real.mul_rpow two_pos.le ht.le]
  have hpowt : t ^ (-((α + 1) / 2)) / t ^ (-α / 2) = (Real.sqrt t)⁻¹ := by
    rw [← Real.rpow_sub ht, show -((α + 1) / 2) - -α / 2 = -(1 / 2) by ring,
      Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  have hpow2 : (2 : ℝ) ^ (-α / 2) = ((2 : ℝ) ^ (α / 2))⁻¹ := by
    rw [show -α / 2 = -(α / 2) by ring, Real.rpow_neg two_pos.le]
  have h2ne : (2 : ℝ) ^ (-α / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have htne : t ^ (-α / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  calc (2 : ℝ) ^ (-((α + 1) / 2)) * t ^ (-((α + 1) / 2)) *
        ((2 * t + x * y) ^ (-α / 2) / ((2 : ℝ) ^ (-α / 2) * t ^ (-α / 2)))
      = (2 : ℝ) ^ (-((α + 1) / 2)) * ((2 : ℝ) ^ (-α / 2))⁻¹ *
          (t ^ (-((α + 1) / 2)) / t ^ (-α / 2)) * (2 * t + x * y) ^ (-α / 2) := by
        field_simp [h2ne, htne]
    _ = (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2) * (Real.sqrt t)⁻¹ *
          (2 * t + x * y) ^ (-α / 2) := by
        rw [hpowt, hpow2, inv_inv]

private lemma scaled_besselI_cancel {α z c : ℝ} (hz : 0 < z) :
    z ^ (-((α - 1) / 2)) * (1 + z) ^ (α / 2) * Real.exp (-z) *
      (c * z ^ ((α - 1) / 2) * (1 + z) ^ (-((α - 1) / 2) - 1 / 2) * Real.exp z) = c := by
  have h1z : 0 < 1 + z := by positivity
  have h1 : z ^ (-((α - 1) / 2)) * z ^ ((α - 1) / 2) = 1 := by
    rw [← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero]
  have h2 : (1 + z) ^ (α / 2) * (1 + z) ^ (-((α - 1) / 2) - 1 / 2) = 1 := by
    rw [← Real.rpow_add h1z, show α / 2 + (-((α - 1) / 2) - 1 / 2) = 0 by ring, Real.rpow_zero]
  have h3 : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ = c * (z ^ (-((α - 1) / 2)) * z ^ ((α - 1) / 2)) *
            ((1 + z) ^ (α / 2) * (1 + z) ^ (-((α - 1) / 2) - 1 / 2)) *
            (Real.exp (-z) * Real.exp z) := by ring
    _ = c := by rw [h1, h2, h3]; ring

/-- 1D Bessel heat kernel upper Gaussian bound: for every `-1 < α`, there exists `C > 0` such that
for all `t, x, y > 0`,
`besselHeatKernel1D α t x y ≤ C * (√t * (y + √t)^α)⁻¹ * exp (-(x - y)^2 / (8 * t))`. -/
theorem exists_besselHeatKernel1D_upper_bound {α : ℝ} (hα : -1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x y : ℝ, 0 < t → 0 < x → 0 < y →
      besselHeatKernel1D α t x y ≤
        C * (Real.sqrt t * (y + Real.sqrt t) ^ α)⁻¹ * Real.exp (-(x - y) ^ 2 / (8 * t)) := by
  obtain ⟨_, c₂, _, hc₂, hI⟩ := Real.exists_besselI_bounds (ν := (α - 1) / 2) (by linarith)
  obtain ⟨K, hK, hKbd⟩ := exists_one_add_rpow_mul_exp_neg_sq_le |α| (c := 1 / 8) (by norm_num)
  let C0 : ℝ := c₂ * (2 : ℝ) ^ (-((α + 1) / 2) + |α| / 2) * max (4 ^ |α|) (2 ^ |α|) * K
  refine ⟨C0, by positivity, fun t x y ht hx hy ↦ ?_⟩
  have h2t : 0 < 2 * t := mul_pos two_pos ht
  have hxy2t : 0 < x * y / (2 * t) := div_pos (mul_pos hx hy) h2t
  have hIb : (x * y / (2 * t)) ^ (-((α - 1) / 2)) * (1 + x * y / (2 * t)) ^ (α / 2) *
      Real.exp (-(x * y / (2 * t))) * Real.besselI ((α - 1) / 2) (x * y / (2 * t)) ≤ c₂ := by
    have hmul := mul_le_mul_of_nonneg_left (hI (x * y / (2 * t)) hxy2t).2
      (by positivity : 0 ≤ (x * y / (2 * t)) ^ (-((α - 1) / 2)) *
        (1 + x * y / (2 * t)) ^ (α / 2) * Real.exp (-(x * y / (2 * t))))
    exact hmul.trans_eq (scaled_besselI_cancel hxy2t)
  have hmain : besselHeatKernel1D α t x y ≤
      c₂ * ((2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2)) *
        Real.exp (-(x - y) ^ 2 / (4 * t)) := by
    rw [besselHeatKernel1D_eq_scaled ht hx hy]
    have hpos : 0 ≤ (2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2) *
        Real.exp (-(x - y) ^ 2 / (4 * t)) := by positivity
    calc _ ≤ (2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2) *
              Real.exp (-(x - y) ^ 2 / (4 * t)) * c₂ := mul_le_mul_of_nonneg_left hIb hpos
      _ = _ := by ring
  set s : ℝ := Real.sqrt t
  set u : ℝ := |x - y| / s
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  have hu0 : 0 ≤ u := by positivity
  have hratio := two_mul_t_add_xy_ratio_le ht hx hy α
  have h2_le : (2 : ℝ) ^ (α / 2) ≤ (2 : ℝ) ^ (|α| / 2) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [le_abs_self α])
  have hexp_split : Real.exp (-(x - y) ^ 2 / (4 * t)) =
      Real.exp (-(1 / 8) * u ^ 2) * Real.exp (-(x - y) ^ 2 / (8 * t)) := by
    rw [← Real.exp_add]; congr 1
    dsimp [u]; rw [div_pow, sq_abs, hs2]; field_simp [ht.ne']; ring
  have hys_pos : 0 < (y + s) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hys_inv : (2 * t + x * y) ^ (-α / 2) =
      ((y + s) ^ α)⁻¹ * ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)) := by
    field_simp [hys_pos.ne']
  rw [two_mul_t_rpow_rewrite ht hx hy, hys_inv, hexp_split] at hmain
  have hrew : c₂ * ((2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2) * s⁻¹ *
        (((y + s) ^ α)⁻¹ * ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)))) *
        (Real.exp (-(1 / 8) * u ^ 2) * Real.exp (-(x - y) ^ 2 / (8 * t))) =
      (c₂ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2)) *
        ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)) *
        ((s * (y + s) ^ α)⁻¹ * Real.exp (-(1 / 8) * u ^ 2) *
          Real.exp (-(x - y) ^ 2 / (8 * t))) := by
    rw [mul_inv]; ring
  rw [hrew] at hmain
  refine hmain.trans ?_
  calc (c₂ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2)) *
        ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)) *
        ((s * (y + s) ^ α)⁻¹ * Real.exp (-(1 / 8) * u ^ 2) * Real.exp (-(x - y) ^ 2 / (8 * t)))
      ≤ (c₂ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (|α| / 2)) *
          (max (4 ^ |α|) (2 ^ |α|) * (1 + u) ^ |α|) *
          ((s * (y + s) ^ α)⁻¹ * Real.exp (-(1 / 8) * u ^ 2) *
            Real.exp (-(x - y) ^ 2 / (8 * t))) := by
        have h1 : c₂ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2) ≤
            c₂ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (|α| / 2) :=
          mul_le_mul_of_nonneg_left h2_le (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 hratio (by positivity) (by positivity)) (by positivity)
    _ = c₂ * (2 : ℝ) ^ (-((α + 1) / 2) + |α| / 2) * max (4 ^ |α|) (2 ^ |α|) *
          ((1 + u) ^ |α| * Real.exp (-(1 / 8) * u ^ 2)) *
          ((s * (y + s) ^ α)⁻¹ * Real.exp (-(x - y) ^ 2 / (8 * t))) := by
        rw [Real.rpow_add two_pos]; ring
    _ ≤ C0 * (s * (y + s) ^ α)⁻¹ * Real.exp (-(x - y) ^ 2 / (8 * t)) := by
        have hK1 := hKbd u hu0
        have hpos : 0 ≤ c₂ * (2 : ℝ) ^ (-((α + 1) / 2) + |α| / 2) * max (4 ^ |α|) (2 ^ |α|) *
            ((s * (y + s) ^ α)⁻¹ * Real.exp (-(x - y) ^ 2 / (8 * t))) := by positivity
        dsimp [C0]
        nlinarith

/-- 1D Bessel heat kernel lower Gaussian bound: for every `-1 < α`, there exists `c > 0` such that
for all `t, x, y > 0`,
`c * (√t * (y + √t)^α)⁻¹ * exp (-(x - y)^2 / (2 * t)) ≤ besselHeatKernel1D α t x y`. -/
theorem exists_besselHeatKernel1D_lower_bound {α : ℝ} (hα : -1 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ t x y : ℝ, 0 < t → 0 < x → 0 < y →
      c * (Real.sqrt t * (y + Real.sqrt t) ^ α)⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * t)) ≤
        besselHeatKernel1D α t x y := by
  obtain ⟨c₁, _, hc₁, _, hI⟩ := Real.exists_besselI_bounds (ν := (α - 1) / 2) (by linarith)
  obtain ⟨K, hK, hKbd⟩ := exists_one_add_rpow_mul_exp_neg_sq_le |α| (c := 1 / 4) (by norm_num)
  let c0 : ℝ := c₁ * (2 : ℝ) ^ (-((α + 1) / 2) - |α| / 2) *
    (max (4 ^ |α|) (2 ^ |α|) * K)⁻¹
  refine ⟨c0, by positivity, fun t x y ht hx hy ↦ ?_⟩
  have h2t : 0 < 2 * t := mul_pos two_pos ht
  have hxy2t : 0 < x * y / (2 * t) := div_pos (mul_pos hx hy) h2t
  have hIb : c₁ ≤ (x * y / (2 * t)) ^ (-((α - 1) / 2)) * (1 + x * y / (2 * t)) ^ (α / 2) *
      Real.exp (-(x * y / (2 * t))) * Real.besselI ((α - 1) / 2) (x * y / (2 * t)) := by
    have hmul := mul_le_mul_of_nonneg_left (hI (x * y / (2 * t)) hxy2t).1
      (by positivity : 0 ≤ (x * y / (2 * t)) ^ (-((α - 1) / 2)) *
        (1 + x * y / (2 * t)) ^ (α / 2) * Real.exp (-(x * y / (2 * t))))
    exact (scaled_besselI_cancel hxy2t).symm.trans_le hmul
  have hmain : c₁ * ((2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2)) *
      Real.exp (-(x - y) ^ 2 / (4 * t)) ≤ besselHeatKernel1D α t x y := by
    rw [besselHeatKernel1D_eq_scaled ht hx hy]
    have hpos : 0 ≤ (2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2) *
        Real.exp (-(x - y) ^ 2 / (4 * t)) := by positivity
    calc _ = (2 * t) ^ (-((α + 1) / 2)) * (1 + x * y / (2 * t)) ^ (-α / 2) *
              Real.exp (-(x - y) ^ 2 / (4 * t)) * c₁ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hIb hpos
  set s : ℝ := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  set u : ℝ := |x - y| / s
  have hu0 : 0 ≤ u := by positivity
  have hinv_ratio : (y + s) ^ (-α) * (2 * t + x * y) ^ (α / 2) ≤
      max (4 ^ |α|) (2 ^ |α|) * (1 + u) ^ |α| := by
    have h := two_mul_t_add_xy_ratio_le ht hx hy (-α)
    simpa [abs_neg, neg_neg] using h
  have hlower_ratio : (max (4 ^ |α|) (2 ^ |α|) * K)⁻¹ * Real.exp (-(1 / 4) * u ^ 2) ≤
      (y + s) ^ α * (2 * t + x * y) ^ (-α / 2) := by
    have hprod_eq : ((y + s) ^ (-α) * (2 * t + x * y) ^ (α / 2)) *
        ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)) = 1 := by
      have h1 : (y + s) ^ (-α) * (y + s) ^ α = 1 := by
        rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      have h2 : (2 * t + x * y) ^ (α / 2) * (2 * t + x * y) ^ (-α / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
      calc _ = ((y + s) ^ (-α) * (y + s) ^ α) *
                ((2 * t + x * y) ^ (α / 2) * (2 * t + x * y) ^ (-α / 2)) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    have hmul_le : ((y + s) ^ (-α) * (2 * t + x * y) ^ (α / 2)) * Real.exp (-(1 / 4) * u ^ 2) ≤
        max (4 ^ |α|) (2 ^ |α|) * K := by
      calc _ ≤ (max (4 ^ |α|) (2 ^ |α|) * (1 + u) ^ |α|) * Real.exp (-(1 / 4) * u ^ 2) :=
            mul_le_mul_of_nonneg_right hinv_ratio (Real.exp_pos _).le
        _ = max (4 ^ |α|) (2 ^ |α|) * ((1 + u) ^ |α| * Real.exp (-(1 / 4) * u ^ 2)) := by ring
        _ ≤ max (4 ^ |α|) (2 ^ |α|) * K :=
            mul_le_mul_of_nonneg_left (hKbd u hu0) (by positivity)
    have hpos_m : 0 < max (4 ^ |α|) (2 ^ |α|) * K := by positivity
    have hpos_r : 0 < (y + s) ^ α * (2 * t + x * y) ^ (-α / 2) := by positivity
    rw [inv_mul_le_iff₀ hpos_m]
    calc Real.exp (-(1 / 4) * u ^ 2)
        = ((y + s) ^ (-α) * (2 * t + x * y) ^ (α / 2) * Real.exp (-(1 / 4) * u ^ 2)) *
            ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)) := by
          linear_combination -Real.exp (-(1 / 4) * u ^ 2) * hprod_eq
      _ ≤ (max (4 ^ |α|) (2 ^ |α|) * K) * ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)) :=
          mul_le_mul_of_nonneg_right hmul_le hpos_r.le
  have h2_ge : (2 : ℝ) ^ (-(|α| / 2)) ≤ (2 : ℝ) ^ (α / 2) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [neg_abs_le α])
  have hexp_split : Real.exp (-(x - y) ^ 2 / (2 * t)) =
      Real.exp (-(1 / 4) * u ^ 2) * Real.exp (-(x - y) ^ 2 / (4 * t)) := by
    rw [← Real.exp_add]; congr 1
    dsimp [u]; rw [div_pow, sq_abs, hs2]; field_simp [ht.ne']; ring
  have hys_pos : 0 < (y + s) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hys_inv : (2 * t + x * y) ^ (-α / 2) =
      ((y + s) ^ α)⁻¹ * ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)) := by
    field_simp [hys_pos.ne']
  refine le_trans ?_ hmain
  rw [two_mul_t_rpow_rewrite ht hx hy, hys_inv, hexp_split]
  have hpow2 : (2 : ℝ) ^ (-((α + 1) / 2) - |α| / 2) =
      (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (-(|α| / 2)) := by
    rw [← Real.rpow_add two_pos]; rfl
  calc c0 * (s * (y + s) ^ α)⁻¹ *
        (Real.exp (-(1 / 4) * u ^ 2) * Real.exp (-(x - y) ^ 2 / (4 * t)))
      = (c₁ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (-(|α| / 2))) *
          ((max (4 ^ |α|) (2 ^ |α|) * K)⁻¹ * Real.exp (-(1 / 4) * u ^ 2)) *
          ((s * (y + s) ^ α)⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * t))) := by
        dsimp [c0]; rw [hpow2]; ring
    _ ≤ (c₁ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2)) *
          ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)) *
          ((s * (y + s) ^ α)⁻¹ * Real.exp (-(x - y) ^ 2 / (4 * t))) := by
        have h1 : c₁ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (-(|α| / 2)) ≤
            c₁ * (2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2) :=
          mul_le_mul_of_nonneg_left h2_ge (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 hlower_ratio (by positivity) (by positivity)) (by positivity)
    _ = c₁ * ((2 : ℝ) ^ (-((α + 1) / 2)) * (2 : ℝ) ^ (α / 2) * s⁻¹ *
          (((y + s) ^ α)⁻¹ * ((y + s) ^ α * (2 * t + x * y) ^ (-α / 2)))) *
          Real.exp (-(x - y) ^ 2 / (4 * t)) := by
        rw [mul_inv]; ring

/-! ### 3. `N`-Dimensional Gaussian Bounds `(UG)` and `(LG)` -/

private lemma dist_sq_posOrthant {N : ℕ} (x y : PosOrthant N) :
    (dist x y) ^ 2 = ∑ j : Fin N, (x.val j - y.val j) ^ 2 := by
  change (dist x.val y.val) ^ 2 = _
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

/-- **Upper Gaussian heat kernel bound `(UG)`** for the `N`-dimensional Bessel heat kernel on
`(PosOrthant N, besselMeasure α)` for all `∀ j, -1 < α j`. -/
theorem exists_hasUpperGaussianBound_besselHeatKernel {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) :
    ∃ C₂ c₂ : ℝ, HasUpperGaussianBound (besselMeasure α) (besselHeatKernel α) C₂ c₂ := by
  obtain ⟨_, v₂, _, hv₂, hvol⟩ := besselMeasure_ball_volume_bounds hα
  have h1d : ∀ j : Fin N, ∃ C : ℝ, 0 < C ∧ ∀ t x y : ℝ, 0 < t → 0 < x → 0 < y →
      besselHeatKernel1D (α j) t x y ≤
        C * (Real.sqrt t * (y + Real.sqrt t) ^ (α j))⁻¹ * Real.exp (-(x - y) ^ 2 / (8 * t)) :=
    fun j ↦ exists_besselHeatKernel1D_upper_bound (hα j)
  choose Cj hCj hCj_bd using h1d
  let C₂ : ℝ := v₂ * ∏ j : Fin N, Cj j
  have hC₂ : 0 < C₂ := mul_pos hv₂ (Finset.prod_pos fun j _ ↦ hCj j)
  refine ⟨C₂, 8, hC₂, by norm_num, fun t ht x y ↦ ?_⟩
  have hnonneg : 0 ≤ besselHeatKernel α t x y := besselHeatKernel_nonneg hα ht x y
  rw [abs_of_nonneg hnonneg, besselHeatKernel_def]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hprod_le : ∏ j : Fin N, besselHeatKernel1D (α j) t (x.val j) (y.val j) ≤
      ∏ j : Fin N, (Cj j * (Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ *
        Real.exp (-(x.val j - y.val j) ^ 2 / (8 * t))) :=
    Finset.prod_le_prod₀ (fun j _ ↦ besselHeatKernel1D_nonneg (hα j) ht (x.prop j) (y.prop j))
      (fun j _ ↦ hCj_bd j t (x.val j) (y.val j) ht (x.prop j) (y.prop j))
  have hvol_pos : 0 < (besselMeasure α (Metric.ball y (Real.sqrt t))).toReal :=
    ENNReal.toReal_pos (besselMeasure_ball_pos hα y hs).ne' (besselMeasure_ball_ne_top hα y hs)
  have hvol_le := (hvol y hs).2
  have hinv_le : (∏ j : Fin N, Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ ≤
      v₂ * (besselMeasure α (Metric.ball y (Real.sqrt t))).toReal⁻¹ := by
    have hp_pos : 0 < ∏ j : Fin N, Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j) :=
      Finset.prod_pos fun j _ ↦ mul_pos hs (Real.rpow_pos_of_pos (by linarith [y.prop j]) _)
    rw [inv_le_iff_one_le_mul₀' hp_pos]
    have hmul := mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.mpr hvol_pos.le)
    rw [inv_mul_cancel₀ hvol_pos.ne'] at hmul
    linarith
  have hexp_prod : ∏ j : Fin N, Real.exp (-(x.val j - y.val j) ^ 2 / (8 * t)) =
      Real.exp (-(dist x y) ^ 2 / (8 * t)) := by
    rw [← Real.exp_sum, dist_sq_posOrthant, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  calc ∏ j : Fin N, besselHeatKernel1D (α j) t (x.val j) (y.val j)
      ≤ ∏ j : Fin N, (Cj j * (Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ *
          Real.exp (-(x.val j - y.val j) ^ 2 / (8 * t))) := hprod_le
    _ = (∏ j : Fin N, Cj j) *
          (∏ j : Fin N, Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (8 * t)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hexp_prod]
    _ ≤ (∏ j : Fin N, Cj j) * (v₂ * (besselMeasure α (Metric.ball y (Real.sqrt t))).toReal⁻¹) *
          Real.exp (-(dist x y) ^ 2 / (8 * t)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_le (Finset.prod_nonneg fun j _ ↦ (hCj j).le))
          (Real.exp_pos _).le
    _ = C₂ * (besselMeasure α (Metric.ball y (Real.sqrt t))).toReal⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (8 * t)) := by
        dsimp [C₂]; ring

/-- **Lower Gaussian heat kernel bound `(LG)`** for the `N`-dimensional Bessel heat kernel on
`(PosOrthant N, besselMeasure α)` for all `∀ j, -1 < α j`. -/
theorem exists_hasLowerGaussianBound_besselHeatKernel {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) :
    ∃ C₁ c₁ : ℝ, HasLowerGaussianBound (besselMeasure α) (besselHeatKernel α) C₁ c₁ := by
  obtain ⟨v₁, _, hv₁, _, hvol⟩ := besselMeasure_ball_volume_bounds hα
  have h1d : ∀ j : Fin N, ∃ c : ℝ, 0 < c ∧ ∀ t x y : ℝ, 0 < t → 0 < x → 0 < y →
      c * (Real.sqrt t * (y + Real.sqrt t) ^ (α j))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * t)) ≤
        besselHeatKernel1D (α j) t x y :=
    fun j ↦ exists_besselHeatKernel1D_lower_bound (hα j)
  choose cj hcj hcj_bd using h1d
  let C₁ : ℝ := v₁ * ∏ j : Fin N, cj j
  have hC₁ : 0 < C₁ := mul_pos hv₁ (Finset.prod_pos fun j _ ↦ hcj j)
  refine ⟨C₁, 2, hC₁, by norm_num, fun t ht x y ↦ ?_⟩
  rw [besselHeatKernel_def]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hprod_le : ∏ j : Fin N, (cj j * (Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ *
        Real.exp (-(x.val j - y.val j) ^ 2 / (2 * t))) ≤
      ∏ j : Fin N, besselHeatKernel1D (α j) t (x.val j) (y.val j) :=
    Finset.prod_le_prod₀ (fun j _ ↦ by
      have h1 : 0 < Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j) :=
        mul_pos hs (Real.rpow_pos_of_pos (by linarith [y.prop j]) _)
      exact mul_nonneg (mul_nonneg (hcj j).le (inv_nonneg.mpr h1.le)) (Real.exp_pos _).le)
      (fun j _ ↦ hcj_bd j t (x.val j) (y.val j) ht (x.prop j) (y.prop j))
  have hvol_pos : 0 < (besselMeasure α (Metric.ball y (Real.sqrt t))).toReal :=
    ENNReal.toReal_pos (besselMeasure_ball_pos hα y hs).ne' (besselMeasure_ball_ne_top hα y hs)
  have hvol_ge := (hvol y hs).1
  have hinv_ge : v₁ * (besselMeasure α (Metric.ball y (Real.sqrt t))).toReal⁻¹ ≤
      (∏ j : Fin N, Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ := by
    have hp_pos : 0 < ∏ j : Fin N, Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j) :=
      Finset.prod_pos fun j _ ↦ mul_pos hs (Real.rpow_pos_of_pos (by linarith [y.prop j]) _)
    rw [le_inv_comm₀ (by positivity) hp_pos, mul_inv, inv_inv]
    have hmul := mul_le_mul_of_nonneg_left hvol_ge (inv_nonneg.mpr hv₁.le)
    rw [← mul_assoc, inv_mul_cancel₀ hv₁.ne', one_mul] at hmul
    exact hmul
  have hexp_prod : ∏ j : Fin N, Real.exp (-(x.val j - y.val j) ^ 2 / (2 * t)) =
      Real.exp (-(dist x y) ^ 2 / (2 * t)) := by
    rw [← Real.exp_sum, dist_sq_posOrthant, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  have hprod_eq : ∏ j : Fin N, (cj j * (Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ *
        Real.exp (-(x.val j - y.val j) ^ 2 / (2 * t))) =
      (∏ j : Fin N, cj j) *
        (∏ j : Fin N, Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ *
        Real.exp (-(dist x y) ^ 2 / (2 * t)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hexp_prod]
  calc C₁ * (besselMeasure α (Metric.ball y (Real.sqrt t))).toReal⁻¹ *
        Real.exp (-(dist x y) ^ 2 / (2 * t))
      = (∏ j : Fin N, cj j) * (v₁ * (besselMeasure α (Metric.ball y (Real.sqrt t))).toReal⁻¹) *
          Real.exp (-(dist x y) ^ 2 / (2 * t)) := by dsimp [C₁]; ring
    _ ≤ (∏ j : Fin N, cj j) *
          (∏ j : Fin N, Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ *
          Real.exp (-(dist x y) ^ 2 / (2 * t)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinv_ge (Finset.prod_nonneg fun j _ ↦ (hcj j).le))
          (Real.exp_pos _).le
    _ = ∏ j : Fin N, (cj j * (Real.sqrt t * (y.val j + Real.sqrt t) ^ (α j))⁻¹ *
          Real.exp (-(x.val j - y.val j) ^ 2 / (2 * t))) := hprod_eq.symm
    _ ≤ ∏ j : Fin N, besselHeatKernel1D (α j) t (x.val j) (y.val j) := hprod_le

/-! ### 4. Hankel Representation of the Heat Kernel and Chapman–Kolmogorov -/

private lemma integrable_exp_neg_mul_sq_mul_exp {α a b : ℝ} (hα : -1 < α) (ha : 0 < a) :
    Integrable (fun ξ : PosHalfLine ↦ Real.exp (-a * ξ.val ^ 2) * Real.exp (b * ξ.val))
      (besselMeasure1DSub α) := by
  have hm : Measurable (fun ξ : ℝ ↦ Real.exp (-a * ξ ^ 2) * Real.exp (b * ξ)) := by fun_prop
  refine ⟨(hm.comp continuous_subtype_val.measurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_besselMeasure1DSub_eq_setLIntegral α hm.eNorm]
  have hint : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-(a / 2) * ξ ^ 2) * ξ ^ α)
      (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ ↦ ξ ^ α * Real.exp (-(a / 2) * ξ ^ 2))
        (Set.Ioi 0) volume := by
      have ha2 : 0 < a / 2 := half_pos ha
      have hpos : ∫⁻ ξ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ξ ^ α * Real.exp (-(a / 2) * ξ ^ 2)) < ∞ := by
        have hsubst := lintegral_gammaMeasure_sq_subst (r := (α + 1) / 2) (rate := a / 2)
          (by linarith) ha2 (g := fun _ ↦ (1 : ℝ≥0∞))
        have hfin : ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(ProbabilityTheory.gammaMeasure
            ((α + 1) / 2) (a / 2)) < ∞ := by
          have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((α + 1) / 2) (a / 2)) :=
            ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by linarith) ha2
          simp
        rw [hsubst] at hfin
        have hconst : 0 < 2 * ((a / 2) ^ ((α + 1) / 2) / Real.Gamma ((α + 1) / 2)) := by
          have := Real.Gamma_pos_of_pos (show 0 < (α + 1) / 2 by linarith)
          positivity
        have heq : ∫⁻ ξ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (ξ ^ α * Real.exp (-(a / 2) * ξ ^ 2)) =
            (ENNReal.ofReal (2 * ((a / 2) ^ ((α + 1) / 2) / Real.Gamma ((α + 1) / 2))))⁻¹ *
              ∫⁻ ξ in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (2 * ((a / 2) ^ ((α + 1) / 2) / Real.Gamma ((α + 1) / 2))) *
                  (ENNReal.ofReal (ξ ^ α * Real.exp (-(a / 2) * ξ ^ 2)) * 1) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hconst).ne' ENNReal.ofReal_ne_top,
            one_mul]
          refine setLIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ by rw [mul_one]
        rw [heq]
        refine ENNReal.mul_lt_top
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hconst).ne').lt_top ?_
        have hcongr : ∫⁻ ξ in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (2 * ((a / 2) ^ ((α + 1) / 2) / Real.Gamma ((α + 1) / 2))) *
                (ENNReal.ofReal (ξ ^ α * Real.exp (-(a / 2) * ξ ^ 2)) * 1) =
            ∫⁻ ξ in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (2 * ((a / 2) ^ ((α + 1) / 2) / Real.Gamma ((α + 1) / 2)) *
                ξ ^ α * Real.exp (-(a / 2) * ξ ^ 2)) * 1 := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
          rw [mul_one, mul_one, ← ENNReal.ofReal_mul hconst.le]; congr 1; ring
        rw [hcongr]
        simpa [show 2 * ((α + 1) / 2) - 1 = α by ring, neg_mul] using hfin
      have hm1 : Measurable fun ξ : ℝ ↦ ξ ^ α * Real.exp (-(a / 2) * ξ ^ 2) := by fun_prop
      refine ⟨hm1.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine (setLIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_).trans_lt hpos
      have hξ0 : 0 < ξ := mem_Ioi.mp hξ
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_pos (mul_pos (Real.rpow_pos_of_pos hξ0 _) (Real.exp_pos _))]
    exact h1.congr_fun (fun ξ _ ↦ by ring) measurableSet_Ioi
  have hle : ∀ ξ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (ξ ^ α) *
        ‖Real.exp (-a * ξ ^ 2) * Real.exp (b * ξ)‖ₑ ≤
      ENNReal.ofReal (Real.exp (b ^ 2 / (2 * a))) *
        ‖Real.exp (-(a / 2) * ξ ^ 2) * ξ ^ α‖ₑ := by
    intro ξ hξ
    have hξ0 : 0 < ξ := mem_Ioi.mp hξ
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
      abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hξ0 _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hξ0.le _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : Real.exp (-a * ξ ^ 2) * Real.exp (b * ξ) ≤
        Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * ξ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : 0 ≤ (a * ξ - b) ^ 2 / (2 * a) := by positivity
      have halg : -((a * ξ - b) ^ 2 / (2 * a)) + b ^ 2 / (2 * a) - (a / 2) * ξ ^ 2 =
          -a * ξ ^ 2 + b * ξ := by field_simp [ha.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hξ0.le α)
    linarith
  calc ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ξ ^ α) *
          ‖Real.exp (-a * ξ ^ 2) * Real.exp (b * ξ)‖ₑ
      ≤ ∫⁻ ξ in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (b ^ 2 / (2 * a))) *
          ‖Real.exp (-(a / 2) * ξ ^ 2) * ξ ^ α‖ₑ :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hle)
    _ = ENNReal.ofReal (Real.exp (b ^ 2 / (2 * a))) *
          ∫⁻ ξ in Set.Ioi (0 : ℝ), ‖Real.exp (-(a / 2) * ξ ^ 2) * ξ ^ α‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.2

/-- For `-1 < α`, `t > 0`, and `x ≥ 0`, `ξ ↦ exp (-t * ξ^2) * hankelKernel1D α (x * ξ)` lies in
`L²(besselMeasure1DSub α)`. -/
theorem memLp_exp_neg_mul_sq_mul_hankelKernel1D {α t x : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hx : 0 ≤ x) :
    MemLp (fun ξ : PosHalfLine ↦
        ((Real.exp (-t * ξ.val ^ 2) * hankelKernel1D α (x * ξ.val) : ℝ) : ℂ))
      2 (besselMeasure1DSub α) := by
  have hm : Measurable (fun ξ : PosHalfLine ↦
      ((Real.exp (-t * ξ.val ^ 2) * hankelKernel1D α (x * ξ.val) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_subtype_val.measurable.pow_const 2))).mul
      ((measurable_hankelKernel1D α).comp
        (measurable_const.mul continuous_subtype_val.measurable)))
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  set r : ℝ := (α + 1) / 2
  set Ck : ℝ := (2 : ℝ) ^ (-((α - 1) / 2)) / Real.Gamma r
  have hCk : 0 ≤ Ck := div_nonneg (Real.rpow_nonneg two_pos.le _)
    (Real.Gamma_pos_of_pos (by dsimp [r]; linarith)).le
  set δ : ℝ := Real.sqrt (min r 1)
  have hdom := (integrable_exp_neg_mul_sq_mul_exp (a := 2 * t) (b := 2 * (x / δ)) hα
    (mul_pos two_pos ht)).const_mul (Ck ^ 2)
  refine hdom.mono' (hm.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun ξ ↦ ?_)
  have hξ0 : 0 ≤ ξ.val := (mem_Ioi.mp ξ.prop).le
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), mul_pow]
  have hbd := abs_hankelKernel1D_le_exp hα (mul_nonneg hx hξ0)
  have hbd2 : |hankelKernel1D α (x * ξ.val)| ^ 2 ≤ Ck ^ 2 * Real.exp (2 * (x / δ) * ξ.val) := by
    calc |hankelKernel1D α (x * ξ.val)| ^ 2
        ≤ (Ck * Real.exp (x * ξ.val / δ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hbd 2
      _ = Ck ^ 2 * Real.exp (2 * (x / δ) * ξ.val) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hexp2 : Real.exp (-t * ξ.val ^ 2) ^ 2 = Real.exp (-(2 * t) * ξ.val ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp2]
  calc Real.exp (-(2 * t) * ξ.val ^ 2) * |hankelKernel1D α (x * ξ.val)| ^ 2
      ≤ Real.exp (-(2 * t) * ξ.val ^ 2) * (Ck ^ 2 * Real.exp (2 * (x / δ) * ξ.val)) :=
        mul_le_mul_of_nonneg_left hbd2 (Real.exp_pos _).le
    _ = Ck ^ 2 * (Real.exp (-(2 * t) * ξ.val ^ 2) * Real.exp (2 * (x / δ) * ξ.val)) := by ring

/-- The 1D unitary Hankel transform of `ξ ↦ exp (-t * ξ^2) * hankelKernel1D α (x * ξ)` is a.e.
equal to the 1D Bessel heat kernel `w ↦ besselHeatKernel1D α t x w`. -/
theorem hankelTransform1D_exp_mul_hankelKernel1D {α t x : ℝ} (hα : -1 < α) (ht : 0 < t)
    (hx : 0 < x) :
    ⇑(hankelTransform1D α hα ((memLp_exp_neg_mul_sq_mul_hankelKernel1D hα ht hx.le).toLp _))
      =ᵐ[besselMeasure1DSub α] fun w : PosHalfLine ↦ (besselHeatKernel1D α t x w.val : ℂ) := by
  let f : PosHalfLine → ℂ := fun ξ ↦
    ((Real.exp (-t * ξ.val ^ 2) * hankelKernel1D α (x * ξ.val) : ℝ) : ℂ)
  have hf_mem := memLp_exp_neg_mul_sq_mul_hankelKernel1D hα ht hx.le
  have hf_m : Measurable f :=
    Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_subtype_val.measurable.pow_const 2))).mul
      ((measurable_hankelKernel1D α).comp
        (measurable_const.mul continuous_subtype_val.measurable)))
  set r : ℝ := (α + 1) / 2
  set Ck : ℝ := (2 : ℝ) ^ (-((α - 1) / 2)) / Real.Gamma r
  have hCk : 0 ≤ Ck := div_nonneg (Real.rpow_nonneg two_pos.le _)
    (Real.Gamma_pos_of_pos (by dsimp [r]; linarith)).le
  set δ : ℝ := Real.sqrt (min r 1)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (lt_min (by dsimp [r]; linarith) zero_lt_one)
  let fₙ : ℕ → PosHalfLine → ℂ := fun n ξ ↦ if ξ.val ≤ (n : ℝ) then f ξ else 0
  have hfₙ_m (n : ℕ) : Measurable (fₙ n) :=
    Measurable.ite (measurableSet_le continuous_subtype_val.measurable measurable_const)
      hf_m measurable_const
  have hfₙ_mem (n : ℕ) : MemLp (fₙ n) 2 (besselMeasure1DSub α) := by
    refine hf_mem.mono (hfₙ_m n).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    dsimp [fₙ]; split_ifs
    · exact le_rfl
    · simp
  have hfₙ_int (n : ℕ) : Integrable (fₙ n) (besselMeasure1DSub α) := by
    have hdom := (integrable_exp_neg_mul_sq_mul_exp (a := t) (b := x / δ) hα ht).const_mul Ck
    refine hdom.mono' (hfₙ_m n).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have hξ0 : 0 ≤ ξ.val := (mem_Ioi.mp ξ.prop).le
    dsimp [fₙ]; split_ifs
    · dsimp [f]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hbd := abs_hankelKernel1D_le_exp hα (mul_nonneg hx.le hξ0)
      calc Real.exp (-t * ξ.val ^ 2) * |hankelKernel1D α (x * ξ.val)|
          ≤ Real.exp (-t * ξ.val ^ 2) * (Ck * Real.exp (x * ξ.val / δ)) :=
            mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
        _ = Ck * (Real.exp (-t * ξ.val ^ 2) * Real.exp (x / δ * ξ.val)) := by
            rw [mul_div_right_comm]; ring
    · rw [norm_zero]; positivity
  have hL2_tendsto : Tendsto (fun n : ℕ ↦ (hfₙ_mem n).toLp (fₙ n)) atTop (𝓝 (hf_mem.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq (n : ℕ) : ‖(hfₙ_mem n).toLp (fₙ n) - hf_mem.toLp f‖ ^ 2 =
        ∫ ξ : PosHalfLine, ‖fₙ n ξ - f ξ‖ ^ 2 ∂(besselMeasure1DSub α) := by
      have hsub : ⇑((hfₙ_mem n).toLp (fₙ n) - hf_mem.toLp f) =ᵐ[besselMeasure1DSub α]
          fun ξ ↦ fₙ n ξ - f ξ := by
        filter_upwards [Lp.coeFn_sub ((hfₙ_mem n).toLp (fₙ n)) (hf_mem.toLp f),
          (hfₙ_mem n).coeFn_toLp, hf_mem.coeFn_toLp] with ξ h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hre : ‖(hfₙ_mem n).toLp (fₙ n) - hf_mem.toLp f‖ ^ 2 =
          (⟪(hfₙ_mem n).toLp (fₙ n) - hf_mem.toLp f,
            (hfₙ_mem n).toLp (fₙ n) - hf_mem.toLp f⟫).re := by
        rw [inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
      rw [hre, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae (hsub.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, inner_self_eq_norm_sq_to_K, RCLike.re_eq_complex_re]
      simp [sq, Complex.mul_re]
    have hsq_tendsto : Tendsto (fun n : ℕ ↦ ‖(hfₙ_mem n).toLp (fₙ n) - hf_mem.toLp f‖ ^ 2)
        atTop (𝓝 0) := by
      simp_rw [hnorm_sq]
      have hdom := (memLp_two_iff_integrable_sq_norm hf_mem.aestronglyMeasurable).mp hf_mem
      have hlim : Tendsto (fun n : ℕ ↦ ∫ ξ : PosHalfLine, ‖fₙ n ξ - f ξ‖ ^ 2
            ∂(besselMeasure1DSub α))
          atTop (𝓝 (∫ _ : PosHalfLine, (0 : ℝ) ∂(besselMeasure1DSub α))) := by
        refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖f ξ‖ ^ 2)
          (fun n ↦ ((hfₙ_m n).aestronglyMeasurable.sub hf_mem.aestronglyMeasurable).norm.pow 2)
          hdom (fun n ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp [fₙ]; split_ifs
          · simp
          · simp
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ξ.val)] with n hn
          have hle : ξ.val ≤ (n : ℝ) := (Nat.le_ceil ξ.val).trans (Nat.cast_le.mpr hn)
          simp [fₙ, hle]
      simpa using hlim
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hH_tendsto : Tendsto (fun n : ℕ ↦ hankelTransform1D α hα ((hfₙ_mem n).toLp (fₙ n)))
      atTop (𝓝 (hankelTransform1D α hα (hf_mem.toLp f))) :=
    (hankelTransform1D α hα).continuous.tendsto _ |>.comp hL2_tendsto
  have hH_eq (n : ℕ) : ⇑(hankelTransform1D α hα ((hfₙ_mem n).toLp (fₙ n))) =ᵐ[besselMeasure1DSub α]
      fun w : PosHalfLine ↦ ∫ ξ : PosHalfLine, fₙ n ξ * (hankelKernel1D α (ξ.val * w.val) : ℂ)
        ∂(besselMeasure1DSub α) := by
    have h1 := hankelTransform1D_eq_hankelIntegral1D_of_boundedSupport hα ((hfₙ_mem n).toLp (fₙ n))
      ((hfₙ_int n).congr (hfₙ_mem n).coeFn_toLp.symm) (R := (n : ℝ)) (by
        filter_upwards [(hfₙ_mem n).coeFn_toLp] with ξ hξ hgt
        rw [hξ]; dsimp [fₙ]; rw [ite_eq_right (not_le.mpr hgt)])
    filter_upwards [h1] with w hw
    rw [hw]
    have hcongr : ∫ ξ : PosHalfLine, ((hfₙ_mem n).toLp (fₙ n)) ξ *
          (hankelKernel1D α (ξ.val * w.val) : ℂ) ∂(besselMeasure1DSub α) =
        ∫ ξ : PosHalfLine, fₙ n ξ * (hankelKernel1D α (ξ.val * w.val) : ℂ)
          ∂(besselMeasure1DSub α) :=
      integral_congr_ae ((hfₙ_mem n).coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    rw [← hcongr]
    let hex : ℝ → ℂ := fun ξ ↦ if hξ : 0 < ξ then ((hfₙ_mem n).toLp (fₙ n)) ⟨ξ, hξ⟩ else 0
    have heq1 : (fun ξ : PosHalfLine ↦ ((hfₙ_mem n).toLp (fₙ n)) ξ *
          (hankelKernel1D α (ξ.val * w.val) : ℂ)) =
        fun ξ : PosHalfLine ↦ hex ξ.val * (hankelKernel1D α (ξ.val * w.val) : ℂ) := by
      ext ξ; simp [hex, dite_eq_left (mem_Ioi.mp ξ.prop)]
    have heq2 : (fun ξ : ℝ ↦ (ξ ^ α) • (hex ξ * (hankelKernel1D α (ξ * w.val) : ℂ))) =
        fun ξ : ℝ ↦ hex ξ * (hankelKernel1D α (ξ * w.val) : ℂ) * ((ξ ^ α : ℝ) : ℂ) := by
      ext ξ; rw [Complex.real_smul]; ring
    rw [heq1, integral_besselMeasure1DSub_eq_setIntegral α
      (fun ξ ↦ hex ξ * (hankelKernel1D α (ξ * w.val) : ℂ)), heq2, ← hankelIntegral1D_def]
  have hpt_tendsto (w : PosHalfLine) :
      Tendsto (fun n : ℕ ↦ ∫ ξ : PosHalfLine, fₙ n ξ * (hankelKernel1D α (ξ.val * w.val) : ℂ)
          ∂(besselMeasure1DSub α))
        atTop (𝓝 (besselHeatKernel1D α t x w.val : ℂ)) := by
    have hw0 : 0 < w.val := mem_Ioi.mp w.prop
    have hdom := (integrable_exp_neg_mul_sq_mul_exp (a := t) (b := (x + w.val) / δ) hα ht).const_mul
      (Ck ^ 2)
    have hlim : Tendsto (fun n : ℕ ↦ ∫ ξ : PosHalfLine,
          fₙ n ξ * (hankelKernel1D α (ξ.val * w.val) : ℂ) ∂(besselMeasure1DSub α))
        atTop (𝓝 (∫ ξ : PosHalfLine,
          f ξ * (hankelKernel1D α (ξ.val * w.val) : ℂ) ∂(besselMeasure1DSub α))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ξ ↦ Ck ^ 2 * (Real.exp (-t * ξ.val ^ 2) * Real.exp ((x + w.val) / δ * ξ.val)))
        (fun n ↦ (hfₙ_m n).aestronglyMeasurable.mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_hankelKernel1D α).comp
            (continuous_subtype_val.measurable.mul_const w.val))).aestronglyMeasurable)
        hdom (fun n ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_)
      · have hξ0 : 0 ≤ ξ.val := (mem_Ioi.mp ξ.prop).le
        dsimp [fₙ]; split_ifs
        · dsimp [f]
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          have hb1 := abs_hankelKernel1D_le_exp hα (mul_nonneg hx.le hξ0)
          have hb2 := abs_hankelKernel1D_le_exp hα (mul_nonneg hξ0 hw0.le)
          calc Real.exp (-t * ξ.val ^ 2) * |hankelKernel1D α (x * ξ.val)| *
                |hankelKernel1D α (ξ.val * w.val)|
              ≤ Real.exp (-t * ξ.val ^ 2) * (Ck * Real.exp (x * ξ.val / δ)) *
                  (Ck * Real.exp (ξ.val * w.val / δ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hb1 (Real.exp_pos _).le) hb2
                  (abs_nonneg _) (by positivity)
            _ = Ck ^ 2 * (Real.exp (-t * ξ.val ^ 2) * Real.exp ((x + w.val) / δ * ξ.val)) := by
                have he : Real.exp (x * ξ.val / δ) * Real.exp (ξ.val * w.val / δ) =
                    Real.exp ((x + w.val) / δ * ξ.val) := by
                  rw [← Real.exp_add]; congr 1; ring
                linear_combination Ck ^ 2 * Real.exp (-t * ξ.val ^ 2) * he
        · rw [zero_mul, norm_zero]; positivity
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ξ.val)] with n hn
        have hle : ξ.val ≤ (n : ℝ) := (Nat.le_ceil ξ.val).trans (Nat.cast_le.mpr hn)
        simp [fₙ, hle]
    have hweber : ∫ ξ : PosHalfLine, f ξ * (hankelKernel1D α (ξ.val * w.val) : ℂ)
          ∂(besselMeasure1DSub α) = (besselHeatKernel1D α t x w.val : ℂ) := by
      have hreal : (fun ξ : PosHalfLine ↦ f ξ * (hankelKernel1D α (ξ.val * w.val) : ℂ)) =
          fun ξ : PosHalfLine ↦ ((Real.exp (-t * ξ.val ^ 2) * hankelKernel1D α (x * ξ.val) *
            hankelKernel1D α (w.val * ξ.val) : ℝ) : ℂ) := by
        ext ξ; dsimp [f]; rw [mul_comm ξ.val w.val]; push_cast; ring
      rw [hreal, integral_complex_ofReal, integral_besselMeasure1DSub_eq_setIntegral α
        (fun ξ ↦ Real.exp (-t * ξ ^ 2) * hankelKernel1D α (x * ξ) *
          hankelKernel1D α (w.val * ξ))]
      have hcomm : (fun ξ : ℝ ↦ (ξ ^ α) • (Real.exp (-t * ξ ^ 2) * hankelKernel1D α (x * ξ) *
            hankelKernel1D α (w.val * ξ))) =
          fun ξ : ℝ ↦ Real.exp (-t * ξ ^ 2) * hankelKernel1D α (x * ξ) *
            hankelKernel1D α (w.val * ξ) * ξ ^ α := by
        ext ξ; rw [smul_eq_mul]; ring
      rw [hcomm, integral_exp_neg_mul_sq_mul_hankelKernel1D_mul hα ht hx hw0]
    rwa [hweber] at hlim
  have hsub : TendstoInMeasure (besselMeasure1DSub α)
      (fun n : ℕ ↦ ⇑(hankelTransform1D α hα ((hfₙ_mem n).toLp (fₙ n))))
      atTop ⇑(hankelTransform1D α hα (hf_mem.toLp f)) :=
    tendstoInMeasure_of_tendsto_Lp hH_tendsto
  obtain ⟨ns, hns_mono, hns_ae⟩ := hsub.exists_seq_tendsto_ae
  filter_upwards [hns_ae, ae_all_iff.mpr hH_eq] with w hw hall
  have hw' : Tendsto (fun k ↦ ∫ ξ : PosHalfLine,
        fₙ (ns k) ξ * (hankelKernel1D α (ξ.val * w.val) : ℂ) ∂(besselMeasure1DSub α))
      atTop (𝓝 ((hankelTransform1D α hα (hf_mem.toLp f)) w)) :=
    hw.congr fun k ↦ hall (ns k)
  exact tendsto_nhds_unique hw' ((hpt_tendsto w).comp hns_mono.tendsto_atTop)

/-- **Pointwise 1D Chapman–Kolmogorov identity** for the 1D Bessel heat kernel:
for `-1 < α` and `s, t, x, y > 0`, `besselHeatKernel1D α (s + t) x y` equals the Bessel-weighted
integral of `besselHeatKernel1D α s x w * besselHeatKernel1D α t w y`. -/
theorem besselHeatKernel1D_add {α s t x y : ℝ} (hα : -1 < α) (hs : 0 < s) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) :
    besselHeatKernel1D α (s + t) x y =
      ∫ w : PosHalfLine, besselHeatKernel1D α s x w.val * besselHeatKernel1D α t w.val y
        ∂(besselMeasure1DSub α) := by
  let gs : PosHalfLine → ℂ := fun ξ ↦
    ((Real.exp (-s * ξ.val ^ 2) * hankelKernel1D α (x * ξ.val) : ℝ) : ℂ)
  let gt : PosHalfLine → ℂ := fun ξ ↦
    ((Real.exp (-t * ξ.val ^ 2) * hankelKernel1D α (y * ξ.val) : ℝ) : ℂ)
  have hgs_mem := memLp_exp_neg_mul_sq_mul_hankelKernel1D hα hs hx.le
  have hgt_mem := memLp_exp_neg_mul_sq_mul_hankelKernel1D hα ht hy.le
  have hplan := (hankelTransform1D α hα).inner_map_map (hgs_mem.toLp gs) (hgt_mem.toLp gt)
  rw [L2.inner_def, L2.inner_def] at hplan
  have hlhs : ∫ w : PosHalfLine,
        ⟪(hankelTransform1D α hα (hgs_mem.toLp gs)) w,
          (hankelTransform1D α hα (hgt_mem.toLp gt)) w⟫ ∂(besselMeasure1DSub α) =
      ((∫ w : PosHalfLine, besselHeatKernel1D α s x w.val * besselHeatKernel1D α t w.val y
          ∂(besselMeasure1DSub α) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hankelTransform1D_exp_mul_hankelKernel1D hα hs hx,
      hankelTransform1D_exp_mul_hankelKernel1D hα ht hy] with w h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, besselHeatKernel1D_comm α t y w.val]
    push_cast; ring
  have hrhs : ∫ ξ : PosHalfLine, ⟪(hgs_mem.toLp gs) ξ, (hgt_mem.toLp gt) ξ⟫
        ∂(besselMeasure1DSub α) = (besselHeatKernel1D α (s + t) x y : ℂ) := by
    have hcongr : ∫ ξ : PosHalfLine, ⟪(hgs_mem.toLp gs) ξ, (hgt_mem.toLp gt) ξ⟫
          ∂(besselMeasure1DSub α) =
        ((∫ ξ : PosHalfLine, Real.exp (-(s + t) * ξ.val ^ 2) *
            hankelKernel1D α (x * ξ.val) * hankelKernel1D α (y * ξ.val)
            ∂(besselMeasure1DSub α) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hgs_mem.coeFn_toLp, hgt_mem.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hexp : Real.exp (-t * ξ.val ^ 2) * Real.exp (-s * ξ.val ^ 2) =
          Real.exp (-(s + t) * ξ.val ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination hankelKernel1D α (x * ξ.val) * hankelKernel1D α (y * ξ.val) * hexp
    rw [hcongr]
    congr 1
    rw [integral_besselMeasure1DSub_eq_setIntegral α (fun ξ ↦ Real.exp (-(s + t) * ξ ^ 2) *
      hankelKernel1D α (x * ξ) * hankelKernel1D α (y * ξ))]
    have hre : (fun ξ : ℝ ↦ (ξ ^ α) • (Real.exp (-(s + t) * ξ ^ 2) *
        hankelKernel1D α (x * ξ) * hankelKernel1D α (y * ξ))) =
        fun ξ : ℝ ↦ Real.exp (-(s + t) * ξ ^ 2) *
          hankelKernel1D α (x * ξ) * hankelKernel1D α (y * ξ) * ξ ^ α := by
      ext ξ; rw [smul_eq_mul]; ring
    rw [hre, integral_exp_neg_mul_sq_mul_hankelKernel1D_mul hα (add_pos hs ht) hx hy]
  rw [hlhs, hrhs] at hplan
  exact Complex.ofReal_injective hplan.symm

/-- **Pointwise `N`-dimensional Chapman–Kolmogorov identity** for `besselHeatKernel α`:
for all `∀ j, -1 < α j`, `s > 0`, `t > 0`, and `x, y : PosOrthant N`,
`besselHeatKernel α (s + t) x y = ∫ w, besselHeatKernel α s x w * besselHeatKernel α t w y`. -/
theorem besselHeatKernel_add {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : PosOrthant N) :
    besselHeatKernel α (s + t) x y =
      ∫ w : PosOrthant N, besselHeatKernel α s x w * besselHeatKernel α t w y
        ∂(besselMeasure α) := by
  have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  let e := posOrthantMeasurableEquiv N
  have hmp : MeasurePreserving e (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j))
      (besselMeasure α) := ⟨e.measurable, by rw [besselMeasure_def]⟩
  rw [← hmp.integral_comp' (g := fun w : PosOrthant N ↦
    besselHeatKernel α s x w * besselHeatKernel α t w y)]
  have hprod : (fun u : Fin N → PosHalfLine ↦
        besselHeatKernel α s x (e u) * besselHeatKernel α t (e u) y) =
      fun u : Fin N → PosHalfLine ↦
        ∏ j : Fin N, (besselHeatKernel1D (α j) s (x.val j) (u j).val *
          besselHeatKernel1D (α j) t (u j).val (y.val j)) := by
    ext u
    rw [besselHeatKernel_def, besselHeatKernel_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [e, posOrthantMeasurableEquiv_apply_val]
  rw [hprod, integral_fintype_prod_eq_prod
    (f := fun (j : Fin N) (w : PosHalfLine) ↦
      besselHeatKernel1D (α j) s (x.val j) w.val * besselHeatKernel1D (α j) t w.val (y.val j)),
    besselHeatKernel_def]
  exact Finset.prod_congr rfl fun j _ ↦
    besselHeatKernel1D_add (hα j) hs ht (x.prop j) (y.prop j)

private lemma integrable_besselHeatKernel1D_mul {α s t x y : ℝ} (hα : -1 < α)
    (hs : 0 < s) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    Integrable
      (fun w : PosHalfLine ↦ besselHeatKernel1D α s x w.val * besselHeatKernel1D α t w.val y)
      (besselMeasure1DSub α) := by
  let gs : PosHalfLine → ℂ := fun ξ ↦
    ((Real.exp (-s * ξ.val ^ 2) * hankelKernel1D α (x * ξ.val) : ℝ) : ℂ)
  let gt : PosHalfLine → ℂ := fun ξ ↦
    ((Real.exp (-t * ξ.val ^ 2) * hankelKernel1D α (y * ξ.val) : ℝ) : ℂ)
  have hgs_mem := memLp_exp_neg_mul_sq_mul_hankelKernel1D hα hs hx.le
  have hgt_mem := memLp_exp_neg_mul_sq_mul_hankelKernel1D hα ht hy.le
  have hmul : Integrable
      (fun w : PosHalfLine ↦
        (hankelTransform1D α hα (hgs_mem.toLp gs)) w *
          (hankelTransform1D α hα (hgt_mem.toLp gt)) w)
      (besselMeasure1DSub α) :=
    (Lp.memLp (hankelTransform1D α hα (hgs_mem.toLp gs))).integrable_mul
      (Lp.memLp (hankelTransform1D α hα (hgt_mem.toLp gt)))
  have hae : (fun w : PosHalfLine ↦
        (hankelTransform1D α hα (hgs_mem.toLp gs)) w *
          (hankelTransform1D α hα (hgt_mem.toLp gt)) w) =ᵐ[besselMeasure1DSub α]
      fun w : PosHalfLine ↦
        ((besselHeatKernel1D α s x w.val * besselHeatKernel1D α t w.val y : ℝ) : ℂ) := by
    filter_upwards [hankelTransform1D_exp_mul_hankelKernel1D hα hs hx,
      hankelTransform1D_exp_mul_hankelKernel1D hα ht hy] with w h1 h2
    rw [h1, h2, besselHeatKernel1D_comm α t y w.val, Complex.ofReal_mul]
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using (hmul.congr hae).re

private lemma integrable_besselHeatKernel_mul {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : PosOrthant N) :
    Integrable (fun w : PosOrthant N ↦ besselHeatKernel α s x w * besselHeatKernel α t w y)
      (besselMeasure α) := by
  have : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  let e := posOrthantMeasurableEquiv N
  have hmp : MeasurePreserving e (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j))
      (besselMeasure α) := ⟨e.measurable, by rw [besselMeasure_def]⟩
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have hprod : (fun w : PosOrthant N ↦ besselHeatKernel α s x w * besselHeatKernel α t w y) ∘
        ⇑e =
      fun u : Fin N → PosHalfLine ↦
        ∏ j : Fin N, (besselHeatKernel1D (α j) s (x.val j) (u j).val *
          besselHeatKernel1D (α j) t (u j).val (y.val j)) := by
    ext u
    dsimp [Function.comp_def]
    rw [besselHeatKernel_def, besselHeatKernel_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [e, posOrthantMeasurableEquiv_apply_val]
  rw [hprod]
  exact Integrable.fintype_prod fun j ↦
    integrable_besselHeatKernel1D_mul (hα j) hs ht (x.prop j) (y.prop j)

/-- `besselHeatKernel α` satisfies `PaperLib.MeasureTheory.HasChapmanKolmogorov` with respect to
`besselMeasure α`. -/
theorem hasChapmanKolmogorov_besselHeatKernel {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    HasChapmanKolmogorov (besselMeasure α) (besselHeatKernel α) :=
  fun _ hs _ ht y ↦
    ⟨Filter.Eventually.of_forall fun x ↦ integrable_besselHeatKernel_mul hα hs ht x y,
      Filter.Eventually.of_forall fun x ↦ besselHeatKernel_add hα hs ht x y⟩

end MeasureTheory
