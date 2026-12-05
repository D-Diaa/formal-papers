/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PLaplaceDiv
public import PaperLib.Geometry.Riemannian.SaloffCoste

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Local Integral Sobolev Inequality for the Linearized `p`-Laplacian

This module establishes, under standard Lean axioms, the explicit ellipticity, Saloff-Coste
Sobolev, and Moser iteration constants together with the unified local integral Sobolev
inequality on complete boundaryless smooth Riemannian `n`-manifolds (`n ≥ 2`) with Ricci curvature
bounded below by `-(n - 1) κ g` (`κ ≥ 0`). Given a `C¹` function `w` on a geodesic ball `B(o, R)`
satisfying the differential `p`-Bochner inequality
`β f² - (n - 1) κ f - (C₁ / 2) ‖∇f‖ f^(1/2) ≤ f^(2 - α₀ - p/2) / (2α₀) * ℒ_w(f^α₀)` on the
nondegenerate locus `{x ∈ B(o, R) | 0 < ‖∇w x‖²}` (`f = ‖∇w‖²`, `p > 1`, `α₀ > 3 / 2`, `β > 0`,
`C₁ ≥ 0`), testing against truncated power-cutoff multipliers `(max(f - ε, 0))^t η²`, absorbing
lower-order gradient terms via weighted Young inequalities, applying Saloff-Coste's local `L²`
Sobolev inequality on `B(o, R)`, and passing to the limit `ε → 0⁺` yields the integral energy and
Sobolev gain estimate `Manifold.plaplace_moser_integral_ineq`.

## Main declarations

* `Manifold.plaplaceEllipticity`, `Manifold.moserSobolevC3`, `Manifold.moserSobolevC4`,
  `Manifold.moserSobolevC5`, `Manifold.moserT0Coeff`, `Manifold.moserT0`,
  `Manifold.moserInitExp`, `Manifold.moserLpConst`, `Manifold.moserLinfConst`: explicit
  ellipticity, Sobolev absorption, threshold-exponent, and Moser iteration constants.
* `Manifold.plaplace_moser_integral_ineq`: unified local integral Sobolev inequality for
  `p`-Bochner subsolutions on geodesic balls.
* `Manifold.plaplace_moser_integral_ineq_euclideanSpace_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. Ellipticity, Sobolev, and Moser Iteration Constants -/

section Constants

/-- Uniform ellipticity constant `min 1 (p - 1)` of the linearized `p`-Laplace tensor. -/
def plaplaceEllipticity (p : ℝ) : ℝ := min 1 (p - 1)

theorem plaplaceEllipticity_def (p : ℝ) : plaplaceEllipticity p = min 1 (p - 1) := by rfl

@[simp, grind =] theorem plaplaceEllipticity_two : plaplaceEllipticity 2 = 1 := by
  rw [plaplaceEllipticity_def]; norm_num

theorem plaplaceEllipticity_pos {p : ℝ} (hp : 1 < p) : 0 < plaplaceEllipticity p :=
  lt_min zero_lt_one (sub_pos.mpr hp)

theorem plaplaceEllipticity_le_one (p : ℝ) : plaplaceEllipticity p ≤ 1 := min_le_left _ _

/-- Sobolev gradient-absorption constant `4 * plaplaceEllipticity p / (2 * α₀ + p) ^ 2`. -/
def moserSobolevC3 (p α₀ : ℝ) : ℝ := 4 * plaplaceEllipticity p / (2 * α₀ + p) ^ 2

theorem moserSobolevC3_def (p α₀ : ℝ) :
    moserSobolevC3 p α₀ = 4 * plaplaceEllipticity p / (2 * α₀ + p) ^ 2 := by rfl

theorem moserSobolevC3_pos {p α₀ : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 < α₀) :
    0 < moserSobolevC3 p α₀ :=
  moserSobolevC3_def p α₀ ▸ div_pos (mul_pos (by norm_num) (plaplaceEllipticity_pos hp))
    (by positivity)

/-- Cutoff-gradient constant
`4 * (p + 1) ^ 2 / plaplaceEllipticity p + 2 * plaplaceEllipticity p`. -/
def moserSobolevC4 (p : ℝ) : ℝ :=
  4 * (p + 1) ^ 2 / plaplaceEllipticity p + 2 * plaplaceEllipticity p

theorem moserSobolevC4_def (p : ℝ) :
    moserSobolevC4 p =
      4 * (p + 1) ^ 2 / plaplaceEllipticity p + 2 * plaplaceEllipticity p := by rfl

theorem moserSobolevC4_pos {p : ℝ} (hp : 1 < p) : 0 < moserSobolevC4 p := by
  have := plaplaceEllipticity_pos hp; rw [moserSobolevC4_def]; positivity

/-- Curvature-and-Sobolev lower-order constant `((n : ℝ) - 1) / 2 + moserSobolevC3 p α₀ / 2`. -/
def moserSobolevC5 (n : ℕ) (p α₀ : ℝ) : ℝ := ((n : ℝ) - 1) / 2 + moserSobolevC3 p α₀ / 2

theorem moserSobolevC5_def (n : ℕ) (p α₀ : ℝ) :
    moserSobolevC5 n p α₀ = ((n : ℝ) - 1) / 2 + moserSobolevC3 p α₀ / 2 := by rfl

theorem moserSobolevC5_pos {n : ℕ} {p α₀ : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 < α₀) :
    0 < moserSobolevC5 n p α₀ := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := moserSobolevC3_pos hp hα₀; rw [moserSobolevC5_def]; linarith

/-- Dimension-and-equation threshold coefficient. -/
def moserT0Coeff (n : ℕ) (p β C₁ : ℝ) : ℝ :=
  max (saloffCosteExpConst n + 1) (max 2 (C₁ ^ 2 / (plaplaceEllipticity p * β)))

theorem moserT0Coeff_def (n : ℕ) (p β C₁ : ℝ) : moserT0Coeff n p β C₁ =
    max (saloffCosteExpConst n + 1) (max 2 (C₁ ^ 2 / (plaplaceEllipticity p * β))) := by rfl

theorem two_le_moserT0Coeff (n : ℕ) (p β C₁ : ℝ) : 2 ≤ moserT0Coeff n p β C₁ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem moserT0Coeff_pos (n : ℕ) (p β C₁ : ℝ) : 0 < moserT0Coeff n p β C₁ :=
  (by norm_num : (0 : ℝ) < 2).trans_le (two_le_moserT0Coeff n p β C₁)

/-- Base Moser exponent threshold `t₀ = moserT0Coeff n p β C₁ * (1 + √κ · R)`. -/
def moserT0 (n : ℕ) (p β C₁ κ R : ℝ) : ℝ := moserT0Coeff n p β C₁ * (1 + Real.sqrt κ * R)

theorem moserT0_def (n : ℕ) (p β C₁ κ R : ℝ) :
    moserT0 n p β C₁ κ R = moserT0Coeff n p β C₁ * (1 + Real.sqrt κ * R) := by rfl

@[simp, grind =] theorem moserT0_zero_kappa (n : ℕ) (p β C₁ R : ℝ) :
    moserT0 n p β C₁ 0 R = moserT0Coeff n p β C₁ := by
  rw [moserT0_def, Real.sqrt_zero, zero_mul, add_zero, mul_one]

theorem moserT0Coeff_le_moserT0 {n : ℕ} {p β C₁ κ R : ℝ} (hR : 0 ≤ R) :
    moserT0Coeff n p β C₁ ≤ moserT0 n p β C₁ κ R :=
  moserT0_def n p β C₁ κ R ▸ le_mul_of_one_le_right (moserT0Coeff_pos n p β C₁).le
    (by linarith [mul_nonneg (Real.sqrt_nonneg κ) hR])

theorem two_le_moserT0 {n : ℕ} {p β C₁ κ R : ℝ} (hR : 0 ≤ R) : 2 ≤ moserT0 n p β C₁ κ R :=
  (two_le_moserT0Coeff n p β C₁).trans (moserT0Coeff_le_moserT0 hR)

theorem moserT0_pos {n : ℕ} {p β C₁ κ R : ℝ} (hR : 0 ≤ R) : 0 < moserT0 n p β C₁ κ R :=
  (by norm_num : (0 : ℝ) < 2).trans_le (two_le_moserT0 hR)

/-- Sobolev-boosted initial Moser exponent. -/
def moserInitExp (n : ℕ) (p α₀ β C₁ κ R : ℝ) : ℝ :=
  ((saloffCosteDim n : ℝ) / ((saloffCosteDim n : ℝ) - 2)) *
    (α₀ + p / 2 + moserT0 n p β C₁ κ R - 1)

theorem moserInitExp_def (n : ℕ) (p α₀ β C₁ κ R : ℝ) : moserInitExp n p α₀ β C₁ κ R =
    ((saloffCosteDim n : ℝ) / ((saloffCosteDim n : ℝ) - 2)) *
      (α₀ + p / 2 + moserT0 n p β C₁ κ R - 1) := by rfl

@[simp, grind =] theorem moserInitExp_two (p α₀ β C₁ κ R : ℝ) :
    moserInitExp 2 p α₀ β C₁ κ R = 2 * (α₀ + p / 2 + moserT0 2 p β C₁ κ R - 1) := by
  rw [moserInitExp_def, saloffCosteDim_two]; norm_num

theorem moserInitExp_of_three_le {n : ℕ} (hn : 3 ≤ n) (p α₀ β C₁ κ R : ℝ) :
    moserInitExp n p α₀ β C₁ κ R =
      ((n : ℝ) / ((n : ℝ) - 2)) * (α₀ + p / 2 + moserT0 n p β C₁ κ R - 1) := by
  rw [moserInitExp_def, saloffCosteDim_of_three_le hn]

theorem moserInitExp_pos {n : ℕ} {p α₀ β C₁ κ R : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hR : 0 ≤ R) :
    0 < moserInitExp n p α₀ β C₁ κ R := by
  have hν : (3 : ℝ) ≤ (saloffCosteDim n : ℝ) := by exact_mod_cast three_le_saloffCosteDim hn
  have ht₀ := two_le_moserT0 (n := n) (p := p) (β := β) (C₁ := C₁) (κ := κ) hR
  rw [moserInitExp_def]; exact mul_pos (div_pos (by linarith) (by linarith)) (by linarith)

/-- Local `L^γ(B(o, 3R/4))` gradient constant with `γ = moserInitExp n p α₀ β C₁ κ R`. -/
def moserLpConst (n : ℕ) (p α₀ β : ℝ) : ℝ :=
  let S : ℝ := 2 * (moserSobolevC5 n p α₀ + 64 * moserSobolevC4 p * (α₀ + p / 2 + 1) ^ 2)
  (S / moserSobolevC3 p α₀ + 1) * (S / β + 1) * Real.exp 4

theorem moserLpConst_def (n : ℕ) (p α₀ β : ℝ) : moserLpConst n p α₀ β =
    let S : ℝ := 2 * (moserSobolevC5 n p α₀ + 64 * moserSobolevC4 p * (α₀ + p / 2 + 1) ^ 2)
    (S / moserSobolevC3 p α₀ + 1) * (S / β + 1) * Real.exp 4 := by rfl

theorem moserLpConst_pos {n : ℕ} {p α₀ β : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hβ : 0 < β) : 0 < moserLpConst n p α₀ β := by
  have := moserSobolevC3_pos hp hα₀; have := moserSobolevC4_pos hp
  have := moserSobolevC5_pos hn hp hα₀; rw [moserLpConst_def]; positivity

/-- Unified `L^∞(B(o, R/2))` Moser iteration gradient constant. -/
def moserLinfConst (n : ℕ) (p α₀ β C₁ : ℝ) : ℝ :=
  let ν : ℝ := (saloffCosteDim n : ℝ)
  let C₉ : ℝ := max 1 ((3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) +
    256 * moserSobolevC4 p) / moserSobolevC3 p α₀)
  C₉ ^ (ν / 4) * Real.exp (2 * ν) * (4 : ℝ) ^ (ν ^ 2 / 4) *
    moserLpConst n p α₀ β * moserT0Coeff n p β C₁ ^ 2

theorem moserLinfConst_def (n : ℕ) (p α₀ β C₁ : ℝ) : moserLinfConst n p α₀ β C₁ =
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let C₉ : ℝ := max 1 ((3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) +
      256 * moserSobolevC4 p) / moserSobolevC3 p α₀)
    C₉ ^ (ν / 4) * Real.exp (2 * ν) * (4 : ℝ) ^ (ν ^ 2 / 4) *
      moserLpConst n p α₀ β * moserT0Coeff n p β C₁ ^ 2 := by rfl

theorem moserLinfConst_pos {n : ℕ} {p α₀ β C₁ : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hβ : 0 < β) :
    0 < moserLinfConst n p α₀ β C₁ := by
  have hLp := moserLpConst_pos hn hp hα₀ hβ; have hc₀ := moserT0Coeff_pos n p β C₁
  have hC₉ : 0 < max (1 : ℝ) ((3 * moserSobolevC5 n p α₀ * (α₀ + p / 2 + 1) +
      256 * moserSobolevC4 p) / moserSobolevC3 p α₀) := by positivity
  rw [moserLinfConst_def]; exact mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hC₉ _)
    (Real.exp_pos _)) (Real.rpow_pos_of_pos (by norm_num) _)) hLp) (sq_pos_of_pos hc₀)

private lemma moserSobolevC3_le_plaplaceEllipticity {p α₀ : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 < α₀) :
    moserSobolevC3 p α₀ ≤ plaplaceEllipticity p := by
  have hC₂ := plaplaceEllipticity_pos hp
  rw [moserSobolevC3_def, div_le_iff₀ (pow_pos (by linarith : 0 < 2 * α₀ + p) 2)]
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (4 : ℝ) ≤ (2 * α₀ + p) ^ 2) hC₂.le]

private lemma moserT2_coeff_le {p α₀ t : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (ht : 1 ≤ t) :
    (moserSobolevC3 p α₀ / t) * (2 * ((α₀ + t - 1) / 2 + p / 4) ^ 2) ≤
      plaplaceEllipticity p * t / 2 := by
  have hq2 := sq_le_sq' (by nlinarith)
    (by nlinarith : (α₀ + t - 1) / 2 + p / 4 ≤ (2 * α₀ + p) * t / 4)
  have hC₃ := moserSobolevC3_pos hp hα₀; have ht_pos : 0 < t := zero_lt_one.trans_le ht
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 zero_le_two)
    (by positivity)).trans_eq (by rw [moserSobolevC3_def]; field_simp [ht_pos.ne',
      (by linarith : 2 * α₀ + p ≠ 0)]; ring)

private lemma moserSobolevC4_coeff_le {p α₀ t : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (ht : 0 < t) :
    4 * (p + 1) ^ 2 / (plaplaceEllipticity p * t) + 2 * (moserSobolevC3 p α₀ / t) ≤
      moserSobolevC4 p / t := by
  rw [moserSobolevC4_def, add_div, show (4 * (p + 1) ^ 2 / plaplaceEllipticity p) / t =
    4 * (p + 1) ^ 2 / (plaplaceEllipticity p * t) by ring,
    show 2 * plaplaceEllipticity p / t = 2 * (plaplaceEllipticity p / t) by ring]
  have := moserSobolevC3_le_plaplaceEllipticity hp hα₀; gcongr

private lemma moserSobolevC5_coeff_le {n : ℕ} {p α₀ β C₁ κ R t : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hκ : 0 ≤ κ) (hR : 0 < R)
    (ht : moserT0 n p β C₁ κ R ≤ t) :
    2 * ((n : ℝ) - 1) * κ + (moserSobolevC3 p α₀ / t) * R ^ (-2 : ℝ) ≤
      moserSobolevC5 n p α₀ * moserT0 n p β C₁ κ R ^ 2 / R ^ 2 := by
  set t₀ := moserT0 n p β C₁ κ R; have ht₀_ge2 : 2 ≤ t₀ := two_le_moserT0 hR.le
  have hC₃ := moserSobolevC3_pos hp hα₀
  have hκR : κ * R ^ 2 ≤ t₀ ^ 2 / 4 := by
    have h1 : Real.sqrt κ * R ≤ t₀ / 2 := by
      have h2 : 2 * (1 + Real.sqrt κ * R) ≤ t₀ := by
        dsimp only [t₀]; rw [moserT0_def]
        exact mul_le_mul_of_nonneg_right (two_le_moserT0Coeff n p β C₁) (by positivity)
      linarith
    have hsq := sq_le_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg κ) hR.le] :
      -(t₀ / 2) ≤ Real.sqrt κ * R) h1
    rw [mul_pow, Real.sq_sqrt hκ] at hsq; linarith
  have hC₃_t : moserSobolevC3 p α₀ / t ≤ moserSobolevC3 p α₀ / 2 * t₀ ^ 2 := by
    have h1 := div_le_div_of_nonneg_left hC₃.le zero_lt_two (ht₀_ge2.trans ht)
    nlinarith [show (1 : ℝ) ≤ t₀ ^ 2 by nlinarith]
  rw [show R ^ (-2 : ℝ) = (R ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast],
    show moserSobolevC3 p α₀ / t * (R ^ 2)⁻¹ = (moserSobolevC3 p α₀ / t) / R ^ 2 by ring,
    show 2 * ((n : ℝ) - 1) * κ = (2 * ((n : ℝ) - 1) * κ * R ^ 2) / R ^ 2 by field_simp [hR.ne'],
    ← add_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hR), moserSobolevC5_def]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  nlinarith

end Constants

/-! ### 2. Truncation, Measure, and Manifold Helpers -/

section Helpers

private lemma hasDerivAt_posPartRpow {ε t s : ℝ} (ht : 1 < t) :
    HasDerivAt (fun y : ℝ ↦ (max (y - ε) 0) ^ t) (t * (max (s - ε) 0) ^ (t - 1)) s := by
  have ht0 : 0 < t := zero_lt_one.trans ht; have ht1 : 0 < t - 1 := sub_pos.mpr ht
  rcases lt_trichotomy s ε with hs | rfl | hs
  · rw [max_eq_right (by linarith : s - ε ≤ 0), Real.zero_rpow ht1.ne', mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Iio.mem_nhds hs] with y hy
      rw [max_eq_right (by linarith [show y < ε from hy] : y - ε ≤ 0), Real.zero_rpow ht0.ne'])
  · rw [sub_self, max_self, Real.zero_rpow ht1.ne', mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (t - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow ht1.ne'] using
        ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto).rpow_const (Or.inr ht1.le)
    filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
    simp only [add_sub_cancel_left, sub_self, max_self, Real.zero_rpow ht0.ne',
      sub_zero, smul_zero, Real.norm_eq_abs]
    have hmax_nn : 0 ≤ max h 0 := le_max_right _ _
    have hmax_le : max h 0 ≤ |h| := max_le (le_abs_self h) (abs_nonneg h)
    rw [abs_of_nonneg (Real.rpow_nonneg hmax_nn _)]
    rcases eq_or_lt_of_le hmax_nn with hm0 | hm_pos
    · rw [← hm0, Real.zero_rpow ht0.ne']; positivity
    · have hmul : (max h 0) ^ t = (max h 0) * (max h 0) ^ (t - 1) := by
        conv_lhs => rw [show t = 1 + (t - 1) by ring]; rw [Real.rpow_add hm_pos, Real.rpow_one]
      calc (max h 0) ^ t = (max h 0) * (max h 0) ^ (t - 1) := hmul
        _ ≤ |h| * |h| ^ (t - 1) := mul_le_mul hmax_le (Real.rpow_le_rpow hmax_nn hmax_le ht1.le)
            (Real.rpow_nonneg hmax_nn _) (abs_nonneg h)
        _ ≤ |h| * c := mul_le_mul_of_nonneg_left hh.le (abs_nonneg h)
        _ = c * |h| := mul_comm _ _
  · have hsε : 0 < s - ε := sub_pos.mpr hs
    have hev : (fun y : ℝ ↦ (max (y - ε) 0) ^ t) =ᶠ[𝓝 s] fun y ↦ (y - ε) ^ t := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with y hy; rw [max_eq_left (sub_pos.mpr hy).le]
    rw [max_eq_left hsε.le]
    have hd : HasDerivAt (fun y : ℝ ↦ (y - ε) ^ t) (t * (s - ε) ^ (t - 1)) s := by
      simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_rpow_const (p := t)
        (Or.inl hsε.ne')).comp s ((hasDerivAt_id' s).sub_const ε)
    exact hd.congr_of_eventuallyEq hev

private lemma contDiff_posPartRpow (ε : ℝ) {t : ℝ} (ht : 1 < t) :
    ContDiff ℝ 1 (fun y : ℝ ↦ (max (y - ε) 0) ^ t) := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun _ ↦ (hasDerivAt_posPartRpow ht).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ ↦ (max (y - ε) 0) ^ t) = fun s ↦ t * (max (s - ε) 0) ^ (t - 1) from
    funext fun _ ↦ (hasDerivAt_posPartRpow ht).deriv]
  exact continuous_const.mul
    (((continuous_id.sub continuous_const).max continuous_const).rpow_const
      fun _ ↦ Or.inr (sub_pos.mpr ht).le)

private lemma young_weighted_rpow {fx fεx δ K t g u v p₁ p₂ : ℝ}
    (hfx : 0 < fx) (hfε : 0 ≤ fεx) (hfε_le : fεx ≤ fx) (hδ : 0 < δ) (ht : 1 < t) (hK : 0 ≤ K) :
    K * (fx ^ (p₁ + p₂) * fεx ^ t * g * u * v) ≤
      δ * (fx ^ (2 * p₁) * fεx ^ (t - 1) * g ^ 2 * u ^ 2) +
        (K ^ 2 / (4 * δ)) * (fx ^ (2 * p₂ + 1) * fεx ^ t * v ^ 2) := by
  rcases eq_or_lt_of_le hK with rfl | _
  · simp only [zero_mul, sq, zero_div]
    linarith [mul_nonneg hδ.le (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hfx.le
      (2 * p₁)) (Real.rpow_nonneg hfε (t - 1))) (mul_self_nonneg g)) (mul_self_nonneg u))]
  rcases eq_or_lt_of_le hfε with rfl | hfε_pos
  · simp [Real.zero_rpow (by linarith : t ≠ 0), Real.zero_rpow (by linarith : t - 1 ≠ 0)]
  · set A := fx ^ p₁ * fεx ^ ((t - 1) / 2) * g * u; set B := K * fx ^ p₂ * fεx ^ ((t + 1) / 2) * v
    have hAB : A * B = K * (fx ^ (p₁ + p₂) * fεx ^ t * g * u * v) := by
      rw [show A * B = K * ((fx ^ p₁ * fx ^ p₂) * (fεx ^ ((t - 1) / 2) * fεx ^ ((t + 1) / 2)) *
        g * u * v) by dsimp only [A, B]; ring, ← Real.rpow_add hfx, ← Real.rpow_add hfε_pos,
        show (t - 1) / 2 + (t + 1) / 2 = t by ring]
    have hA2 : A ^ 2 = fx ^ (2 * p₁) * fεx ^ (t - 1) * g ^ 2 * u ^ 2 := by
      rw [sq, show A * A = (fx ^ p₁ * fx ^ p₁) * (fεx ^ ((t - 1) / 2) * fεx ^ ((t - 1) / 2)) *
        g ^ 2 * u ^ 2 by dsimp only [A]; ring, ← Real.rpow_add hfx, ← Real.rpow_add hfε_pos,
        show p₁ + p₁ = 2 * p₁ by ring, show (t - 1) / 2 + (t - 1) / 2 = t - 1 by ring]
    have hB2 : B ^ 2 / (4 * δ) ≤ (K ^ 2 / (4 * δ)) * (fx ^ (2 * p₂ + 1) * fεx ^ t * v ^ 2) := by
      rw [sq, show B * B / (4 * δ) = (K ^ 2 / (4 * δ)) * ((fx ^ p₂ * fx ^ p₂) *
        (fεx ^ ((t + 1) / 2) * fεx ^ ((t + 1) / 2)) * v ^ 2) by dsimp only [B]; ring,
        ← Real.rpow_add hfx, show p₂ + p₂ = 2 * p₂ by ring, ← Real.rpow_add hfε_pos,
        show (t + 1) / 2 + (t + 1) / 2 = t + 1 by ring, Real.rpow_add_one hfε_pos.ne']
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc fx ^ (2 * p₂) * (fεx ^ t * fεx) * v ^ 2 ≤ fx ^ (2 * p₂) * (fεx ^ t * fx) * v ^ 2 := by
            gcongr
        _ = (fx ^ (2 * p₂) * fx) * fεx ^ t * v ^ 2 := by ring
        _ = fx ^ (2 * p₂ + 1) * fεx ^ t * v ^ 2 := by rw [Real.rpow_add_one hfx.ne']
    have hAmB : A * B ≤ δ * A ^ 2 + B ^ 2 / (4 * δ) := by
      linarith [div_nonneg (sq_nonneg (2 * δ * A - B)) (by positivity : 0 ≤ 4 * δ),
        show δ * A ^ 2 + B ^ 2 / (4 * δ) - A * B = (2 * δ * A - B) ^ 2 / (4 * δ) by
          field_simp [hδ.ne']; ring]
    calc K * (fx ^ (p₁ + p₂) * fεx ^ t * g * u * v) = A * B := hAB.symm
      _ ≤ δ * A ^ 2 + B ^ 2 / (4 * δ) := hAmB
      _ ≤ _ := by rw [hA2]; gcongr

private lemma rpow_mul_rpow_eq_add_nonneg {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hq : 0 < q) :
    a ^ p * a ^ q = a ^ (p + q) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne',
      Real.zero_rpow (add_pos hp hq).ne', zero_mul]
  · exact (Real.rpow_add hpos p q).symm

private lemma rpow_sub_rpow_le_of_le {a b p q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : 0 < p) (hq : 0 < q) : a ^ (p + q) ≤ b ^ p * a ^ q :=
  (rpow_mul_rpow_eq_add_nonneg ha hp hq).symm.trans_le
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hp.le) (Real.rpow_nonneg ha q))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_mul_at [IsManifold I 1 M] {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y * g y) x = f x • mgradient I g x + g x • mgradient I f x := by
  apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_mgradient, inner_mgradient, mvfderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]

private lemma mgradient_eq_zero_of_notMem_tsupport [IsManifold I 1 M] {f : M → ℝ} {x : M}
    (hx : x ∉ tsupport f) : mgradient I f x = 0 :=
  mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans
    mvfderiv_zero)

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma continuousOn_norm_sq_mgradient {U : Set M} (hU : IsOpen U) {w : M → ℝ}
    (hw : ContMDiffOn I 𝓘(ℝ) 1 w U) : ContinuousOn (fun y ↦ ‖mgradient I w y‖ ^ 2) U := by
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro x hx
  have hw_at : ContMDiffAt I 𝓘(ℝ) ((0 : ℕ∞ω) + 1) w x := by
    simpa only [zero_add] using hw.contMDiffAt (hU.mem_nhds hx)
  have hgw := contMDiffAt_mgradient (n := 0) hw_at
  have hsq : ContMDiffAt I 𝓘(ℝ) 0 (fun y ↦ ‖mgradient I w y‖ ^ 2) x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgw hgw
    simpa only [real_inner_self_eq_norm_sq] using h1
  exact hsq.continuousAt.continuousWithinAt

private lemma contMDiffAt_two_norm_sq_mgradient {w : M → ℝ} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ) 3 w x) :
    ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x := by
  let _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgw := contMDiffAt_mgradient (n := 2) (hw.of_le (by norm_num))
  have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
    (E := fun y : M ↦ TangentSpace I y) (b := id) hgw hgw
  simpa only [real_inner_self_eq_norm_sq] using h1

private lemma contMDiff_truncPower_mul [I.Boundaryless] [CompleteSpace M]
    [IsRiemannianManifold I M] {o : M} {R ε t : ℝ} (ht : 1 < t) {w η : M → ℝ}
    (hw : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt2 : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x)
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_supp : tsupport η ⊆ ball o R) (hε : 0 < ε) :
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let φ : M → ℝ := fun y ↦ (max (f y - ε) 0) ^ t * η y
    ContMDiff I 𝓘(ℝ) 1 φ ∧ HasCompactSupport φ ∧ IsCompact {x ∈ tsupport η | ε ≤ f x} ∧
      tsupport φ ⊆ {x ∈ tsupport η | ε ≤ f x} ∧
      {x ∈ tsupport η | ε ≤ f x} ⊆ {x ∈ ball o R | ε / 2 < f x} := by
  intro f φ; have : ProperSpace M := properSpace_of_completeSpace I
  have hf_cont := continuousOn_norm_sq_mgradient isOpen_ball hw
  have hcd : ContMDiff I 𝓘(ℝ) 1 φ := fun x ↦ by
    by_cases hx_supp : x ∈ tsupport η
    · rcases lt_or_ge (ε / 2) (f x) with hfx | hfx
      · exact ((contDiff_posPartRpow ε ht).contMDiff.contMDiffAt.comp x ((hpt2 x
          (hη_supp hx_supp) (by linarith)).of_le one_le_two)).mul (hη x)
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio).mem_nhds
          ⟨hη_supp hx_supp, (by linarith : f x < 3 * ε / 4)⟩] with y hy
        have hfy : f y < 3 * ε / 4 := hy.2
        simp [φ, max_eq_right (by linarith : f y - ε ≤ 0),
          Real.zero_rpow (zero_lt_one.trans ht).ne']
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_supp] with y hy; simp [φ, hy]
  set K : Set M := {x ∈ tsupport η | ε ≤ f x}
  have hK_closed : IsClosed K := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
    by_cases hx_supp : x ∈ tsupport η
    · refine Filter.mem_of_superset
        ((hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio).mem_nhds
          ⟨hη_supp hx_supp, lt_of_not_ge fun hle ↦ hx ⟨hx_supp, hle⟩⟩) fun y hy hK ↦ ?_
      exact not_le_of_gt hy.2 hK.2
    · exact Filter.mem_of_superset ((isClosed_tsupport (f := η)).isOpen_compl.mem_nhds hx_supp)
        fun y hy hK ↦ hy hK.1
  have hK_compact := (isCompact_closedBall o R).of_isClosed_subset hK_closed
    (fun x hx ↦ ball_subset_closedBall (hη_supp hx.1))
  have htsupp_sub : tsupport φ ⊆ K := closure_minimal (fun x hx ↦ by
    have hφ_ne : φ x ≠ 0 := Function.mem_support.mp hx
    refine ⟨subset_tsupport η (Function.mem_support.mpr fun h0 ↦ hφ_ne (by simp [φ, h0])), ?_⟩
    by_contra hlt; rw [not_le] at hlt
    exact hφ_ne (by simp [φ, max_eq_right (by linarith : f x - ε ≤ 0),
      Real.zero_rpow (zero_lt_one.trans ht).ne'])) hK_closed
  exact ⟨hcd, hK_compact.of_isClosed_subset isClosed_closure htsupp_sub, hK_compact, htsupp_sub,
    fun x hx ↦ ⟨hη_supp hx.1, by linarith [hx.2]⟩⟩

private lemma memLp_of_continuousOn_compact_support [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hμU : μ U < ⊤) {F : M → ℝ} (hF : ContinuousOn F U) (hF0 : ∀ x ∈ U \ K, F x = 0)
    (p : ℝ≥0∞) : MemLp F p (μ.restrict U) := by
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U, |F x| ≤ C := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [hF0 x ⟨hx, notMem_empty x⟩]⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne (hF.norm.mono hKU)
      refine ⟨max ‖F x₀‖ 0, le_max_right _ _, fun x hx ↦ ?_⟩
      by_cases hxK : x ∈ K
      · exact (hx₀ hxK).trans (le_max_left _ _)
      · simp [hF0 x ⟨hx, hxK⟩]
  obtain ⟨C, _, hC⟩ := hbdd
  have : IsFiniteMeasure (μ.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hμU⟩
  exact memLp_of_bounded (a := -C) (b := C)
    (ae_restrict_of_forall_mem hU.measurableSet fun x hx ↦ abs_le.mp (hC x hx))
    (hF.aestronglyMeasurable hU.measurableSet) p

private lemma integrableOn_of_continuousOn_compact_support [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hμU : μ U < ⊤) {F : M → ℝ} (hF : ContinuousOn F U) (hF0 : ∀ x ∈ U \ K, F x = 0) :
    IntegrableOn F U μ := by
  have : IsFiniteMeasure (μ.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hμU⟩
  exact (memLp_of_continuousOn_compact_support hU hK hKU hμU hF hF0 1).integrable le_rfl

private lemma integrableOn_f_rpow_fε_mul [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hμU : μ U < ⊤) {f fε h : M → ℝ} (hf : ContinuousOn f U) (hfε : ContinuousOn fε U)
    {a b : ℝ} (ha : ∀ x ∈ U, f x ≠ 0 ∨ 0 ≤ a) (hb : 0 < b)
    (hh : ContinuousOn h U) (hfε0 : ∀ x ∈ U \ K, fε x = 0 ∨ h x = 0) :
    IntegrableOn (fun x ↦ f x ^ a * fε x ^ b * h x) U μ :=
  integrableOn_of_continuousOn_compact_support hU hK hKU hμU
    (((hf.rpow_const ha).mul (hfε.rpow_const fun _ _ ↦ Or.inr hb.le)).mul hh)
    fun x hx ↦ by rcases hfε0 x hx with h0 | h0 <;> simp [h0, Real.zero_rpow hb.ne']

private lemma setIntegral_eq_of_subset_open [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} {s t : Set M} (hs : IsOpen s) (ht : IsOpen t) (hst : s ⊆ t)
    {F : M → ℝ} (hF_int : IntegrableOn F t μ) (hF0 : ∀ x ∈ t \ s, F x = 0) :
    ∫ x in t, F x ∂μ = ∫ x in s, F x ∂μ := by
  have hdisj : Disjoint s (t \ s) := Set.disjoint_left.mpr fun _ hx hnx ↦ hnx.2 hx
  rw [← Set.union_sdiff_cancel hst, setIntegral_union hdisj
    (ht.measurableSet.diff hs.measurableSet) (hF_int.mono_set hst)
    (hF_int.mono_set Set.sdiff_subset), setIntegral_eq_zero_of_forall_eq_zero hF0, add_zero]

private lemma setIntegral_mono_const_add_const {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (hU : MeasurableSet U) {F G H : X → ℝ}
    {a b c : ℝ} (hF : IntegrableOn F U μ) (hG : IntegrableOn G U μ) (hH : IntegrableOn H U μ)
    (hpt : ∀ x ∈ U, a * F x ≤ b * G x + c * H x) :
    a * ∫ x in U, F x ∂μ ≤ b * ∫ x in U, G x ∂μ + c * ∫ x in U, H x ∂μ := by
  have hadd : ∫ x in U, (b * G x + c * H x) ∂μ = b * ∫ x in U, G x ∂μ + c * ∫ x in U, H x ∂μ := by
    rw [integral_add (hG.const_mul _) (hH.const_mul _), integral_const_mul, integral_const_mul]
  rw [← integral_const_mul, ← hadd]
  exact setIntegral_mono_on (hF.const_mul a) ((hG.const_mul b).add (hH.const_mul c)) hU hpt

end Helpers

/-! ### 3. Unified Integral Sobolev Inequality -/

section IntegralInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOnePLaplaceSobolev : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwoPLaplaceSobolev : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiemPLaplaceSobolev :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

local instance instContMDiffRiemZeroPLaplaceSobolev :
    IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContMDiffRiemOnePLaplaceSobolev :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

omit [I.Boundaryless] [CompleteSpace M] [IsRiemannianManifold I M] in
private lemma plaplace_moser_ibp_integrable (p : ℝ) {U : Set M} (hU : IsOpen U)
    {w ψ φ : M → ℝ} (hw : ContMDiffOn I 𝓘(ℝ) 2 w U) (hgw : ∀ x ∈ U, mgradient I w x ≠ 0)
    (hψ : ContMDiffOn I 𝓘(ℝ) 2 ψ U) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) : let μ := riemannianVolume I M
    IntegrableOn (fun x ↦ φ x * linearizedPLaplaceDiv I p w ψ x) U μ ∧
      IntegrableOn (fun x ↦ -inner ℝ (linearizedPLaplaceFlux I p w ψ x)
        (mgradient I φ x)) U μ := by
  intro μ; obtain ⟨σ, hσ, hσ1, -, hσU, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset I hφc hU hφU
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hfluxU := contMDiffOn_linearizedPLaplaceFlux I (n := 1) p hU
    (by simpa only [one_add_one_eq_two] using hw)
    (by simpa only [one_add_one_eq_two] using hψ) hgw
  set X : (x : M) → TangentSpace I x := σ • linearizedPLaplaceFlux I p w ψ
  have hX : ContMDiff I I.tangent 1 (T% X) :=
    ((hσ.of_le (by simp)).contMDiffOn (s := U)).smul_section_of_tsupport hU hσU hfluxU
  have hX_div : Integrable (fun x ↦ φ x * divergence I X x) μ :=
    (hφ.continuous.mul (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num)
      (by norm_num) (by simpa using hX)).continuous).integrable_of_hasCompactSupport hφc.mul_right
  refine ⟨hX_div.integrableOn.congr_fun (fun x hx ↦ ?_) hU.measurableSet, ?_⟩
  · by_cases hx_supp : x ∈ tsupport φ
    · have hX_ev : X =ᶠ[𝓝 x] linearizedPLaplaceFlux I p w ψ := by
        filter_upwards [Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hσ1 x hx_supp)
          fun _ hy ↦ hy] with y hy
        change σ y • linearizedPLaplaceFlux I p w ψ y = _; rw [hy, one_smul]
      dsimp only; rw [linearizedPLaplaceDiv_def, divergence_def, divergence_def,
        (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          ((hX x).mdifferentiableAt one_ne_zero)
          ((hfluxU.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero)
          Filter.univ_mem hX_ev]
    · simp [image_eq_zero_of_notMem_tsupport hx_supp]
  · have hmv_int : Integrable (fun x ↦ mvfderiv I φ x (X x)) μ :=
      ((integrable_divergence (hφ.smul_section hX) (hφc.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_left _ _))).sub hX_div).congr
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.sub_apply]
          rw [divergence_smul_function I φ X x ((hφ x).mdifferentiableAt one_ne_zero)
            ((hX x).mdifferentiableAt one_ne_zero)]; ring)
    refine hmv_int.neg.integrableOn.congr_fun (fun x _ ↦ ?_) hU.measurableSet
    dsimp only [Pi.neg_apply]; rw [← inner_mgradient_right]
    by_cases hx_supp : x ∈ tsupport φ
    · have hσx : σ x = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hσ1 x hx_supp)
      change -inner ℝ (σ x • linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x) = _
      rw [hσx, one_smul]
    · rw [mgradient_eq_zero_of_notMem_tsupport hx_supp, inner_zero_right, inner_zero_right]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M]
  [BorelSpace M] [LindelofSpace M] in
private lemma plaplace_moser_eps_pt {p α₀ β C₁ κ R t ε : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 < α₀)
    (ht : 1 < t) (hε : 0 < ε) (o : M) {w : M → ℝ}
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 → ContMDiffAt I 𝓘(ℝ) 3 w x ∧
      β * (‖mgradient I w x‖ ^ 2) ^ 2 -
        ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
        (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
          (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
          linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x) :
    let n := Module.finrank ℝ E; let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let fε : M → ℝ := fun y ↦ max (f y - ε) 0; let Uε : Set M := {x ∈ ball o R | ε / 2 < f x}
    let φε : M → ℝ := fun y ↦ fε y ^ t * η y ^ 2
    ∀ x ∈ Uε,
      ((2 * α₀ * β) * (f x ^ (α₀ + p / 2) * fε x ^ t * η x ^ 2) -
          (2 * α₀ * ((n : ℝ) - 1) * κ) * (f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2) -
          (α₀ * C₁) * (f x ^ (α₀ + p / 2 - 3 / 2) * fε x ^ t * (‖mgradient I f x‖ * η x ^ 2)) ≤
        φε x * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x) ∧
      (-inner ℝ (linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α₀) x) (mgradient I φε x) ≤
        -(α₀ * plaplaceEllipticity p * t) * (f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) *
            (‖mgradient I f x‖ ^ 2 * η x ^ 2)) +
          (2 * α₀ * (p + 1)) * (f x ^ (α₀ + p / 2 - 2) * fε x ^ t *
            (‖mgradient I f x‖ * ‖mgradient I η x‖ * η x))) := by
  intro n f fε Uε φε x hx; have hfx_pos : 0 < f x := by linarith [hx.2]
  have hf_md : MDifferentiableAt I 𝓘(ℝ) f x :=
    ((contMDiffAt_two_norm_sq_mgradient (hpt x hx.1 hfx_pos).1).of_le
      one_le_two).mdifferentiableAt one_ne_zero
  have hα₀_pos : 0 < α₀ := by linarith
  refine ⟨?_, ?_⟩
  · have hcan : (2 * α₀ * f x ^ (α₀ + p / 2 - 2)) * (f x ^ (2 - α₀ - p / 2) / (2 * α₀)) = 1 := by
      have hr : f x ^ (α₀ + p / 2 - 2) * f x ^ (2 - α₀ - p / 2) = 1 := by
        rw [← Real.rpow_add hfx_pos, show α₀ + p / 2 - 2 + (2 - α₀ - p / 2) = 0 by ring,
          Real.rpow_zero]
      exact (by field_simp [hα₀_pos.ne'] : (2 * α₀ * f x ^ (α₀ + p / 2 - 2)) *
        (f x ^ (2 - α₀ - p / 2) / (2 * α₀)) = _).trans hr
    have hscale := mul_le_mul_of_nonneg_left (hpt x hx.1 hfx_pos).2
      (by positivity : 0 ≤ 2 * α₀ * f x ^ (α₀ + p / 2 - 2))
    rw [← mul_assoc, hcan, one_mul] at hscale
    have hmul := mul_le_mul_of_nonneg_right hscale
      (mul_nonneg (Real.rpow_nonneg (le_max_right (f x - ε) 0) t) (sq_nonneg (η x)))
    have hf2 : f x ^ (α₀ + p / 2 - 2) * f x ^ 2 = f x ^ (α₀ + p / 2) := by
      rw [← Real.rpow_natCast (f x) 2, ← Real.rpow_add hfx_pos]; congr 1; push_cast; ring
    have hf1 : f x ^ (α₀ + p / 2 - 2) * f x = f x ^ (α₀ + p / 2 - 1) := by
      rw [← Real.rpow_add_one hfx_pos.ne']; congr 1; ring
    have hf12 : f x ^ (α₀ + p / 2 - 2) * f x ^ ((1 : ℝ) / 2) = f x ^ (α₀ + p / 2 - 3 / 2) := by
      rw [← Real.rpow_add hfx_pos]; congr 1; ring
    linarith [mul_comm (linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x) (φε x),
      show (2 * α₀ * f x ^ (α₀ + p / 2 - 2) * (β * f x ^ 2 - ((n : ℝ) - 1) * κ * f x -
          (C₁ / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2))) * φε x =
        (2 * α₀ * β) * (f x ^ (α₀ + p / 2) * fε x ^ t * η x ^ 2) -
          (2 * α₀ * ((n : ℝ) - 1) * κ) * (f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2) -
          (α₀ * C₁) * (f x ^ (α₀ + p / 2 - 3 / 2) * fε x ^ t * (‖mgradient I f x‖ * η x ^ 2))
        by simp only [φε]; linear_combination (2 * α₀ * β * fε x ^ t * η x ^ 2) * hf2 -
          (2 * α₀ * ((n : ℝ) - 1) * κ * fε x ^ t * η x ^ 2) * hf1 -
          (α₀ * C₁ * ‖mgradient I f x‖ * fε x ^ t * η x ^ 2) * hf12]
  · have hcomp : mgradient I (fun y ↦ f y ^ α₀) x = (α₀ * f x ^ (α₀ - 1)) • mgradient I f x :=
      mgradient_comp_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl hfx_pos.ne')) hf_md
    have hflux : linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α₀) x =
        (α₀ * f x ^ (α₀ + p / 2 - 2)) • linearizedPLaplaceTensor I p w x (mgradient I f x) := by
      rw [linearizedPLaplaceFlux_def, hcomp, linearizedPLaplaceTensor_smul, smul_smul]; congr 1
      have hr : f x ^ (p / 2 - 1) * f x ^ (α₀ - 1) = f x ^ (α₀ + p / 2 - 2) := by
        rw [← Real.rpow_add hfx_pos]; congr 1; ring
      linear_combination α₀ * hr
    have hfε_d : HasDerivAt (fun y : ℝ ↦ (max (y - ε) 0) ^ t) (t * fε x ^ (t - 1)) (f x) :=
      hasDerivAt_posPartRpow ht
    have hη2_d : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * η x) (η x) := by
      simpa using hasDerivAt_pow 2 (η x)
    have h1_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (max (f y - ε) 0) ^ t) x :=
      hfε_d.differentiableAt.comp_mdifferentiableAt hf_md
    have h2_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (η y) ^ 2) x :=
      hη2_d.differentiableAt.comp_mdifferentiableAt ((hη x).mdifferentiableAt one_ne_zero)
    have hgrad : mgradient I φε x = (t * fε x ^ (t - 1) * η x ^ 2) • mgradient I f x +
        (2 * fε x ^ t * η x) • mgradient I η x := by
      change mgradient I (fun y ↦ (max (f y - ε) 0) ^ t * (η y) ^ 2) x = _
      rw [mgradient_mul_at h1_md h2_md,
        show mgradient I (fun y ↦ (max (f y - ε) 0) ^ t) x =
            (t * fε x ^ (t - 1)) • mgradient I f x
          from mgradient_comp_hasDerivAt hfε_d hf_md,
        show mgradient I (fun y ↦ (η y) ^ 2) x = (2 * η x) • mgradient I η x from
          mgradient_comp_hasDerivAt hη2_d ((hη x).mdifferentiableAt one_ne_zero),
        smul_smul, smul_smul, add_comm]
      congr 2 <;> ring
    rw [hflux, hgrad, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left
      (inner_linearizedPLaplaceTensor_self_ge I p w x (mgradient I f x))
      (by positivity : 0 ≤ α₀ * f x ^ (α₀ + p / 2 - 2) * (t * fε x ^ (t - 1) * η x ^ 2))
    rw [← plaplaceEllipticity_def p] at h1
    have h2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
      (abs_inner_linearizedPLaplaceTensor_le_add_one I hp w x
        (mgradient I f x) (mgradient I η x)))
      (mul_nonneg (by positivity : 0 ≤ α₀ * f x ^ (α₀ + p / 2 - 2) * (2 * fε x ^ t)) (hη_nn x))
    linarith [show α₀ * f x ^ (α₀ + p / 2 - 2) * (t * fε x ^ (t - 1) * η x ^ 2) *
        (plaplaceEllipticity p * ‖mgradient I f x‖ ^ 2) = (α₀ * plaplaceEllipticity p * t) *
        (f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) * (‖mgradient I f x‖ ^ 2 * η x ^ 2)) by ring,
      show α₀ * f x ^ (α₀ + p / 2 - 2) * (2 * fε x ^ t * η x) *
        ((p + 1) * ‖mgradient I f x‖ * ‖mgradient I η x‖) = (2 * α₀ * (p + 1)) *
        (f x ^ (α₀ + p / 2 - 2) * fε x ^ t *
          (‖mgradient I f x‖ * ‖mgradient I η x‖ * η x)) by ring]

private lemma plaplace_moser_eps_sobolev (hn : 2 ≤ Module.finrank ℝ E) {p α₀ κ R t ε : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hκ : 0 ≤ κ) (hR : 0 < R) (hε : 0 < ε) (ht : 2 ≤ t)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt2 : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_supp : tsupport η ⊆ ball o R) :
    let n := Module.finrank ℝ E; let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := riemannianVolume I M; let V := μ.real (ball o R)
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2; let fε : M → ℝ := fun y ↦ max (f y - ε) 0
    let q : ℝ := (α₀ + t - 1) / 2 + p / 4; let Uε : Set M := {x ∈ ball o R | ε / 2 < f x}
    IntegrableOn (fun x ↦ f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) *
        (‖mgradient I f x‖ ^ 2 * η x ^ 2)) Uε μ →
      IntegrableOn (fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2) (ball o R) μ →
      IntegrableOn (fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2)
        (ball o R) μ →
      V ^ (2 / ν) * R ^ (-2 : ℝ) *
          (∫ x in ball o R, |fε x ^ q * η x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
        Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) *
          (2 * q ^ 2 * ∫ x in Uε, f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) *
              (‖mgradient I f x‖ ^ 2 * η x ^ 2) ∂μ +
            2 * ∫ x in ball o R, f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2 ∂μ +
            R ^ (-2 : ℝ) * ∫ x in ball o R, f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2 ∂μ) := by
  intro n ν μ V f fε q Uε hT₂_Uε hT₃_ball hT₆_ball
  have : ProperSpace M := properSpace_of_completeSpace I
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top; have ht_pos : 0 < t := by linarith
  have hq_gt1 : 1 < q := by dsimp only [q]; linarith
  set gε : M → ℝ := fun y ↦ fε y ^ q * η y
  set T₂ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) *
    (‖mgradient I f x‖ ^ 2 * η x ^ 2)
  set T₃ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2
  set T₆ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2
  have hf_cont := continuousOn_norm_sq_mgradient isOpen_ball hw₁
  have hUε_open : IsOpen Uε := hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hUε_sub : Uε ⊆ ball o R := fun _ hx ↦ hx.1
  obtain ⟨hgε_cd, _, -, hgε_tsupp, hKε_sub_Uε⟩ :=
    contMDiff_truncPower_mul hq_gt1 hw₁ hpt2 hη hη_supp hε
  have hgε_sq_le : ∀ x, gε x ^ 2 ≤ T₃ x := fun x ↦ by
    have hfε_nn : 0 ≤ fε x := le_max_right _ _
    have hpow : (fε x ^ q) ^ 2 = fε x ^ ((α₀ + p / 2 - 1) + t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hfε_nn]; congr 1; dsimp only [q]; ring
    have hle := rpow_sub_rpow_le_of_le hfε_nn (max_le (by linarith : f x - ε ≤ f x) (sq_nonneg _))
      (by linarith : 0 < α₀ + p / 2 - 1) ht_pos
    rw [← hpow] at hle; simp only [gε, mul_pow, T₃]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hgε_grad_pt : ∀ x ∈ ball o R, (1 / 2 : ℝ) * ‖mgradient I gε x‖ ^ 2 ≤
      Uε.indicator (fun y ↦ q ^ 2 * T₂ y) x + T₆ x := fun x hx ↦ by
    by_cases hxU : x ∈ Uε
    · rw [Set.indicator_of_mem hxU]
      have hf_md := ((hpt2 x hxU.1 (by linarith [hxU.2])).of_le one_le_two).mdifferentiableAt
        one_ne_zero
      have hfε_d : HasDerivAt (fun y : ℝ ↦ (max (y - ε) 0) ^ q) (q * fε x ^ (q - 1)) (f x) :=
        hasDerivAt_posPartRpow hq_gt1
      have h1_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (max (f y - ε) 0) ^ q) x :=
        hfε_d.differentiableAt.comp_mdifferentiableAt hf_md
      have hgm : mgradient I gε x = (q * fε x ^ (q - 1) * η x) • mgradient I f x +
          fε x ^ q • mgradient I η x := by
        change mgradient I (fun y ↦ (max (f y - ε) 0) ^ q * η y) x = _
        rw [mgradient_mul_at h1_md ((hη x).mdifferentiableAt one_ne_zero),
          show mgradient I (fun y ↦ (max (f y - ε) 0) ^ q) x =
              (q * fε x ^ (q - 1)) • mgradient I f x from mgradient_comp_hasDerivAt hfε_d hf_md,
          smul_smul, add_comm]
        congr 2; ring
      rw [hgm]; set u := (q * fε x ^ (q - 1) * η x) • mgradient I f x
      set v := fε x ^ q • mgradient I η x
      have htri : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]
      have hfε_nn : 0 ≤ fε x := le_max_right _ _; have hfε_le : fε x ≤ f x :=
        max_le (by linarith) (sq_nonneg _)
      have hterm1 : ‖u‖ ^ 2 ≤ q ^ 2 * T₂ x := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_pow]
        have hpow : (fε x ^ (q - 1)) ^ 2 = fε x ^ ((α₀ + p / 2 - 2) + (t - 1)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hfε_nn]; congr 1; dsimp only [q]; ring
        have hle := rpow_sub_rpow_le_of_le hfε_nn hfε_le
          (by linarith : 0 < α₀ + p / 2 - 2) (by linarith : 0 < t - 1)
        rw [← hpow] at hle; simp only [T₂]
        exact (by gcongr : q ^ 2 * (fε x ^ (q - 1)) ^ 2 * η x ^ 2 * ‖mgradient I f x‖ ^ 2 ≤
          q ^ 2 * (f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1)) * η x ^ 2 *
            ‖mgradient I f x‖ ^ 2).trans_eq (by ring)
      have hterm2 : ‖v‖ ^ 2 ≤ T₆ x := by
        dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hpow : (fε x ^ q) ^ 2 = fε x ^ ((α₀ + p / 2 - 1) + t) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hfε_nn]; congr 1; dsimp only [q]; ring
        have hle := rpow_sub_rpow_le_of_le hfε_nn hfε_le
          (by linarith : 0 < α₀ + p / 2 - 1) ht_pos
        rw [← hpow] at hle; exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      linarith
    · rw [Set.indicator_of_notMem hxU, zero_add]
      have hg0 : gε =ᶠ[𝓝 x] 0 := by
        have hfx : f x < 3 * ε / 4 := by
          have : f x ≤ ε / 2 := not_lt.mp fun hlt ↦ hxU ⟨hx, hlt⟩; linarith
        filter_upwards [(hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio).mem_nhds ⟨hx, hfx⟩]
          with y hy; have hfy : f y < 3 * ε / 4 := hy.2
        simp [gε, fε, max_eq_right (by linarith : f y - ε ≤ 0),
          Real.zero_rpow (zero_lt_one.trans hq_gt1).ne']
      rw [mgradient_eq_zero_iff.mpr (hg0.mvfderiv_eq.trans mvfderiv_zero),
        norm_zero, sq, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
  have hgε_grad_int :=
    ((continuous_norm_mgradient hgε_cd).pow 2).continuousOn.integrableOn_compact
      (μ := μ) (isCompact_closedBall o R) |>.mono_set ball_subset_closedBall
  have hT₂_ind_int : IntegrableOn (Uε.indicator (fun y ↦ q ^ 2 * T₂ y)) (ball o R) μ :=
    (IntegrableOn.integrable_indicator (hT₂_Uε.const_mul (q ^ 2))
      hUε_open.measurableSet).integrableOn
  have hgε_grad_bound : (1 / 2 : ℝ) * ∫ x in ball o R, ‖mgradient I gε x‖ ^ 2 ∂μ ≤
      q ^ 2 * ∫ x in Uε, T₂ x ∂μ + ∫ x in ball o R, T₆ x ∂μ := by
    have hadd_eq : ∫ x in ball o R, (Uε.indicator (fun y ↦ q ^ 2 * T₂ y) x + T₆ x) ∂μ =
        q ^ 2 * ∫ x in Uε, T₂ x ∂μ + ∫ x in ball o R, T₆ x ∂μ := by
      rw [integral_add hT₂_ind_int hT₆_ball, setIntegral_indicator hUε_open.measurableSet,
        inter_eq_right.mpr hUε_sub, integral_const_mul]
    rw [← hadd_eq]; have h1 := setIntegral_mono_on (hgε_grad_int.const_mul (1 / 2 : ℝ))
      (hT₂_ind_int.add hT₆_ball) isOpen_ball.measurableSet hgε_grad_pt
    rwa [integral_const_mul] at h1
  have hgε_sq_bound : ∫ x in ball o R, gε x ^ 2 ∂μ ≤ ∫ x in ball o R, T₃ x ∂μ :=
    setIntegral_mono_on ((hgε_cd.continuous.pow 2).continuousOn.integrableOn_compact
      (μ := μ) (isCompact_closedBall o R) |>.mono_set ball_subset_closedBall) hT₃_ball
      isOpen_ball.measurableSet fun x _ ↦ hgε_sq_le x
  have hsob := saloffCoste_sobolev_ball hn hκ hRic o hR hgε_cd
    (hgε_tsupp.trans (hKε_sub_Uε.trans hUε_sub))
  have hV_pos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos μ o hR).ne' hμ_ball_lt.ne
  have hV_cancel : V ^ (2 / ν) * V ^ (-(2 / ν)) = 1 := by
    rw [← Real.rpow_add hV_pos, add_neg_cancel, Real.rpow_zero]
  have hR_cancel : R ^ (-2 : ℝ) * R ^ (2 : ℕ) = 1 := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hsob (by positivity : 0 ≤ V ^ (2 / ν) * R ^ (-2 : ℝ))
  rw [show V ^ (2 / ν) * R ^ (-2 : ℝ) *
        (Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) *
          V ^ (-(2 / ν)) * R ^ 2 * (∫ x in ball o R, ‖mgradient I gε x‖ ^ 2 ∂μ +
            R ^ (-2 : ℝ) * ∫ x in ball o R, gε x ^ 2 ∂μ)) =
      Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) * (V ^ (2 / ν) * V ^ (-(2 / ν))) *
        (R ^ (-2 : ℝ) * R ^ (2 : ℕ)) * (∫ x in ball o R, ‖mgradient I gε x‖ ^ 2 ∂μ +
          R ^ (-2 : ℝ) * ∫ x in ball o R, gε x ^ 2 ∂μ) by dsimp only [V, n, ν]; ring,
    hV_cancel, hR_cancel, mul_one, mul_one] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_left (by
    linarith [hgε_grad_bound, mul_le_mul_of_nonneg_left hgε_sq_bound
      (Real.rpow_nonneg hR.le (-2 : ℝ))]) (Real.exp_pos _).le)

private lemma plaplace_moser_eps
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R t ε : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 < α₀)
    (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hκ : 0 ≤ κ) (hR : 0 < R) (hε : 0 < ε)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 → ContMDiffAt I 𝓘(ℝ) 3 w x ∧
      β * (‖mgradient I w x‖ ^ 2) ^ 2 -
        ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
        (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
          (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
          linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : tsupport η ⊆ ball o R) (ht : moserT0 (Module.finrank ℝ E) p β C₁ κ R ≤ t) :
    let n := Module.finrank ℝ E; let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := riemannianVolume I M; let V := μ.real (ball o R); let t₀ := moserT0 n p β C₁ κ R
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2; let fε : M → ℝ := fun y ↦ max (f y - ε) 0
    β * ∫ x in ball o R, f x ^ (α₀ + p / 2) * fε x ^ t * η x ^ 2 ∂μ +
        (moserSobolevC3 p α₀ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
          (∫ x in ball o R,
              |fε x ^ ((α₀ + t - 1) / 2 + p / 4) * η x| ^ (2 * ν / (ν - 2)) ∂μ) ^
            ((ν - 2) / ν) ≤
      (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2 ∂μ +
        (moserSobolevC4 p / t) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2 ∂μ := by
  intro n ν μ V t₀ f fε; have : ProperSpace M := properSpace_of_completeSpace I
  have ht_ge2 : 2 ≤ t := (two_le_moserT0 hR.le).trans ht; have ht_gt1 : 1 < t := by linarith
  have ht_pos : 0 < t := by linarith
  have hα₀_pos : 0 < α₀ := by linarith
  set q := (α₀ + t - 1) / 2 + p / 4; set C₂ := plaplaceEllipticity p
  have hC₂_pos := plaplaceEllipticity_pos hp; set C₃ := moserSobolevC3 p α₀
  set C₄ := moserSobolevC4 p; set C₅ := moserSobolevC5 n p α₀
  set Uε : Set M := {x ∈ ball o R | ε / 2 < f x}; set Kε : Set M := {x ∈ tsupport η | ε ≤ f x}
  set φε : M → ℝ := fun y ↦ fε y ^ t * η y ^ 2; set gε : M → ℝ := fun y ↦ fε y ^ q * η y
  have hf_cont := continuousOn_norm_sq_mgradient isOpen_ball hw₁
  have hUε_open : IsOpen Uε := hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hUε_sub : Uε ⊆ ball o R := fun _ hx ↦ hx.1
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  have hμUε_lt : μ Uε < ⊤ := (measure_mono hUε_sub).trans_lt hμ_ball_lt
  have hpt2 : ∀ x ∈ ball o R, 0 < f x → ContMDiffAt I 𝓘(ℝ) 2 f x :=
    fun x hx hfx ↦ contMDiffAt_two_norm_sq_mgradient (hpt x hx hfx).1
  have hη2_supp : tsupport (fun y ↦ η y ^ 2) ⊆ ball o R :=
    (closure_minimal (fun x hx ↦ subset_tsupport η (Function.mem_support.mpr fun h0 ↦
      Function.mem_support.mp hx (by simp [h0]))) (isClosed_tsupport (f := η))).trans hη_supp
  obtain ⟨hφε_cd, hφε_cs, _, hφε_sub_Kε2, -⟩ :=
    contMDiff_truncPower_mul ht_gt1 hw₁ hpt2 (hη.pow 2) hη2_supp hε
  obtain ⟨_, _, hKε_compact, _, hKε_sub_Uε⟩ :=
    contMDiff_truncPower_mul ht_gt1 hw₁ hpt2 hη hη_supp hε
  have hKε_ball : Kε ⊆ ball o R := fun x hx ↦ hη_supp hx.1
  have hφε_sub_Uε : tsupport φε ⊆ Uε :=
    hφε_sub_Kε2.trans (fun x hx ↦ ⟨hη2_supp hx.1, by linarith [hx.2]⟩)
  set T₁ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2) * fε x ^ t * η x ^ 2
  set T₂ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) *
    (‖mgradient I f x‖ ^ 2 * η x ^ 2)
  set T₃ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2
  set T₄ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 3 / 2) * fε x ^ t * (‖mgradient I f x‖ * η x ^ 2)
  set T₅ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 2) * fε x ^ t *
    (‖mgradient I f x‖ * ‖mgradient I η x‖ * η x)
  set T₆ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2
  have hgf_cont : ContinuousOn (fun y ↦ ‖mgradient I f y‖) Uε := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using (continuousOn_norm_sq_mgradient hUε_open
      (fun x hx ↦ ((hpt2 x hx.1 (by linarith [hx.2])).of_le one_le_two).contMDiffWithinAt)).sqrt
  have hgrad_η_cont := continuous_norm_mgradient hη
  have hfε_ball_cont : ContinuousOn fε (ball o R) :=
    (hf_cont.sub continuousOn_const).sup continuousOn_const
  have hvan_K : ∀ x ∉ Kε, fε x = 0 ∨ η x = 0 := fun x hx ↦ by
    by_cases hx_supp : x ∈ tsupport η
    · left; exact max_eq_right (by linarith [lt_of_not_ge fun hle ↦ hx ⟨hx_supp, hle⟩])
    · right; exact image_eq_zero_of_notMem_tsupport hx_supp
  have hT₁_ball : IntegrableOn T₁ (ball o R) μ := integrableOn_f_rpow_fε_mul isOpen_ball
    hKε_compact hKε_ball hμ_ball_lt hf_cont hfε_ball_cont (fun _ _ ↦ Or.inr (by linarith)) ht_pos
    (hη.continuous.continuousOn.pow 2) fun x hx ↦ by
      rcases hvan_K x hx.2 with h0 | h0; exacts [Or.inl h0, Or.inr (by simp [h0])]
  have hT₃_ball : IntegrableOn T₃ (ball o R) μ := integrableOn_f_rpow_fε_mul isOpen_ball
    hKε_compact hKε_ball hμ_ball_lt hf_cont hfε_ball_cont (fun _ _ ↦ Or.inr (by linarith)) ht_pos
    (hη.continuous.continuousOn.pow 2) fun x hx ↦ by
      rcases hvan_K x hx.2 with h0 | h0; exacts [Or.inl h0, Or.inr (by simp [h0])]
  have hT₆_ball : IntegrableOn T₆ (ball o R) μ := integrableOn_f_rpow_fε_mul isOpen_ball
    hKε_compact hKε_ball hμ_ball_lt hf_cont hfε_ball_cont (fun _ _ ↦ Or.inr (by linarith)) ht_pos
    (hgrad_η_cont.continuousOn.pow 2) fun x hx ↦ by
      by_cases hx_supp : x ∈ tsupport η
      · left; exact max_eq_right (by linarith [lt_of_not_ge fun hle ↦ hx.2 ⟨hx_supp, hle⟩])
      · right; simp [mgradient_eq_zero_of_notMem_tsupport hx_supp]
  have hT₂_Uε : IntegrableOn T₂ Uε μ := integrableOn_f_rpow_fε_mul hUε_open hKε_compact
    hKε_sub_Uε hμUε_lt (hf_cont.mono hUε_sub) (hfε_ball_cont.mono hUε_sub)
    (fun x hx ↦ Or.inl (by linarith [hx.2] : f x ≠ 0)) (by linarith : 0 < t - 1)
    ((hgf_cont.pow 2).mul (hη.continuous.continuousOn.pow 2)) fun x hx ↦ by
      rcases hvan_K x hx.2 with h0 | h0; exacts [Or.inl h0, Or.inr (by simp [h0])]
  have hT₄_Uε : IntegrableOn T₄ Uε μ := integrableOn_f_rpow_fε_mul hUε_open hKε_compact
    hKε_sub_Uε hμUε_lt (hf_cont.mono hUε_sub) (hfε_ball_cont.mono hUε_sub)
    (fun x hx ↦ Or.inl (by linarith [hx.2] : f x ≠ 0)) ht_pos
    (hgf_cont.mul (hη.continuous.continuousOn.pow 2)) fun x hx ↦ by
      rcases hvan_K x hx.2 with h0 | h0; exacts [Or.inl h0, Or.inr (by simp [h0])]
  have hT₅_Uε : IntegrableOn T₅ Uε μ := integrableOn_f_rpow_fε_mul hUε_open hKε_compact
    hKε_sub_Uε hμUε_lt (hf_cont.mono hUε_sub) (hfε_ball_cont.mono hUε_sub)
    (fun x hx ↦ Or.inl (by linarith [hx.2] : f x ≠ 0)) ht_pos
    ((hgf_cont.mul hgrad_η_cont.continuousOn).mul hη.continuous.continuousOn) fun x hx ↦ by
      rcases hvan_K x hx.2 with h0 | h0; exacts [Or.inl h0, Or.inr (by simp [h0])]
  have hT₁_Uε := hT₁_ball.mono_set hUε_sub; have hT₃_Uε := hT₃_ball.mono_set hUε_sub
  have hT₆_Uε := hT₆_ball.mono_set hUε_sub
  have hw_Uε : ContMDiffOn I 𝓘(ℝ) 2 w Uε := fun x hx ↦
    ((hpt x hx.1 (by linarith [hx.2])).1.of_le (by norm_num)).contMDiffWithinAt
  have hgw_Uε : ∀ x ∈ Uε, mgradient I w x ≠ 0 := fun x hx h0 ↦ by
    have : f x = 0 := by simp [f, h0]
    linarith [hx.2]
  have hfα_Uε : ContMDiffOn I 𝓘(ℝ) 2 (fun y ↦ f y ^ α₀) Uε := fun x hx ↦
    (((Real.contDiffAt_rpow_const (n := 2) (x := f x) (p := α₀)
      (Or.inl (by linarith [hx.2] : f x ≠ 0))).contMDiffAt).comp x
      (hpt2 x hx.1 (by linarith [hx.2]))).contMDiffWithinAt
  have hibp := integral_mul_linearizedPLaplaceDiv p hUε_open hw_Uε hgw_Uε hfα_Uε
    hφε_cd hφε_cs hφε_sub_Uε
  obtain ⟨hdiv_int, hflux_int⟩ := plaplace_moser_ibp_integrable p hUε_open hw_Uε hgw_Uε hfα_Uε
    hφε_cd hφε_cs hφε_sub_Uε
  have hpt_both := plaplace_moser_eps_pt hp hα₀ ht_gt1 hε o hpt hη hη_nn
  have hint_lhs : (2 * α₀ * β) * ∫ x in Uε, T₁ x ∂μ -
        (2 * α₀ * ((n : ℝ) - 1) * κ) * ∫ x in Uε, T₃ x ∂μ - (α₀ * C₁) * ∫ x in Uε, T₄ x ∂μ ≤
      ∫ x in Uε, φε x * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x ∂μ := by
    have h12_int : IntegrableOn (fun x ↦ 2 * α₀ * β * T₁ x -
        2 * α₀ * ((n : ℝ) - 1) * κ * T₃ x) Uε μ := (hT₁_Uε.const_mul _).sub (hT₃_Uε.const_mul _)
    have h123_eq : ∫ x in Uε, (2 * α₀ * β * T₁ x - 2 * α₀ * ((n : ℝ) - 1) * κ * T₃ x -
          α₀ * C₁ * T₄ x) ∂μ = (2 * α₀ * β) * ∫ x in Uε, T₁ x ∂μ -
        (2 * α₀ * ((n : ℝ) - 1) * κ) * ∫ x in Uε, T₃ x ∂μ - (α₀ * C₁) * ∫ x in Uε, T₄ x ∂μ := by
      rw [integral_sub h12_int (hT₄_Uε.const_mul _), integral_sub (hT₁_Uε.const_mul _)
        (hT₃_Uε.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
    rw [← h123_eq]
    exact setIntegral_mono_on (h12_int.sub (hT₄_Uε.const_mul _)) hdiv_int hUε_open.measurableSet
      fun x hx ↦ (hpt_both x hx).1
  have hint_rhs : ∫ x in Uε, -inner ℝ (linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α₀) x)
        (mgradient I φε x) ∂μ ≤
      -(α₀ * C₂ * t) * ∫ x in Uε, T₂ x ∂μ + (2 * α₀ * (p + 1)) * ∫ x in Uε, T₅ x ∂μ := by
    have h1 := setIntegral_mono_const_add_const (a := 1) (b := -(α₀ * C₂ * t))
      (c := 2 * α₀ * (p + 1)) hUε_open.measurableSet hflux_int hT₂_Uε hT₅_Uε fun x hx ↦ by
        simpa only [one_mul] using (hpt_both x hx).2
    rwa [one_mul] at h1
  have hibp_neg : ∫ x in Uε, φε x * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x ∂μ =
      ∫ x in Uε, -inner ℝ (linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α₀) x)
        (mgradient I φε x) ∂μ := by rw [hibp, integral_neg]
  have hint_comb : 2 * β * ∫ x in Uε, T₁ x ∂μ + C₂ * t * ∫ x in Uε, T₂ x ∂μ ≤
      2 * ((n : ℝ) - 1) * κ * ∫ x in Uε, T₃ x ∂μ + C₁ * ∫ x in Uε, T₄ x ∂μ +
        2 * (p + 1) * ∫ x in Uε, T₅ x ∂μ := le_of_mul_le_mul_left (by linarith) hα₀_pos
  have hC₁_absorb : C₁ ^ 2 / (C₂ * t) ≤ β := by
    have hle : C₁ ^ 2 / (C₂ * β) ≤ t :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans
        ((moserT0Coeff_le_moserT0 hR.le).trans ht)
    rw [div_le_iff₀ (mul_pos hC₂_pos ht_pos)]
    linarith [(div_le_iff₀ (mul_pos hC₂_pos hβ)).mp hle]
  have hC₁_int : C₁ * ∫ x in Uε, T₄ x ∂μ ≤
      (C₂ * t / 4) * ∫ x in Uε, T₂ x ∂μ + β * ∫ x in Uε, T₁ x ∂μ := by
    have h1 := setIntegral_mono_const_add_const (a := C₁) (b := C₂ * t / 4)
      (c := C₁ ^ 2 / (C₂ * t)) hUε_open.measurableSet hT₄_Uε hT₂_Uε hT₁_Uε fun x hx ↦ by
        have hfx_pos : 0 < f x := by linarith [hx.2]
        have hy := young_weighted_rpow (K := C₁) (g := ‖mgradient I f x‖)
          (u := η x) (v := η x) (p₁ := (α₀ + p / 2 - 2) / 2) (p₂ := (α₀ + p / 2 - 1) / 2)
          hfx_pos (le_max_right _ _) (max_le (by linarith : f x - ε ≤ f x) hfx_pos.le)
          (by positivity : 0 < C₂ * t / 4) ht_gt1 hC₁
        rw [show 4 * (C₂ * t / 4) = C₂ * t by ring,
          show (α₀ + p / 2 - 2) / 2 + (α₀ + p / 2 - 1) / 2 = α₀ + p / 2 - 3 / 2 by ring,
          show 2 * ((α₀ + p / 2 - 2) / 2) = α₀ + p / 2 - 2 by ring,
          show 2 * ((α₀ + p / 2 - 1) / 2) + 1 = α₀ + p / 2 by ring] at hy
        exact (by simp only [T₄]; ring : C₁ * T₄ x = _).trans_le
          (hy.trans_eq (by simp only [T₁, T₂]; ring))
    have hT₁_nn : 0 ≤ ∫ x in Uε, T₁ x ∂μ := setIntegral_nonneg hUε_open.measurableSet fun x _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hC₁_absorb hT₁_nn]
  have hp1_int : 2 * (p + 1) * ∫ x in Uε, T₅ x ∂μ ≤
      (C₂ * t / 4) * ∫ x in Uε, T₂ x ∂μ + (4 * (p + 1) ^ 2 / (C₂ * t)) * ∫ x in Uε, T₆ x ∂μ :=
    setIntegral_mono_const_add_const (a := 2 * (p + 1)) (b := C₂ * t / 4)
      (c := 4 * (p + 1) ^ 2 / (C₂ * t)) hUε_open.measurableSet hT₅_Uε hT₂_Uε hT₆_Uε fun x hx ↦ by
      have hfx_pos : 0 < f x := by linarith [hx.2]
      have hy := young_weighted_rpow (K := 2 * (p + 1)) (g := ‖mgradient I f x‖)
        (u := η x) (v := ‖mgradient I η x‖) (p₁ := (α₀ + p / 2 - 2) / 2)
        (p₂ := (α₀ + p / 2 - 2) / 2) hfx_pos (le_max_right _ _)
        (max_le (by linarith : f x - ε ≤ f x) hfx_pos.le) (by positivity : 0 < C₂ * t / 4)
        ht_gt1 (by positivity)
      rw [show 4 * (C₂ * t / 4) = C₂ * t by ring,
        show (2 * (p + 1)) ^ 2 / (C₂ * t) = 4 * (p + 1) ^ 2 / (C₂ * t) by ring,
        show (α₀ + p / 2 - 2) / 2 + (α₀ + p / 2 - 2) / 2 = α₀ + p / 2 - 2 by ring,
        show 2 * ((α₀ + p / 2 - 2) / 2) = α₀ + p / 2 - 2 by ring,
        show α₀ + p / 2 - 2 + 1 = α₀ + p / 2 - 1 by ring] at hy
      exact (by simp only [T₅]; ring : 2 * (p + 1) * T₅ x = _).trans_le
        (hy.trans_eq (by simp only [T₂, T₆]; ring))
  have hvan_Uε : ∀ x ∈ ball o R \ Uε, fε x ^ t = 0 := fun x hx ↦ by
    have hle : f x ≤ ε / 2 := not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩
    simp [fε, max_eq_right (by linarith : f x - ε ≤ 0), Real.zero_rpow ht_pos.ne']
  have hT₁_eq := (setIntegral_eq_of_subset_open hUε_open isOpen_ball hUε_sub hT₁_ball
    fun x hx ↦ by simp [T₁, hvan_Uε x hx]).symm
  have hT₃_eq := (setIntegral_eq_of_subset_open hUε_open isOpen_ball hUε_sub hT₃_ball
    fun x hx ↦ by simp [T₃, hvan_Uε x hx]).symm
  have hT₆_eq := (setIntegral_eq_of_subset_open hUε_open isOpen_ball hUε_sub hT₆_ball
    fun x hx ↦ by simp [T₆, hvan_Uε x hx]).symm
  have hstep2 : β * ∫ x in ball o R, T₁ x ∂μ + (C₂ * t / 2) * ∫ x in Uε, T₂ x ∂μ ≤
      2 * ((n : ℝ) - 1) * κ * ∫ x in ball o R, T₃ x ∂μ +
        (4 * (p + 1) ^ 2 / (C₂ * t)) * ∫ x in ball o R, T₆ x ∂μ := by
    rw [← hT₁_eq, ← hT₃_eq, ← hT₆_eq]; linarith
  have hsob := plaplace_moser_eps_sobolev hn hp hα₀ hκ hR hε ht_ge2 hRic o hw₁ hpt2 hη
    hη_supp hT₂_Uε hT₃_ball hT₆_ball
  dsimp only at hsob; have hC₃_pos : 0 < C₃ := moserSobolevC3_pos hp hα₀
  have hexp_le :
      Real.exp (-t₀) * Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hc₁_le : saloffCosteExpConst n ≤ moserT0Coeff n p β C₁ :=
      (by linarith : saloffCosteExpConst n ≤ saloffCosteExpConst n + 1).trans (le_max_left _ _)
    have hmul : saloffCosteExpConst n * (1 + Real.sqrt κ * R) ≤ t₀ := by
      dsimp only [t₀]; rw [moserT0_def]; exact mul_le_mul_of_nonneg_right hc₁_le (by positivity)
    linarith
  have hT₂_int_nn : 0 ≤ ∫ x in Uε, T₂ x ∂μ := setIntegral_nonneg hUε_open.measurableSet fun x _ ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hT₃_int_nn : 0 ≤ ∫ x in ball o R, T₃ x ∂μ := setIntegral_nonneg isOpen_ball.measurableSet
    fun x _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
  have hT₆_int_nn : 0 ≤ ∫ x in ball o R, T₆ x ∂μ := setIntegral_nonneg isOpen_ball.measurableSet
    fun x _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
  have hsob_scaled : (C₃ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
      (∫ x in ball o R, |gε x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      (C₃ / t) * (2 * q ^ 2 * ∫ x in Uε, T₂ x ∂μ + 2 * ∫ x in ball o R, T₆ x ∂μ +
        R ^ (-2 : ℝ) * ∫ x in ball o R, T₃ x ∂μ) := by
    have h1 := mul_le_mul_of_nonneg_left hsob (by positivity : 0 ≤ (C₃ / t) * Real.exp (-t₀))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le
      (by positivity : 0 ≤ C₃ / t)) (by positivity : 0 ≤ 2 * q ^ 2 * ∫ x in Uε, T₂ x ∂μ +
        2 * ∫ x in ball o R, T₆ x ∂μ + R ^ (-2 : ℝ) * ∫ x in ball o R, T₃ x ∂μ)
    rw [mul_one] at h2
    calc (C₃ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
          (∫ x in ball o R, |gε x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν)
        = (C₃ / t) * Real.exp (-t₀) * (V ^ (2 / ν) * R ^ (-2 : ℝ) *
            (∫ x in ball o R, |gε x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν)) := by ring
      _ ≤ (C₃ / t) * Real.exp (-t₀) * (Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) *
            (2 * q ^ 2 * ∫ x in Uε, T₂ x ∂μ + 2 * ∫ x in ball o R, T₆ x ∂μ +
              R ^ (-2 : ℝ) * ∫ x in ball o R, T₃ x ∂μ)) := h1
      _ = (C₃ / t) * (Real.exp (-t₀) * Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R))) *
            (2 * q ^ 2 * ∫ x in Uε, T₂ x ∂μ + 2 * ∫ x in ball o R, T₆ x ∂μ +
              R ^ (-2 : ℝ) * ∫ x in ball o R, T₃ x ∂μ) := by ring
      _ ≤ _ := h2
  have hstep1 := mul_le_mul_of_nonneg_right (moserT2_coeff_le hp hα₀ (by linarith : 1 ≤ t))
    hT₂_int_nn
  have hstep3 := mul_le_mul_of_nonneg_right (moserSobolevC5_coeff_le hn hp hα₀ hκ hR ht)
    hT₃_int_nn
  have hstep4 := mul_le_mul_of_nonneg_right (moserSobolevC4_coeff_le hp hα₀ ht_pos) hT₆_int_nn
  change (C₃ / t) * (2 * q ^ 2) * ∫ x in Uε, T₂ x ∂μ ≤ (C₂ * t / 2) * ∫ x in Uε, T₂ x ∂μ at hstep1
  change (2 * ((n : ℝ) - 1) * κ + (C₃ / t) * R ^ (-2 : ℝ)) * ∫ x in ball o R, T₃ x ∂μ ≤
    (C₅ * t₀ ^ 2 / R ^ 2) * ∫ x in ball o R, T₃ x ∂μ at hstep3
  change (4 * (p + 1) ^ 2 / (C₂ * t) + 2 * (C₃ / t)) * ∫ x in ball o R, T₆ x ∂μ ≤
    (C₄ / t) * ∫ x in ball o R, T₆ x ∂μ at hstep4
  have hmain : β * ∫ x in ball o R, T₁ x ∂μ + (C₃ / t) * Real.exp (-t₀) * V ^ (2 / ν) *
      R ^ (-2 : ℝ) * (∫ x in ball o R, |gε x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      (C₅ * t₀ ^ 2 / R ^ 2) * ∫ x in ball o R, T₃ x ∂μ + (C₄ / t) * ∫ x in ball o R, T₆ x ∂μ :=
    by linarith
  simpa only [T₁, T₃, T₆, gε, q, C₃, C₄, C₅] using hmain

omit [CompleteSpace M] [LindelofSpace M] in
private lemma tendsto_integral_f_rpow_fε_mul
    {μ : Measure M} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hμU : μ U < ⊤) {f : M → ℝ} (hf : ContinuousOn f U) (hf_nn : ∀ x, 0 ≤ f x)
    {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)))
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {h : M → ℝ} (hh_cont : ContinuousOn h U)
    (hh_van : ∀ x ∈ U \ K, h x = 0) :
    let fε : ℕ → M → ℝ := fun m y ↦ max (f y - ε m) 0
    Tendsto (fun m ↦ ∫ x in U, f x ^ r * fε m x ^ t * h x ^ 2 ∂μ)
      atTop (𝓝 (∫ x in U, f x ^ (r + t) * h x ^ 2 ∂μ)) := by
  intro fε
  have hdom := integrableOn_of_continuousOn_compact_support hU hK hKU hμU
    ((hf.rpow_const fun _ _ ↦ Or.inr (add_pos hr ht).le).mul (hh_cont.pow 2))
    fun x hx ↦ by simp [hh_van x hx]
  have haes : ∀ m, AEStronglyMeasurable (fun x ↦ f x ^ r * fε m x ^ t * h x ^ 2)
      (μ.restrict U) := fun m ↦
    (((hf.rpow_const fun _ _ ↦ Or.inr hr.le).mul (((hf.sub continuousOn_const).sup
      continuousOn_const).rpow_const fun _ _ ↦ Or.inr ht.le)).mul
      (hh_cont.pow 2)).aestronglyMeasurable hU.measurableSet
  refine tendsto_integral_of_dominated_convergence _ haes hdom (fun m ↦
    Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hnn : 0 ≤ fε m x := le_max_right _ _
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hf_nn x) _)
      (Real.rpow_nonneg hnn _)) (sq_nonneg _))]
    have hpow : f x ^ r * fε m x ^ t ≤ f x ^ (r + t) := by
      rw [← rpow_mul_rpow_eq_add_nonneg (hf_nn x) hr ht]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hnn (max_le (by linarith [hε_pos m]) (hf_nn x)) ht.le)
        (Real.rpow_nonneg (hf_nn x) _)
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  · have hfε_lim : Tendsto (fun m ↦ fε m x) atTop (𝓝 (f x)) := by
      have h1 := ((tendsto_const_nhds (x := f x)).sub hε_lim).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [sub_zero, max_eq_left (hf_nn x)] at h1
    have h2 := ((hfε_lim.rpow_const (Or.inr ht.le)).const_mul (f x ^ r)).mul_const (h x ^ 2)
    rwa [rpow_mul_rpow_eq_add_nonneg (hf_nn x) hr ht] at h2

/-- **Unified local integral Sobolev inequality** for `p`-Bochner subsolutions on geodesic
balls. -/
theorem plaplace_moser_integral_ineq
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R t : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 < α₀) (hβ : 0 < β) (hC₁ : 0 ≤ C₁)
    (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : tsupport η ⊆ ball o R) (ht : moserT0 (Module.finrank ℝ E) p β C₁ κ R ≤ t) :
    let n := Module.finrank ℝ E; let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := riemannianVolume I M; let V := μ.real (ball o R)
    let t₀ := moserT0 n p β C₁ κ R; let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    β * ∫ x in ball o R, f x ^ (α₀ + p / 2 + t) * η x ^ 2 ∂μ +
        (moserSobolevC3 p α₀ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
          (∫ x in ball o R,
              (f x ^ ((α₀ + t - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)) ∂μ) ^
            ((ν - 2) / ν) ≤
      (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 + t - 1) * η x ^ 2 ∂μ +
        (moserSobolevC4 p / t) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 + t - 1) * ‖mgradient I η x‖ ^ 2 ∂μ := by
  intro n ν μ V t₀ f; have : ProperSpace M := properSpace_of_completeSpace I
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have ht₀_ge2 : 2 ≤ t₀ := two_le_moserT0 hR.le; have ht_pos : 0 < t := by linarith
  set q : ℝ := (α₀ + t - 1) / 2 + p / 4; have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hf_cont := continuousOn_norm_sq_mgradient isOpen_ball hw₁
  have hgrad_η_cont := continuous_norm_mgradient hη
  have hKη_compact := (isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport (f := η))
    (hη_supp.trans ball_subset_closedBall)
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  set ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹; set fε : ℕ → M → ℝ := fun m y ↦ max (f y - ε m) 0
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa only [ε, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) atTop (𝓝 0))
  have hvan_η : ∀ x ∈ ball o R \ tsupport η, η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport hx.2
  have hvan_gη : ∀ x ∈ ball o R \ tsupport η, ‖mgradient I η x‖ = 0 := fun x hx ↦ by
    rw [mgradient_eq_zero_of_notMem_tsupport hx.2, norm_zero]
  have hlim1 := tendsto_integral_f_rpow_fε_mul isOpen_ball hKη_compact hη_supp hμ_ball_lt
    hf_cont (fun _ ↦ sq_nonneg _) hε_pos hε_lim (by linarith : 0 < α₀ + p / 2) ht_pos
    hη.continuous.continuousOn hvan_η
  have hlim3 := tendsto_integral_f_rpow_fε_mul isOpen_ball hKη_compact hη_supp hμ_ball_lt
    hf_cont (fun _ ↦ sq_nonneg _) hε_pos hε_lim (by linarith : 0 < α₀ + p / 2 - 1) ht_pos
    hη.continuous.continuousOn hvan_η
  rw [show α₀ + p / 2 - 1 + t = α₀ + p / 2 + t - 1 by ring] at hlim3
  have hlim4 := tendsto_integral_f_rpow_fε_mul isOpen_ball hKη_compact hη_supp hμ_ball_lt
    hf_cont (fun _ ↦ sq_nonneg _) hε_pos hε_lim (by linarith : 0 < α₀ + p / 2 - 1) ht_pos
    hgrad_η_cont.continuousOn hvan_gη
  rw [show α₀ + p / 2 - 1 + t = α₀ + p / 2 + t - 1 by ring] at hlim4
  have hsob_exp_pos : 0 < 2 * ν / (ν - 2) := div_pos (by linarith) (by linarith)
  have hdom2 := integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp
    hμ_ball_lt (((hf_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul
      hη.continuous.continuousOn).rpow_const fun _ _ ↦ Or.inr hsob_exp_pos.le)
    fun x hx ↦ by simp [hvan_η x hx, Real.zero_rpow hsob_exp_pos.ne']
  have haes2 : ∀ m, AEStronglyMeasurable
      (fun x ↦ |fε m x ^ q * η x| ^ (2 * ν / (ν - 2))) (μ.restrict (ball o R)) :=
    fun m ↦ (((((hf_cont.sub continuousOn_const).sup continuousOn_const).rpow_const
      fun _ _ ↦ Or.inr hq_pos.le).mul hη.continuous.continuousOn).abs.rpow_const
        fun _ _ ↦ Or.inr hsob_exp_pos.le).aestronglyMeasurable isOpen_ball.measurableSet
  have hlim2_int : Tendsto (fun m ↦ ∫ x in ball o R, |fε m x ^ q * η x| ^ (2 * ν / (ν - 2)) ∂μ)
      atTop (𝓝 (∫ x in ball o R, (f x ^ q * η x) ^ (2 * ν / (ν - 2)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ haes2 hdom2 (fun m ↦
      Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hfε_nn : 0 ≤ fε m x := le_max_right _ _
      have hnn : 0 ≤ fε m x ^ q * η x := mul_nonneg (Real.rpow_nonneg hfε_nn _) (hη_nn x)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg hnn]
      exact Real.rpow_le_rpow hnn (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hfε_nn (max_le (by linarith [hε_pos m]) (sq_nonneg _)) hq_pos.le)
        (hη_nn x)) hsob_exp_pos.le
    · have hfε_lim : Tendsto (fun m ↦ fε m x) atTop (𝓝 (f x)) := by
        have h1 := ((tendsto_const_nhds (x := f x)).sub hε_lim).max
          (tendsto_const_nhds (x := (0 : ℝ)))
        rwa [sub_zero, max_eq_left (sq_nonneg (‖mgradient I w x‖))] at h1
      have h1 := (((hfε_lim.rpow_const (Or.inr hq_pos.le)).mul_const (η x)).abs.rpow_const
        (Or.inr hsob_exp_pos.le))
      rwa [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (hη_nn x))] at h1
  have hlim2 := hlim2_int.rpow_const (p := (ν - 2) / ν)
    (Or.inr (div_nonneg (by linarith) (by linarith)))
  exact le_of_tendsto_of_tendsto'
    ((hlim1.const_mul β).add
      (hlim2.const_mul ((moserSobolevC3 p α₀ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ))))
    ((hlim3.const_mul (moserSobolevC5 n p α₀ * t₀ ^ 2 / R ^ 2)).add
      (hlim4.const_mul (moserSobolevC4 p / t)))
    fun m ↦
      plaplace_moser_eps hn hp hα₀ hβ hC₁ hκ hR (hε_pos m) hRic o hw₁ hpt hη hη_nn hη_supp ht

end IntegralInequality

/-! ### 4. Concrete Euclidean Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness for `plaplace_moser_integral_ineq` on
`EuclideanSpace ℝ (Fin 2)` using `w(x) = (1 / 2) * ‖x‖²` with `p = 2`, `α₀ = 2`, `β = 1`,
`C₁ = 0`, `κ = 0`, `o = 0`, `R = 1`, and a smooth radial cutoff `η` equal to `1` on
`closedBall 0 (1 / 2)`. -/
theorem plaplace_moser_integral_ineq_euclideanSpace_witness :
    let I₂ := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ TangentSpace I₂ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₂) (n := ∞)
    let μ := riemannianVolume I₂ (EuclideanSpace ℝ (Fin 2))
    let V := μ.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    let t₀ := moserT0Coeff 2 2 1 0
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖mgradient I₂ w y‖ ^ 2
    let x₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i ↦ if i = 0 then (1 / 4 : ℝ) else 0)
    ∃ η : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContMDiff I₂ 𝓘(ℝ) 1 η ∧ (∀ x, 0 ≤ η x) ∧
      tsupport η ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧ η x₁ = 1 ∧ 0 < f x₁ ∧
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ^ (t₀ + 3) * η x ^ 2 ∂μ +
          (moserSobolevC3 2 2 / t₀) * Real.exp (-t₀) * V ^ ((1 : ℝ) / 2) *
            (∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
                (f x ^ ((t₀ + 2) / 2) * η x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
        moserSobolevC5 2 2 2 * t₀ ^ 2 *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ^ (t₀ + 2) * η x ^ 2 ∂μ +
          (moserSobolevC4 2 / t₀) *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
              f x ^ (t₀ + 2) * ‖mgradient I₂ η x‖ ^ 2 ∂μ := by
  intro I₂ _ μ V t₀ w f x₁
  have hgrad_norm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖mgradient I₂ w y‖ = ‖y‖ := fun y ↦ by
    rw [show w = (1 / 2 : ℝ) • fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 from rfl,
      mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_mgradient_eq_norm_gradient_of_eq rfl]
    have hg : gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) y = (2 : ℝ) • y := by
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ y) y := by
        simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id y).norm_sq
      rw [gradient, hfd.fderiv]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
      ext v; simp [InnerProductSpace.toDual_apply_apply, two_smul]
    rw [hg, norm_smul, Real.norm_ofNat]; ring
  have hx₁_norm : ‖x₁‖ = 1 / 4 := by
    have hsq : ‖x₁‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by simp [x₁, EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg x₁]
  have hx₁_ball : x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball, dist_zero_right, hx₁_norm]; norm_num
  have hx₁_cb : x₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right, hx₁_norm]; norm_num
  have hpos_x₁ : 0 < f x₁ := by dsimp only [f]; rw [hgrad_norm, hx₁_norm]; norm_num
  have hw_smooth : ContMDiff I₂ 𝓘(ℝ) ∞ w :=
    ((contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_norm_sq ℝ)).contMDiff
  have hRic : ∀ (x : EuclideanSpace ℝ (Fin 2)) (V : TangentSpace I₂ x),
      -(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (0 : ℝ)) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I₂ (EuclideanSpace ℝ (Fin 2))).ricciTensor x V V := fun x V ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x]; simp
  have hpt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < ‖mgradient I₂ w x‖ ^ 2 →
      ContMDiffAt I₂ 𝓘(ℝ) 3 w x ∧
        (1 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (0 : ℝ) *
            (‖mgradient I₂ w x‖ ^ 2) -
          ((0 : ℝ) / 2) * ‖mgradient I₂ (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x‖ *
            (‖mgradient I₂ w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I₂ w x‖ ^ 2) ^ (2 - (2 : ℝ) - (2 : ℝ) / 2) / (2 * (2 : ℝ)) *
            linearizedPLaplaceDiv I₂ 2 w (fun y ↦ (‖mgradient I₂ w y‖ ^ 2) ^ (2 : ℝ)) x := by
    intro x hx hfx_pos
    refine ⟨(hw_smooth.of_le (by simp)).contMDiffAt, ?_⟩
    have hgw_ne : mgradient I₂ w x ≠ 0 := by intro h0; simp [h0] at hfx_pos
    have hnorm_cd2 : ContMDiff I₂ 𝓘(ℝ) 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) :=
      (contDiff_norm_sq ℝ).contMDiff
    have hΔp : pLaplaceBeltrami I₂ 2 w = fun _ ↦ (2 : ℝ) := by
      ext y
      rw [pLaplaceBeltrami_two, show w = (1 / 2 : ℝ) • fun z ↦ ‖z‖ ^ 2 from rfl,
        laplaceBeltrami_smul I₂ (1 / 2 : ℝ) hnorm_cd2 y,
        laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]; norm_num
    have hdiv_ge := div_two_mul_alpha_linearizedPLaplaceDiv_ge (I := I₂) (p := 2) (α := 2)
      (by simp) (by norm_num) (by norm_num)
      (fun h ↦ Set.notMem_empty x
        (ModelWithCorners.Boundaryless.boundary_eq_empty
          (I := I₂) (M := EuclideanSpace ℝ (Fin 2)) ▸ h))
      ((hw_smooth.of_le (by simp)).contMDiffAt) hgw_ne
    dsimp only at hdiv_ge
    rw [hΔp, mgradient_const, Pi.zero_apply, inner_zero_left, mul_zero, add_zero,
      ricciTensor_leviCivitaConnection_model_space x,
      show (0 : TangentSpace I₂ x →ₗ[ℝ] TangentSpace I₂ x →ₗ[ℝ] ℝ) = 0 from rfl] at hdiv_ge
    simp only [LinearMap.zero_apply, add_zero, finrank_euclideanSpace_fin] at hdiv_ge
    norm_num at hdiv_ge ⊢
    set A := normalizedHessianGrad I₂ w x
    have h3 : 3 ≤ 3 * A ^ 2 + (2 - A) ^ 2 := by nlinarith [sq_nonneg (2 * A - 1)]
    have hnorm_lt : ‖mgradient I₂ w x‖ ^ 2 ≤ 1 := by
      rw [hgrad_norm]; nlinarith [norm_nonneg x, mem_ball.mp hx, dist_zero_right x]
    nlinarith [sq_nonneg (‖mgradient I₂ w x‖ ^ 2)]
  obtain ⟨η, hη_smooth, _, hη_01, hη_one, hη_supp, -⟩ :=
    exists_smooth_radial_bump_ball (I := I₂) (0 : EuclideanSpace ℝ (Fin 2))
      (r₁ := 1 / 2) (r₂ := 1) (by norm_num)
  have hη_cd : ContMDiff I₂ 𝓘(ℝ) 1 η := hη_smooth.of_le (by simp)
  have hη_nn : ∀ x, 0 ≤ η x := fun x ↦ (hη_01 x).1
  have hineq := plaplace_moser_integral_ineq (I := I₂) (by simp) (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (3 / 2 : ℝ) < 2) zero_lt_one le_rfl le_rfl zero_lt_one hRic 0
    ((hw_smooth.of_le (by simp)).contMDiffOn) hpt hη_cd hη_nn hη_supp
    (by rw [finrank_euclideanSpace_fin, moserT0_zero_kappa])
  dsimp only at hineq
  simp only [finrank_euclideanSpace_fin, saloffCosteDim_two, Nat.cast_ofNat,
    moserT0_zero_kappa, Real.one_rpow, mul_one, one_mul, one_pow, div_one] at hineq
  change ∫ x in ball 0 1, f x ^ (2 + (2 : ℝ) / 2 + t₀) * η x ^ 2 ∂μ +
      (moserSobolevC3 2 2 / t₀) * Real.exp (-t₀) * V ^ ((2 : ℝ) / 4) *
        (∫ x in ball 0 1,
            (f x ^ ((2 + t₀ - 1) / 2 + (2 : ℝ) / 4) * η x) ^ ((2 : ℝ) * 4 / (4 - 2)) ∂μ) ^
          (((4 : ℝ) - 2) / 4) ≤
    moserSobolevC5 2 2 2 * t₀ ^ 2 *
        ∫ x in ball 0 1, f x ^ (2 + (2 : ℝ) / 2 + t₀ - 1) * η x ^ 2 ∂μ +
      (moserSobolevC4 2 / t₀) *
        ∫ x in ball 0 1, f x ^ (2 + (2 : ℝ) / 2 + t₀ - 1) * ‖mgradient I₂ η x‖ ^ 2 ∂μ at hineq
  rw [show (2 : ℝ) + 2 / 2 + t₀ - 1 = t₀ + 2 by ring,
    show (2 : ℝ) + 2 / 2 + t₀ = t₀ + 3 by ring,
    show (2 + t₀ - 1) / 2 + (2 : ℝ) / 4 = (t₀ + 2) / 2 by ring,
    show (2 : ℝ) / 4 = (1 : ℝ) / 2 by norm_num,
    show ((4 : ℝ) - 2) / 4 = (1 : ℝ) / 2 by norm_num,
    show (2 : ℝ) * 4 / (4 - 2) = 4 by norm_num] at hineq
  exact ⟨η, hη_cd, hη_nn, hη_supp, hx₁_ball, hη_one x₁ hx₁_cb, hpos_x₁, hineq⟩

end Witness

end Manifold

end
