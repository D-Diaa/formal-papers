/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.EnclosureMethod.YukawaKernel

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Concentric Shell Yukawa Moment Differences and Quadratic Shell Potentials

Taking differences of radial Yukawa ball moments across concentric balls `ball p R₂` and
`ball p R₁` (`0 ≤ r ≤ R₁ ≤ R₂`) cancels the local polynomial terms in `r`, yielding exact
rank-one multiples of `sinhOverRadius τ r`.

## Main declarations

* `PaperLib.EnclosureMethod.yukawaShellMoment`: concentric shell radial moment difference
  `yukawaBallMoment τ R₂ j r - yukawaBallMoment τ R₁ j r`, linked to the 3D annulus potential via
  `yukawaVolumePotential_annulus_pow`.
* `PaperLib.EnclosureMethod.yukawaBoundaryPoly`, `PaperLib.EnclosureMethod.yukawaBoundaryFactor`:
  boundary polynomial-exponential factor `P_j(τ, R)`, with two-step recurrence
  `yukawaBoundaryFactor_add_two`, closed forms `yukawaBoundaryFactor_zero` through
  `yukawaBoundaryFactor_four`, and outer-shell exponential decay
  `tendsto_pow_mul_exp_mul_yukawaBoundaryFactor_atTop`.
* `PaperLib.EnclosureMethod.yukawaShellMoment_eq_mul_sinhOverRadius`: exact rank-one factorization
  of `τ ^ 2 * yukawaShellMoment τ R₁ R₂ j r` for all `j : ℕ`, specialized to `j = 0, 1, 2, 3, 4`.
* `PaperLib.EnclosureMethod.quadraticShellAmplitude`,
  `PaperLib.EnclosureMethod.quadraticShellPotential_eq`,
  `PaperLib.EnclosureMethod.tendsto_cubic_mul_quadraticShellAmplitude_atTop`: exact rank-one
  factorization and `-R₁ * (R₂ - R₁)` asymptotic limit for the 3D quadratic shell Yukawa potential.

## References

* V. Isakov, *Inverse Problems for Partial Differential Equations*, Springer, 1998.
  DOI: `10.1007/978-1-4899-0030-2`.
* M. Ikehata, *The Herglotz wave function, the Vekua transform and the enclosure method*,
  Hiroshima Mathematical Journal (2005). DOI: `10.32917/hmj/1150998324`.
* M. Ikehata, *An inverse source problem for the heat equation and the enclosure method*,
  Inverse Problems (2006). DOI: `10.1088/0266-5611/23/1/009`.
* M. Ikehata and M. Kawashita, *The enclosure method for the heat equation*,
  Inverse Problems (2009). DOI: `10.1088/0266-5611/25/7/075005`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped Nat

namespace PaperLib.EnclosureMethod

/-! ### Concentric shell Yukawa moment differences -/

/-- Concentric shell radial Yukawa moment difference `v_j(r; τ, R₂) - v_j(r; τ, R₁)`. -/
def yukawaShellMoment (τ R₁ R₂ : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  yukawaBallMoment τ R₂ j r - yukawaBallMoment τ R₁ j r

/-- Unfolding lemma for `PaperLib.EnclosureMethod.yukawaShellMoment`. -/
theorem yukawaShellMoment_def (τ R₁ R₂ : ℝ) (j : ℕ) (r : ℝ) :
    yukawaShellMoment τ R₁ R₂ j r = yukawaBallMoment τ R₂ j r - yukawaBallMoment τ R₁ j r := by rfl

@[simp, grind =]
theorem yukawaShellMoment_self (τ R : ℝ) (j : ℕ) (r : ℝ) : yukawaShellMoment τ R R j r = 0 := by
  simp [yukawaShellMoment_def]

/-- Three-dimensional annulus Yukawa potential of `y ↦ ‖y - p‖ ^ j` reduces to
`yukawaShellMoment τ R₁ R₂ j ‖x - p‖`. -/
theorem yukawaVolumePotential_annulus_pow {τ R₁ R₂ : ℝ} (hτ : 0 < τ) (hR₁ : 0 ≤ R₁)
    (hR : R₁ ≤ R₂) (p x : EuclideanSpace ℝ (Fin 3)) (j : ℕ) :
    yukawaVolumePotential τ (Metric.ball p R₂ \ Metric.ball p R₁) (fun y ↦ ‖y - p‖ ^ j) x =
      yukawaShellMoment τ R₁ R₂ j ‖x - p‖ := by
  rw [yukawaVolumePotential_annulus_radial hτ.le hR p x (continuous_pow j).continuousOn,
    yukawaVolumePotential_ball_pow hτ (hR₁.trans hR) p x j,
    yukawaVolumePotential_ball_pow hτ hR₁ p x j, yukawaShellMoment_def]

/-- Two-step recurrence for concentric shell Yukawa moment differences on `0 ≤ r ≤ R₁ ≤ R₂`. -/
theorem yukawaShellMoment_recurrence {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hr₁ : r ≤ R₁)
    (hR : R₁ ≤ R₂) (j : ℕ) :
    τ ^ 2 * yukawaShellMoment τ R₁ R₂ (j + 2) r =
      ((j + 2 : ℝ) * (j + 3 : ℝ)) * yukawaShellMoment τ R₁ R₂ j r -
        ((R₂ + (j + 3 : ℝ) / τ) * R₂ ^ (j + 2) * Real.exp (-τ * R₂) -
          (R₁ + (j + 3 : ℝ) / τ) * R₁ ^ (j + 2) * Real.exp (-τ * R₁)) *
          sinhOverRadius τ r := by
  have h1 := yukawaBallMoment_recurrence hτ hr hr₁ j
  have h2 := yukawaBallMoment_recurrence hτ hr (hr₁.trans hR) j
  simp only [yukawaShellMoment_def]
  linarith

/-! ### Boundary polynomial-exponential factors -/

/-- The `j`-th Yukawa boundary polynomial coefficient
`∑ m ∈ Finset.range (j + 2), ((j + 1)! / (j + 1 - m)!) * R ^ (j + 1 - m) / τ ^ m`. -/
def yukawaBoundaryPoly (τ R : ℝ) (j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (j + 2),
    (((j + 1)! / (j + 1 - m)! : ℕ) : ℝ) * R ^ (j + 1 - m) / τ ^ m

/-- Unfolding lemma for `PaperLib.EnclosureMethod.yukawaBoundaryPoly`. -/
theorem yukawaBoundaryPoly_def (τ R : ℝ) (j : ℕ) :
    yukawaBoundaryPoly τ R j =
      ∑ m ∈ Finset.range (j + 2),
        (((j + 1)! / (j + 1 - m)! : ℕ) : ℝ) * R ^ (j + 1 - m) / τ ^ m := by rfl

/-- The `j`-th Yukawa boundary factor `P_j(τ, R) = yukawaBoundaryPoly τ R j * exp (-τ * R)`. -/
def yukawaBoundaryFactor (τ R : ℝ) (j : ℕ) : ℝ :=
  yukawaBoundaryPoly τ R j * Real.exp (-τ * R)

/-- Unfolding lemma for `PaperLib.EnclosureMethod.yukawaBoundaryFactor`. -/
theorem yukawaBoundaryFactor_def (τ R : ℝ) (j : ℕ) :
    yukawaBoundaryFactor τ R j = yukawaBoundaryPoly τ R j * Real.exp (-τ * R) := by rfl

@[simp, grind =]
theorem yukawaBoundaryPoly_zero (τ R : ℝ) : yukawaBoundaryPoly τ R 0 = R + 1 / τ := by
  simp [yukawaBoundaryPoly_def, Finset.sum_range_succ]

@[simp, grind =]
theorem yukawaBoundaryPoly_one (τ R : ℝ) :
    yukawaBoundaryPoly τ R 1 = R ^ 2 + 2 * R / τ + 2 / τ ^ 2 := by
  simp [yukawaBoundaryPoly_def, Finset.sum_range_succ]

@[simp, grind =]
theorem yukawaBoundaryPoly_two (τ R : ℝ) :
    yukawaBoundaryPoly τ R 2 = R ^ 3 + 3 * R ^ 2 / τ + 6 * R / τ ^ 2 + 6 / τ ^ 3 := by
  simp [yukawaBoundaryPoly_def, Finset.sum_range_succ]; ring

@[simp, grind =]
theorem yukawaBoundaryPoly_three (τ R : ℝ) :
    yukawaBoundaryPoly τ R 3 =
      R ^ 4 + 4 * R ^ 3 / τ + 12 * R ^ 2 / τ ^ 2 + 24 * R / τ ^ 3 + 24 / τ ^ 4 := by
  simp [yukawaBoundaryPoly_def, Finset.sum_range_succ]; ring

@[simp, grind =]
theorem yukawaBoundaryPoly_four (τ R : ℝ) :
    yukawaBoundaryPoly τ R 4 =
      R ^ 5 + 5 * R ^ 4 / τ + 20 * R ^ 3 / τ ^ 2 + 60 * R ^ 2 / τ ^ 3 +
        120 * R / τ ^ 4 + 120 / τ ^ 5 := by
  simp [yukawaBoundaryPoly_def, Finset.sum_range_succ]; ring

@[simp, grind =]
theorem yukawaBoundaryFactor_zero (τ R : ℝ) :
    yukawaBoundaryFactor τ R 0 = (R + 1 / τ) * Real.exp (-τ * R) := by
  simp [yukawaBoundaryFactor_def]

@[simp, grind =]
theorem yukawaBoundaryFactor_one (τ R : ℝ) :
    yukawaBoundaryFactor τ R 1 = (R ^ 2 + 2 * R / τ + 2 / τ ^ 2) * Real.exp (-τ * R) := by
  simp [yukawaBoundaryFactor_def]

@[simp, grind =]
theorem yukawaBoundaryFactor_two (τ R : ℝ) :
    yukawaBoundaryFactor τ R 2 =
      (R ^ 3 + 3 * R ^ 2 / τ + 6 * R / τ ^ 2 + 6 / τ ^ 3) * Real.exp (-τ * R) := by
  simp [yukawaBoundaryFactor_def]

@[simp, grind =]
theorem yukawaBoundaryFactor_three (τ R : ℝ) :
    yukawaBoundaryFactor τ R 3 =
      (R ^ 4 + 4 * R ^ 3 / τ + 12 * R ^ 2 / τ ^ 2 + 24 * R / τ ^ 3 + 24 / τ ^ 4) *
        Real.exp (-τ * R) := by
  simp [yukawaBoundaryFactor_def]

@[simp, grind =]
theorem yukawaBoundaryFactor_four (τ R : ℝ) :
    yukawaBoundaryFactor τ R 4 =
      (R ^ 5 + 5 * R ^ 4 / τ + 20 * R ^ 3 / τ ^ 2 + 60 * R ^ 2 / τ ^ 3 +
        120 * R / τ ^ 4 + 120 / τ ^ 5) * Real.exp (-τ * R) := by
  simp [yukawaBoundaryFactor_def]

/-- Two-step recurrence for `yukawaBoundaryPoly`. -/
theorem yukawaBoundaryPoly_add_two {τ : ℝ} (hτ : τ ≠ 0) (R : ℝ) (j : ℕ) :
    yukawaBoundaryPoly τ R (j + 2) =
      (R + (j + 3 : ℝ) / τ) * R ^ (j + 2) +
        ((j + 2 : ℝ) * (j + 3 : ℝ) / τ ^ 2) * yukawaBoundaryPoly τ R j := by
  rw [yukawaBoundaryPoly_def, yukawaBoundaryPoly_def,
    show j + 2 + 2 = 2 + (j + 2) by omega, Finset.sum_range_add]
  have hhead : (∑ i ∈ Finset.range 2,
      (((j + 2 + 1)! / (j + 2 + 1 - i)! : ℕ) : ℝ) * R ^ (j + 2 + 1 - i) / τ ^ i) =
      (R + (j + 3 : ℝ) / τ) * R ^ (j + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (j + 2 + 1)! / (j + 2 + 1 - 0)! = 1 := Nat.div_self (Nat.factorial_pos _)
    have h1 : (j + 2 + 1)! / (j + 2 + 1 - 1)! = j + 3 := by
      rw [show j + 2 + 1 - 1 = j + 2 by omega, show j + 2 + 1 = (j + 2) + 1 by omega,
        Nat.factorial_succ, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
    rw [h0, h1, show j + 2 + 1 - 0 = j + 3 by omega, show j + 2 + 1 - 1 = j + 2 by omega]
    push_cast; rw [pow_succ R (j + 2)]; ring
  rw [hhead, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hdvd : (j + 1 - m)! ∣ (j + 1)! := Nat.factorial_dvd_factorial (by omega)
  have hfac : ((j + 2 + 1)! / (j + 1 - m)! : ℕ) =
      (j + 3) * (j + 2) * ((j + 1)! / (j + 1 - m)!) := by
    rw [show j + 2 + 1 = (j + 2) + 1 by omega, Nat.factorial_succ,
      show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, ← mul_assoc,
      Nat.mul_div_assoc _ hdvd]
  rw [show j + 2 + 1 - (2 + m) = j + 1 - m by omega, hfac, pow_add τ 2 m]
  push_cast; field_simp

/-- Two-step recurrence for `yukawaBoundaryFactor`. -/
theorem yukawaBoundaryFactor_add_two {τ : ℝ} (hτ : τ ≠ 0) (R : ℝ) (j : ℕ) :
    yukawaBoundaryFactor τ R (j + 2) =
      (R + (j + 3 : ℝ) / τ) * R ^ (j + 2) * Real.exp (-τ * R) +
        ((j + 2 : ℝ) * (j + 3 : ℝ) / τ ^ 2) * yukawaBoundaryFactor τ R j := by
  rw [yukawaBoundaryFactor_def, yukawaBoundaryFactor_def, yukawaBoundaryPoly_add_two hτ R j]; ring

/-! ### Exact rank-one factorization of concentric shell moments -/

/-- For every `j : ℕ` and `0 ≤ r ≤ R₁ ≤ R₂`, the concentric shell Yukawa moment difference is a
pure `r`-independent multiple of `sinhOverRadius τ r`. -/
theorem yukawaShellMoment_eq_mul_sinhOverRadius {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r)
    (hr₁ : r ≤ R₁) (hR : R₁ ≤ R₂) :
    ∀ j : ℕ, τ ^ 2 * yukawaShellMoment τ R₁ R₂ j r =
      (yukawaBoundaryFactor τ R₁ j - yukawaBoundaryFactor τ R₂ j) * sinhOverRadius τ r
  | 0 => by
    have h1 := yukawaBallMoment_zero_idx hτ hr hr₁
    have h2 := yukawaBallMoment_zero_idx hτ hr (hr₁.trans hR)
    rw [yukawaShellMoment_def, yukawaBoundaryFactor_zero, yukawaBoundaryFactor_zero]; linarith
  | 1 => by
    have h1 := yukawaBallMoment_one_idx hτ hr hr₁
    have h2 := yukawaBallMoment_one_idx hτ hr (hr₁.trans hR)
    rw [yukawaShellMoment_def, yukawaBoundaryFactor_one, yukawaBoundaryFactor_one]; linarith
  | j + 2 => by
    have ih := yukawaShellMoment_eq_mul_sinhOverRadius hτ hr hr₁ hR j
    have hτ0 : τ ≠ 0 := hτ.ne'
    have jih : yukawaShellMoment τ R₁ R₂ j r =
        ((yukawaBoundaryFactor τ R₁ j - yukawaBoundaryFactor τ R₂ j) * sinhOverRadius τ r) /
          τ ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hτ0), mul_comm]; exact ih
    rw [yukawaShellMoment_recurrence hτ hr hr₁ hR j, jih,
      yukawaBoundaryFactor_add_two hτ0 R₁ j, yukawaBoundaryFactor_add_two hτ0 R₂ j]
    field_simp; ring

/-- Closed form for the zeroth concentric shell Yukawa moment difference (`j = 0`). -/
theorem yukawaShellMoment_zero {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hr₁ : r ≤ R₁)
    (hR : R₁ ≤ R₂) :
    τ ^ 2 * yukawaShellMoment τ R₁ R₂ 0 r =
      ((R₁ + 1 / τ) * Real.exp (-τ * R₁) - (R₂ + 1 / τ) * Real.exp (-τ * R₂)) *
        sinhOverRadius τ r := by
  simpa using yukawaShellMoment_eq_mul_sinhOverRadius hτ hr hr₁ hR 0

/-- Closed form for the first concentric shell Yukawa moment difference (`j = 1`). -/
theorem yukawaShellMoment_one {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hr₁ : r ≤ R₁)
    (hR : R₁ ≤ R₂) :
    τ ^ 2 * yukawaShellMoment τ R₁ R₂ 1 r =
      ((R₁ ^ 2 + 2 * R₁ / τ + 2 / τ ^ 2) * Real.exp (-τ * R₁) -
        (R₂ ^ 2 + 2 * R₂ / τ + 2 / τ ^ 2) * Real.exp (-τ * R₂)) *
        sinhOverRadius τ r := by
  simpa using yukawaShellMoment_eq_mul_sinhOverRadius hτ hr hr₁ hR 1

/-- Closed form for the second concentric shell Yukawa moment difference (`j = 2`). -/
theorem yukawaShellMoment_two {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hr₁ : r ≤ R₁)
    (hR : R₁ ≤ R₂) :
    τ ^ 2 * yukawaShellMoment τ R₁ R₂ 2 r =
      ((R₁ ^ 3 + 3 * R₁ ^ 2 / τ + 6 * R₁ / τ ^ 2 + 6 / τ ^ 3) * Real.exp (-τ * R₁) -
        (R₂ ^ 3 + 3 * R₂ ^ 2 / τ + 6 * R₂ / τ ^ 2 + 6 / τ ^ 3) * Real.exp (-τ * R₂)) *
        sinhOverRadius τ r := by
  simpa using yukawaShellMoment_eq_mul_sinhOverRadius hτ hr hr₁ hR 2

/-- Recurrence form for the third concentric shell Yukawa moment difference (`j = 3`). -/
theorem yukawaShellMoment_three_recurrence {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r)
    (hr₁ : r ≤ R₁) (hR : R₁ ≤ R₂) :
    τ ^ 2 * yukawaShellMoment τ R₁ R₂ 3 r =
      12 * yukawaShellMoment τ R₁ R₂ 1 r -
        ((R₂ + 4 / τ) * R₂ ^ 3 * Real.exp (-τ * R₂) -
          (R₁ + 4 / τ) * R₁ ^ 3 * Real.exp (-τ * R₁)) * sinhOverRadius τ r := by
  simpa [(by norm_num : (1 : ℝ) + 2 = 3), (by norm_num : (1 : ℝ) + 3 = 4),
    (by norm_num : (3 : ℝ) * 4 = 12)] using yukawaShellMoment_recurrence hτ hr hr₁ hR 1

/-- Closed form for the third concentric shell Yukawa moment difference (`j = 3`). -/
theorem yukawaShellMoment_three {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hr₁ : r ≤ R₁)
    (hR : R₁ ≤ R₂) :
    τ ^ 2 * yukawaShellMoment τ R₁ R₂ 3 r =
      ((R₁ ^ 4 + 4 * R₁ ^ 3 / τ + 12 * R₁ ^ 2 / τ ^ 2 + 24 * R₁ / τ ^ 3 + 24 / τ ^ 4) *
          Real.exp (-τ * R₁) -
        (R₂ ^ 4 + 4 * R₂ ^ 3 / τ + 12 * R₂ ^ 2 / τ ^ 2 + 24 * R₂ / τ ^ 3 + 24 / τ ^ 4) *
          Real.exp (-τ * R₂)) * sinhOverRadius τ r := by
  simpa using yukawaShellMoment_eq_mul_sinhOverRadius hτ hr hr₁ hR 3

/-- Recurrence form for the fourth concentric shell Yukawa moment difference (`j = 4`). -/
theorem yukawaShellMoment_four_recurrence {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r)
    (hr₁ : r ≤ R₁) (hR : R₁ ≤ R₂) :
    τ ^ 2 * yukawaShellMoment τ R₁ R₂ 4 r =
      20 * yukawaShellMoment τ R₁ R₂ 2 r -
        ((R₂ + 5 / τ) * R₂ ^ 4 * Real.exp (-τ * R₂) -
          (R₁ + 5 / τ) * R₁ ^ 4 * Real.exp (-τ * R₁)) * sinhOverRadius τ r := by
  simpa [(by norm_num : (2 : ℝ) + 2 = 4), (by norm_num : (2 : ℝ) + 3 = 5),
    (by norm_num : (4 : ℝ) * 5 = 20)] using yukawaShellMoment_recurrence hτ hr hr₁ hR 2

/-- Closed form for the fourth concentric shell Yukawa moment difference (`j = 4`). -/
theorem yukawaShellMoment_four {τ R₁ R₂ r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hr₁ : r ≤ R₁)
    (hR : R₁ ≤ R₂) :
    τ ^ 2 * yukawaShellMoment τ R₁ R₂ 4 r =
      ((R₁ ^ 5 + 5 * R₁ ^ 4 / τ + 20 * R₁ ^ 3 / τ ^ 2 + 60 * R₁ ^ 2 / τ ^ 3 +
          120 * R₁ / τ ^ 4 + 120 / τ ^ 5) * Real.exp (-τ * R₁) -
        (R₂ ^ 5 + 5 * R₂ ^ 4 / τ + 20 * R₂ ^ 3 / τ ^ 2 + 60 * R₂ ^ 2 / τ ^ 3 +
          120 * R₂ / τ ^ 4 + 120 / τ ^ 5) * Real.exp (-τ * R₂)) * sinhOverRadius τ r := by
  simpa using yukawaShellMoment_eq_mul_sinhOverRadius hτ hr hr₁ hR 4

/-! ### Exponential decay of outer boundary factors and quadratic shell potential -/

/-- Helper limit: `τ ^ k * exp (-c * τ) → 0` as `τ → ∞` for every `c > 0` and `k : ℕ`. -/
private lemma tendsto_pow_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun τ : ℝ ↦ τ ^ k * Real.exp (-c * τ)) atTop (𝓝 0) := by
  have hmul := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.Tendsto.const_mul_atTop hc tendsto_id)).const_mul (c ^ k)⁻¹
  simp only [mul_zero] at hmul
  refine hmul.congr fun τ ↦ ?_
  dsimp; have _hc0 : c ≠ 0 := hc.ne'
  rw [neg_mul]; field_simp; ring

private lemma tendsto_sum_range_zero {n : ℕ} {F : ℕ → ℝ → ℝ}
    (hF : ∀ m < n, Tendsto (F m) atTop (𝓝 0)) :
    Tendsto (fun τ : ℝ ↦ ∑ m ∈ Finset.range n, F m τ) atTop (𝓝 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    simpa using (ih fun m hm ↦ hF m (Nat.lt_succ_of_lt hm)).add (hF n (Nat.lt_succ_self n))

/-- For `R₁ < R₂` and any `k, j : ℕ`, `yukawaBoundaryFactor τ R₂ j` decays exponentially faster
than `τ ^ (-k) * exp (-τ * R₁)` as `τ → ∞`. -/
theorem tendsto_pow_mul_exp_mul_yukawaBoundaryFactor_atTop {R₁ R₂ : ℝ} (hR : R₁ < R₂)
    (k j : ℕ) :
    Tendsto (fun τ : ℝ ↦ τ ^ k * Real.exp (τ * R₁) * yukawaBoundaryFactor τ R₂ j)
      atTop (𝓝 0) := by
  have hd : 0 < R₂ - R₁ := sub_pos.mpr hR
  have hsum := tendsto_sum_range_zero (n := j + 2) fun m _ ↦ by
    have hpow : Tendsto (fun τ : ℝ ↦ (1 / τ) ^ m) atTop (𝓝 (0 ^ m)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).pow m
    simpa using ((hpow.mul (tendsto_pow_mul_exp_neg_mul_atTop hd k)).const_mul
      ((((j + 1)! / (j + 1 - m)! : ℕ) : ℝ) * R₂ ^ (j + 1 - m)))
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with τ _
  rw [yukawaBoundaryFactor_def, yukawaBoundaryPoly_def,
    show τ ^ k * Real.exp (τ * R₁) *
        ((∑ m ∈ Finset.range (j + 2),
          (((j + 1)! / (j + 1 - m)! : ℕ) : ℝ) * R₂ ^ (j + 1 - m) / τ ^ m) * Real.exp (-τ * R₂)) =
      (∑ m ∈ Finset.range (j + 2),
        (((j + 1)! / (j + 1 - m)! : ℕ) : ℝ) * R₂ ^ (j + 1 - m) / τ ^ m) *
        (τ ^ k * (Real.exp (τ * R₁) * Real.exp (-τ * R₂))) by ring,
    ← Real.exp_add, show τ * R₁ + -τ * R₂ = -(R₂ - R₁) * τ by ring, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [show (R₁ - R₂) * τ = -(R₂ - R₁) * τ by ring, inv_eq_one_div]; ring

/-- Radius-independent amplitude `H_quad(κ, R₁, R₂)` of the 3D Yukawa volume potential for the
quadratic shell profile `(R₁ - ‖y - p‖) * (R₂ - ‖y - p‖)` on `ball p R₂ \ ball p R₁`. -/
def quadraticShellAmplitude (κ R₁ R₂ : ℝ) : ℝ :=
  (R₁ * R₂ * (yukawaBoundaryFactor κ R₁ 0 - yukawaBoundaryFactor κ R₂ 0) -
    (R₁ + R₂) * (yukawaBoundaryFactor κ R₁ 1 - yukawaBoundaryFactor κ R₂ 1) +
    (yukawaBoundaryFactor κ R₁ 2 - yukawaBoundaryFactor κ R₂ 2)) *
    Real.exp (κ * R₁) / κ ^ 2

/-- Unfolding lemma for `PaperLib.EnclosureMethod.quadraticShellAmplitude`. -/
theorem quadraticShellAmplitude_def (κ R₁ R₂ : ℝ) :
    quadraticShellAmplitude κ R₁ R₂ =
      (R₁ * R₂ * (yukawaBoundaryFactor κ R₁ 0 - yukawaBoundaryFactor κ R₂ 0) -
        (R₁ + R₂) * (yukawaBoundaryFactor κ R₁ 1 - yukawaBoundaryFactor κ R₂ 1) +
        (yukawaBoundaryFactor κ R₁ 2 - yukawaBoundaryFactor κ R₂ 2)) *
        Real.exp (κ * R₁) / κ ^ 2 := by rfl

/-- Explicit decomposition of `κ ^ 3 * quadraticShellAmplitude κ R₁ R₂` into its exact inner-radius
asymptotic expansion `-R₁ * (R₂ - R₁) + (4 * R₁ - 2 * R₂) / κ + 6 / κ ^ 2` plus outer-shell
remainder terms. -/
theorem cubic_mul_quadraticShellAmplitude_eq {κ R₁ R₂ : ℝ} (hκ : κ ≠ 0) :
    κ ^ 3 * quadraticShellAmplitude κ R₁ R₂ =
      -R₁ * (R₂ - R₁) + (4 * R₁ - 2 * R₂) / κ + 6 / κ ^ 2 +
        κ * Real.exp (κ * R₁) *
          (-(R₁ * R₂) * yukawaBoundaryFactor κ R₂ 0 +
            (R₁ + R₂) * yukawaBoundaryFactor κ R₂ 1 -
            yukawaBoundaryFactor κ R₂ 2) := by
  rw [quadraticShellAmplitude_def, yukawaBoundaryFactor_zero, yukawaBoundaryFactor_one,
    yukawaBoundaryFactor_two, show Real.exp (-κ * R₁) = (Real.exp (κ * R₁))⁻¹ by
      rw [neg_mul, Real.exp_neg]]
  field_simp; ring

/-- Exact rank-one factorization of the 3D Yukawa volume potential of the quadratic concentric
shell profile `(R₁ - ‖y - p‖) * (R₂ - ‖y - p‖)` for `‖x - p‖ ≤ R₁ ≤ R₂`. -/
theorem quadraticShellPotential_eq {κ R₁ R₂ : ℝ} (hκ : 0 < κ) (hR : R₁ ≤ R₂)
    {p x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x - p‖ ≤ R₁) :
    yukawaVolumePotential κ (Metric.ball p R₂ \ Metric.ball p R₁)
        (fun y ↦ (R₁ - ‖y - p‖) * (R₂ - ‖y - p‖)) x =
      quadraticShellAmplitude κ R₁ R₂ * Real.exp (-κ * R₁) * sinhOverNorm κ p x := by
  have hR₁ : 0 ≤ R₁ := (norm_nonneg _).trans hx
  set S := Metric.ball p R₂ \ Metric.ball p R₁
  set K : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Real.exp (-κ * ‖x - y‖) / ‖x - y‖
  have hint : ∀ j : ℕ, IntegrableOn (fun y ↦ K y * ‖y - p‖ ^ j) S := fun j ↦
    (integrableOn_yukawaKernel_mul_radial hκ.le p x (continuous_pow j).continuousOn).mono_set
      sdiff_subset
  have hsmul (c : ℝ) (j : ℕ) : IntegrableOn (fun y ↦ K y * (c * ‖y - p‖ ^ j)) S :=
    ((hint j).const_mul c).congr (EventuallyEq.of_eq (funext fun _ ↦ by ring))
  have h01 : IntegrableOn (fun y ↦ K y * (R₁ * R₂ * ‖y - p‖ ^ 0 + -(R₁ + R₂) * ‖y - p‖ ^ 1)) S :=
    ((hsmul (R₁ * R₂) 0).add (hsmul (-(R₁ + R₂)) 1)).congr
      (EventuallyEq.of_eq (funext fun _ ↦ by dsimp; ring))
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (R₁ - ‖y - p‖) * (R₂ - ‖y - p‖)) =
        fun y ↦ (R₁ * R₂ * ‖y - p‖ ^ 0 + -(R₁ + R₂) * ‖y - p‖ ^ 1) + ‖y - p‖ ^ 2 from
        funext fun _ ↦ by ring,
    yukawaVolumePotential_add h01 (hint 2),
    yukawaVolumePotential_add (hsmul (R₁ * R₂) 0) (hsmul (-(R₁ + R₂)) 1),
    yukawaVolumePotential_smul, yukawaVolumePotential_smul,
    yukawaVolumePotential_annulus_pow hκ hR₁ hR p x 0,
    yukawaVolumePotential_annulus_pow hκ hR₁ hR p x 1,
    yukawaVolumePotential_annulus_pow hκ hR₁ hR p x 2, quadraticShellAmplitude_def,
    sinhOverNorm_def]
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hs0 := yukawaShellMoment_eq_mul_sinhOverRadius hκ (norm_nonneg _) hx hR 0
  have hs1 := yukawaShellMoment_eq_mul_sinhOverRadius hκ (norm_nonneg _) hx hR 1
  have hs2 := yukawaShellMoment_eq_mul_sinhOverRadius hκ (norm_nonneg _) hx hR 2
  apply mul_left_cancel₀ (pow_ne_zero 2 hκ0)
  calc κ ^ 2 * (R₁ * R₂ * yukawaShellMoment κ R₁ R₂ 0 ‖x - p‖ +
          -(R₁ + R₂) * yukawaShellMoment κ R₁ R₂ 1 ‖x - p‖ +
          yukawaShellMoment κ R₁ R₂ 2 ‖x - p‖)
      = R₁ * R₂ * (κ ^ 2 * yukawaShellMoment κ R₁ R₂ 0 ‖x - p‖) -
          (R₁ + R₂) * (κ ^ 2 * yukawaShellMoment κ R₁ R₂ 1 ‖x - p‖) +
          κ ^ 2 * yukawaShellMoment κ R₁ R₂ 2 ‖x - p‖ := by ring
    _ = (R₁ * R₂ * (yukawaBoundaryFactor κ R₁ 0 - yukawaBoundaryFactor κ R₂ 0) -
          (R₁ + R₂) * (yukawaBoundaryFactor κ R₁ 1 - yukawaBoundaryFactor κ R₂ 1) +
          (yukawaBoundaryFactor κ R₁ 2 - yukawaBoundaryFactor κ R₂ 2)) *
          sinhOverRadius κ ‖x - p‖ := by rw [hs0, hs1, hs2]; ring
    _ = _ := by
        rw [show Real.exp (-κ * R₁) = (Real.exp (κ * R₁))⁻¹ by rw [neg_mul, Real.exp_neg]]
        field_simp

/-- Asymptotic limit `lim_{κ → ∞} κ ^ 3 * quadraticShellAmplitude κ R₁ R₂ = -R₁ * (R₂ - R₁)`
for `R₁ < R₂`. -/
theorem tendsto_cubic_mul_quadraticShellAmplitude_atTop {R₁ R₂ : ℝ} (hR : R₁ < R₂) :
    Tendsto (fun κ : ℝ ↦ κ ^ 3 * quadraticShellAmplitude κ R₁ R₂)
      atTop (𝓝 (-R₁ * (R₂ - R₁))) := by
  have h1 : Tendsto (fun κ : ℝ ↦ (4 * R₁ - 2 * R₂) / κ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun κ : ℝ ↦ (6 : ℝ) / κ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hb0 := (tendsto_pow_mul_exp_mul_yukawaBoundaryFactor_atTop hR 1 0).const_mul (-(R₁ * R₂))
  have hb1 := (tendsto_pow_mul_exp_mul_yukawaBoundaryFactor_atTop hR 1 1).const_mul (R₁ + R₂)
  have hb2 := (tendsto_pow_mul_exp_mul_yukawaBoundaryFactor_atTop hR 1 2).neg
  have hrem : Tendsto (fun κ : ℝ ↦ κ * Real.exp (κ * R₁) *
      (-(R₁ * R₂) * yukawaBoundaryFactor κ R₂ 0 +
        (R₁ + R₂) * yukawaBoundaryFactor κ R₂ 1 -
        yukawaBoundaryFactor κ R₂ 2)) atTop (𝓝 0) := by
    have hsum := (hb0.add hb1).add hb2
    simp only [mul_zero, neg_zero, add_zero, pow_one] at hsum
    exact hsum.congr fun κ ↦ by ring
  have htot := ((tendsto_const_nhds (x := -R₁ * (R₂ - R₁)).add h1).add h2).add hrem
  simp only [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with κ hκ
  exact (cubic_mul_quadraticShellAmplitude_eq hκ).symm

/-- Non-vacuity witness: there exist `κ > 0`, `0 < R₁ < R₂`, and `p, x ∈ ℝ³` with `‖x - p‖ < R₁`
such that `yukawaShellMoment κ R₁ R₂ 0 ‖x - p‖ > 0` and the quadratic shell potential is `< 0`. -/
theorem exists_pos_yukawaShellMoment_and_neg_quadraticShellPotential :
    ∃ (κ R₁ R₂ : ℝ) (p x : EuclideanSpace ℝ (Fin 3)),
      0 < κ ∧ 0 < R₁ ∧ R₁ < R₂ ∧ ‖x - p‖ < R₁ ∧
        0 < yukawaShellMoment κ R₁ R₂ 0 ‖x - p‖ ∧
        yukawaVolumePotential κ (Metric.ball p R₂ \ Metric.ball p R₁)
          (fun y ↦ (R₁ - ‖y - p‖) * (R₂ - ‖y - p‖)) x < 0 := by
  obtain ⟨κ, hκ, hneg⟩ : ∃ κ > (0 : ℝ), κ ^ 3 * quadraticShellAmplitude κ 1 2 < 0 := by
    have hlim := tendsto_cubic_mul_quadraticShellAmplitude_atTop (R₁ := 1) (R₂ := 2) (by norm_num)
    exact ((eventually_gt_atTop 0).and ((tendsto_order.mp hlim).2 0 (by norm_num))).exists
  refine ⟨κ, 1, 2, 0, 0, hκ, zero_lt_one, by norm_num, by simp, ?_, ?_⟩
  · simp only [sub_self, norm_zero]
    have hs := yukawaShellMoment_zero hκ le_rfl zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
    have h1 : 2 + 1 / κ < (1 + 1 / κ) * Real.exp κ :=
      calc 2 + 1 / κ < (1 + 1 / κ) * (1 + κ) := by
            have hid : (1 + 1 / κ) * (1 + κ) - (2 + 1 / κ) = κ := by field_simp; ring
            linarith
        _ < (1 + 1 / κ) * Real.exp κ :=
            mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp hκ.ne']) (by positivity)
    have hdiff : 0 < (1 + 1 / κ) * Real.exp (-κ * 1) - (2 + 1 / κ) * Real.exp (-κ * 2) := by
      have hexp := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-κ * 2))
      rw [mul_assoc, ← Real.exp_add, show κ + -κ * 2 = -κ * 1 by ring] at hexp
      linarith
    exact pos_of_mul_pos_right (by rw [hs]; exact mul_pos hdiff (sinhOverRadius_pos hκ 0))
      (sq_nonneg κ)
  · rw [quadraticShellPotential_eq hκ (by norm_num) (by simp)]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_of_mul_neg_right hneg (pow_nonneg hκ.le 3)) (Real.exp_pos _))
      (by simpa [sinhOverNorm_def] using sinhOverRadius_pos hκ 0)

end PaperLib.EnclosureMethod
