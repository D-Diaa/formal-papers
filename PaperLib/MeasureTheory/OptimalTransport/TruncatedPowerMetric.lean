/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import PaperLib.Probability.Coupling.MaximalCoupling
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Truncated Power (Snowflaked) Metrics and Optimal Transport Contraction

This module develops the truncated Hölder / snowflaked metric
`d_{N,γ}(x, y) = min (N * dist x y ^ γ) 1` on a pseudometric or metric space `X`, its induced
`1`-Wasserstein optimal transport distance via `TauCeti.transportCost`, coupling gluing and the
triangle inequality on Standard Borel spaces, total-variation domination via Dobrushin's maximal
coupling, metric and Wasserstein comparison inequalities across scales `N` and exponents `γ`,
generalized coupling contraction bounds, and independent-coupling ball contraction bounds on normed
additive groups.

## Main definitions

* `MeasureTheory.truncPowerDist`, `MeasureTheory.truncPowerEDist`: the truncated power metric
  `min (N * dist x y ^ γ) 1` in `ℝ` and `ℝ≥0∞`.
* `MeasureTheory.truncPowerWasserstein`, `MeasureTheory.truncPowerWassersteinReal`: the induced
  `1`-Wasserstein optimal transport distance via `TauCeti.transportCost` in `ℝ≥0∞` and `ℝ`.

## Main results

* `MeasureTheory.truncPowerDist_triangle`, `MeasureTheory.truncPowerEDist_triangle`,
  `MeasureTheory.continuous_truncPowerDist`, `MeasureTheory.measurable_truncPowerDist`,
  `MeasureTheory.truncPowerDist_one_le_of_le`, `MeasureTheory.truncPowerDist_le_mul_one`:
  metric axioms, continuity, measurability, and comparison inequalities for `truncPowerDist`.
* `MeasureTheory.truncPowerWasserstein_triangle`,
  `MeasureTheory.truncPowerWassersteinReal_triangle`: triangle inequality on Standard Borel spaces
  via coupling gluing.
* `MeasureTheory.truncPowerWasserstein_le_etvDist_div_two`,
  `MeasureTheory.truncPowerWassersteinReal_le_tvDist_div_two`: assumption-free total-variation
  domination via Dobrushin's maximal coupling.
* `MeasureTheory.min_mul_rpow_two_mul_one_div_rpow_le_sqrt`,
  `MeasureTheory.truncPowerWassersteinReal_le_of_coupling_tail_of_tvDist`,
  `MeasureTheory.exists_truncPower_contraction_factor`,
  `MeasureTheory.truncPowerWassersteinReal_le_one_sub_sq_div_two`: generalized coupling contraction,
  strict contraction threshold existence, and independent-coupling ball contraction on normed
  additive groups.
* `MeasureTheory.truncPowerWassersteinReal_dirac_zero_inv_sixteen`,
  `MeasureTheory.not_truncPowerDist_triangle_sq`: explicit evaluation on Dirac measures and
  sharpness counterexample for `γ > 1` on `ℝ`.

## References

* M. Hairer and J. C. Mattingly, *Yet Another Look at Harris' Ergodic Theorem for Markov Chains*,
  Seminar on Stochastic Analysis, Random Fields and Applications VI, Birkhäuser, 2011, 109–117,
  `doi:10.1007/978-3-0348-0021-1_7`.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, 2009, `doi:10.1007/978-3-540-71050-9`.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows: In Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser, 2008, `doi:10.1007/978-3-7643-8722-8`.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, 2007, `doi:10.1007/978-3-540-34514-5`.
-/

public section

noncomputable section

open ProbabilityTheory Set TauCeti
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Truncated power metric -/

section TruncatedPowerMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- **Truncated power (snowflaked) distance** `min (N * dist x y ^ γ) 1` on a pseudometric space.
For `0 ≤ N` and `0 < γ ≤ 1`, this defines a bounded pseudometric (and a metric on a `MetricSpace`
when `0 < N`). -/
@[expose] def truncPowerDist (N γ : ℝ) (x y : X) : ℝ :=
  min (N * dist x y ^ γ) 1

/-- **Extended truncated power distance** taking values in `ℝ≥0∞`, defined as
`ENNReal.ofReal (truncPowerDist N γ x y)`. -/
@[expose] def truncPowerEDist (N γ : ℝ) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (truncPowerDist N γ x y)

/-- Unfolding formula for `MeasureTheory.truncPowerDist`. -/
theorem truncPowerDist_def (N γ : ℝ) :
    truncPowerDist (X := X) N γ = fun x y ↦ min (N * dist x y ^ γ) 1 := rfl

/-- Evaluation formula for `MeasureTheory.truncPowerDist`. -/
theorem truncPowerDist_apply (N γ : ℝ) (x y : X) :
    truncPowerDist N γ x y = min (N * dist x y ^ γ) 1 := rfl

/-- Unfolding formula for `MeasureTheory.truncPowerEDist`. -/
theorem truncPowerEDist_def (N γ : ℝ) :
    truncPowerEDist (X := X) N γ = fun x y ↦ ENNReal.ofReal (truncPowerDist N γ x y) := rfl

/-- Evaluation formula for `MeasureTheory.truncPowerEDist`. -/
theorem truncPowerEDist_apply (N γ : ℝ) (x y : X) :
    truncPowerEDist N γ x y = ENNReal.ofReal (truncPowerDist N γ x y) := rfl

/-- Vanishing of `MeasureTheory.truncPowerDist` on the diagonal for `0 < γ`. -/
@[simp, grind =]
theorem truncPowerDist_self {N γ : ℝ} (hγ : 0 < γ) (x : X) :
    truncPowerDist N γ x x = 0 := by
  simp [truncPowerDist, Real.zero_rpow hγ.ne']

/-- Vanishing of `MeasureTheory.truncPowerEDist` on the diagonal for `0 < γ`. -/
@[simp, grind =]
theorem truncPowerEDist_self {N γ : ℝ} (hγ : 0 < γ) (x : X) :
    truncPowerEDist N γ x x = 0 := by
  simp [truncPowerEDist, truncPowerDist_self hγ]

/-- Symmetry of `MeasureTheory.truncPowerDist`. -/
theorem truncPowerDist_symm (N γ : ℝ) (x y : X) :
    truncPowerDist N γ x y = truncPowerDist N γ y x := by
  simp only [truncPowerDist, dist_comm]

/-- Symmetry of `MeasureTheory.truncPowerEDist`. -/
theorem truncPowerEDist_symm (N γ : ℝ) (x y : X) :
    truncPowerEDist N γ x y = truncPowerEDist N γ y x := by
  simp only [truncPowerEDist, truncPowerDist_symm]

/-- Nonnegativity of `MeasureTheory.truncPowerDist` for `0 ≤ N`. -/
theorem truncPowerDist_nonneg {N γ : ℝ} (hN : 0 ≤ N) (x y : X) :
    0 ≤ truncPowerDist N γ x y :=
  le_min (mul_nonneg hN (Real.rpow_nonneg dist_nonneg γ)) zero_le_one

/-- Unit upper bound for `MeasureTheory.truncPowerDist`. -/
theorem truncPowerDist_le_one (N γ : ℝ) (x y : X) :
    truncPowerDist N γ x y ≤ 1 :=
  min_le_right _ _

/-- Unit upper bound for `MeasureTheory.truncPowerEDist`. -/
theorem truncPowerEDist_le_one (N γ : ℝ) (x y : X) :
    truncPowerEDist N γ x y ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (truncPowerDist_le_one N γ x y)

/-- Finiteness of `MeasureTheory.truncPowerEDist`. -/
@[simp]
theorem truncPowerEDist_ne_top (N γ : ℝ) (x y : X) :
    truncPowerEDist N γ x y ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Coercion of `MeasureTheory.truncPowerEDist` back to `ℝ` for `0 ≤ N`. -/
@[simp]
theorem toReal_truncPowerEDist {N γ : ℝ} (hN : 0 ≤ N) (x y : X) :
    (truncPowerEDist N γ x y).toReal = truncPowerDist N γ x y :=
  ENNReal.toReal_ofReal (truncPowerDist_nonneg hN x y)

/-- Power-distance upper bound for `MeasureTheory.truncPowerDist`. -/
theorem truncPowerDist_le_mul_rpow (N γ : ℝ) (x y : X) :
    truncPowerDist N γ x y ≤ N * dist x y ^ γ :=
  min_le_left _ _

/-- On a metric space, the truncated power distance with positive scale `N` and exponent `γ`
vanishes if and only if the two points coincide. -/
theorem truncPowerDist_eq_zero_iff {Y : Type*} [MetricSpace Y] {N γ : ℝ} (hN : 0 < N) (hγ : 0 < γ)
    (x y : Y) : truncPowerDist N γ x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ truncPowerDist_self hγ x⟩
  rw [truncPowerDist] at h
  have hle : N * dist x y ^ γ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hpos : 0 < min (N * dist x y ^ γ) 1 := lt_min hgt zero_lt_one
    linarith
  have hrpow : dist x y ^ γ = 0 := by
    have hnonneg : 0 ≤ dist x y ^ γ := Real.rpow_nonneg dist_nonneg γ
    nlinarith
  exact dist_eq_zero.mp ((Real.rpow_eq_zero dist_nonneg hγ.ne').mp hrpow)

/-- On a metric space, the extended truncated power distance with positive scale `N` and exponent
`γ` vanishes if and only if the two points coincide. -/
theorem truncPowerEDist_eq_zero_iff {Y : Type*} [MetricSpace Y] {N γ : ℝ} (hN : 0 < N) (hγ : 0 < γ)
    (x y : Y) : truncPowerEDist N γ x y = 0 ↔ x = y := by
  rw [truncPowerEDist, ENNReal.ofReal_eq_zero, ← truncPowerDist_eq_zero_iff hN hγ x y]
  exact ⟨fun h ↦ le_antisymm h (truncPowerDist_nonneg hN.le x y), fun h ↦ h.le⟩

/-- **Triangle inequality** for the truncated power metric `truncPowerDist N γ` when `0 ≤ N` and
`0 < γ ≤ 1`. -/
theorem truncPowerDist_triangle {N γ : ℝ} (hN : 0 ≤ N) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (x y z : X) :
    truncPowerDist N γ x z ≤ truncPowerDist N γ x y + truncPowerDist N γ y z := by
  by_cases hxy : 1 ≤ N * dist x y ^ γ
  · have h1 : truncPowerDist N γ x y = 1 := min_eq_right hxy
    linarith [truncPowerDist_le_one N γ x z, truncPowerDist_nonneg (γ := γ) hN y z]
  · by_cases hyz : 1 ≤ N * dist y z ^ γ
    · have h2 : truncPowerDist N γ y z = 1 := min_eq_right hyz
      linarith [truncPowerDist_le_one N γ x z, truncPowerDist_nonneg (γ := γ) hN x y]
    · push Not at hxy hyz
      have h1 : truncPowerDist N γ x y = N * dist x y ^ γ := min_eq_left hxy.le
      have h2 : truncPowerDist N γ y z = N * dist y z ^ γ := min_eq_left hyz.le
      calc truncPowerDist N γ x z
          ≤ N * dist x z ^ γ := truncPowerDist_le_mul_rpow N γ x z
        _ ≤ N * (dist x y + dist y z) ^ γ := by
            gcongr
            exact dist_triangle x y z
        _ ≤ N * (dist x y ^ γ + dist y z ^ γ) := by
            gcongr
            exact Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg hγ.le hγ1
        _ = truncPowerDist N γ x y + truncPowerDist N γ y z := by
            rw [h1, h2, mul_add]

/-- **Triangle inequality** for the extended truncated power distance `truncPowerEDist N γ` when
`0 ≤ N` and `0 < γ ≤ 1`. -/
theorem truncPowerEDist_triangle {N γ : ℝ} (hN : 0 ≤ N) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (x y z : X) :
    truncPowerEDist N γ x z ≤ truncPowerEDist N γ x y + truncPowerEDist N γ y z := by
  rw [truncPowerEDist, truncPowerEDist, truncPowerEDist,
    ← ENNReal.ofReal_add (truncPowerDist_nonneg hN x y) (truncPowerDist_nonneg hN y z)]
  exact ENNReal.ofReal_le_ofReal (truncPowerDist_triangle hN hγ hγ1 x y z)

/-- Joint continuity of `truncPowerDist N γ` on `X × X` for `0 < γ`. -/
@[fun_prop]
theorem continuous_truncPowerDist {N γ : ℝ} (hγ : 0 < γ) :
    Continuous fun p : X × X ↦ truncPowerDist N γ p.1 p.2 :=
  (continuous_const.mul (continuous_dist.rpow_const fun _ ↦ Or.inr hγ.le)).min continuous_const

/-- Joint measurability of `truncPowerDist N γ` on `X × X` for `0 < γ` on a second-countable space
with measurable open sets. -/
@[fun_prop]
theorem measurable_truncPowerDist [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {N γ : ℝ} (hγ : 0 < γ) :
    Measurable fun p : X × X ↦ truncPowerDist N γ p.1 p.2 :=
  (continuous_truncPowerDist hγ).measurable

/-- Joint measurability of `truncPowerEDist N γ` on `X × X` for `0 < γ` on a second-countable space
with measurable open sets. -/
@[fun_prop]
theorem measurable_truncPowerEDist [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {N γ : ℝ} (hγ : 0 < γ) :
    Measurable fun p : X × X ↦ truncPowerEDist N γ p.1 p.2 :=
  (measurable_truncPowerDist hγ).ennreal_ofReal

/-- Monotonicity of `truncPowerDist N γ` in the scale parameter `N`. -/
@[gcongr]
theorem truncPowerDist_mono_left {N₁ N₂ γ : ℝ} (hN : N₁ ≤ N₂) (x y : X) :
    truncPowerDist N₁ γ x y ≤ truncPowerDist N₂ γ x y :=
  min_le_min_right 1 (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg dist_nonneg γ))

/-- Antitonicity of the unit-scale truncated power metric `truncPowerDist 1 γ` in the exponent `γ`
for `0 ≤ γ₁ ≤ γ₂`. -/
@[gcongr]
theorem truncPowerDist_one_le_of_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) (x y : X) :
    truncPowerDist 1 γ₂ x y ≤ truncPowerDist 1 γ₁ x y := by
  simp only [truncPowerDist, one_mul]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · rw [← h0]
    rcases eq_or_lt_of_le (hγ₁.trans hγ) with hγ₂ | hγ₂
    · have h1 : γ₁ = 0 := le_antisymm (hγ₂ ▸ hγ) hγ₁
      rw [h1, ← hγ₂]
    · rw [Real.zero_rpow hγ₂.ne', min_eq_left zero_le_one]
      exact le_min (Real.rpow_nonneg le_rfl γ₁) zero_le_one
  · by_cases hle1 : dist x y ≤ 1
    · exact min_le_min_right 1 (Real.rpow_le_rpow_of_exponent_ge hpos hle1 hγ)
    · push Not at hle1
      have h1 : 1 ≤ dist x y ^ γ₁ := Real.one_le_rpow hle1.le hγ₁
      exact (min_le_right _ 1).trans_eq (min_eq_right h1).symm

/-- For `1 ≤ N`, the unit-scale truncated power distance is bounded above by the scale-`N`
truncated power distance. -/
theorem truncPowerDist_one_le {N γ : ℝ} (hN : 1 ≤ N) (x y : X) :
    truncPowerDist 1 γ x y ≤ truncPowerDist N γ x y :=
  truncPowerDist_mono_left hN x y

/-- For `1 ≤ N`, the scale-`N` truncated power distance is bounded above by `N` times the
unit-scale truncated power distance. -/
theorem truncPowerDist_le_mul_one {N γ : ℝ} (hN : 1 ≤ N) (x y : X) :
    truncPowerDist N γ x y ≤ N * truncPowerDist 1 γ x y := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  rw [truncPowerDist, truncPowerDist, mul_min_of_nonneg _ _ hN0, one_mul, mul_one]
  exact min_le_min_left _ hN

/-- Raising the truncated power distance (in `[0, 1]`) to the power `1 / p` with `1 ≤ p` increases
its value. -/
theorem truncPowerDist_le_rpow_inv {N γ p : ℝ} (hN : 0 ≤ N) (hp : 1 ≤ p) (x y : X) :
    truncPowerDist N γ x y ≤ truncPowerDist N γ x y ^ (1 / p) := by
  set t := truncPowerDist N γ x y
  have ht0 : 0 ≤ t := truncPowerDist_nonneg hN x y
  have ht1 : t ≤ 1 := truncPowerDist_le_one N γ x y
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv_pos : 0 < 1 / p := div_pos zero_lt_one hp0
  have hinv_le : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp0.le
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · rw [← h0, Real.zero_rpow hinv_pos.ne']
  · calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (1 / p) := Real.rpow_le_rpow_of_exponent_ge hpos ht1 hinv_le

end TruncatedPowerMetric

/-! ### 2. Induced 1-Wasserstein distance via `TauCeti.transportCost` -/

section TruncatedPowerWasserstein

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- **Extended truncated-power `1`-Wasserstein distance** between measures `μ` and `ν`, defined as
the Kantorovich transport cost `TauCeti.transportCost` with ground cost `truncPowerEDist N γ`. -/
@[expose] def truncPowerWasserstein (N γ : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  TauCeti.transportCost (fun p : X × X ↦ truncPowerEDist N γ p.1 p.2) μ ν

/-- **Real-valued truncated-power `1`-Wasserstein distance** between measures `μ` and `ν`. -/
@[expose] def truncPowerWassersteinReal (N γ : ℝ) (μ ν : Measure X) : ℝ :=
  (truncPowerWasserstein N γ μ ν).toReal

/-- Unfolding formula for `MeasureTheory.truncPowerWasserstein`. -/
theorem truncPowerWasserstein_def (N γ : ℝ) (μ ν : Measure X) :
    truncPowerWasserstein N γ μ ν =
      TauCeti.transportCost (fun p : X × X ↦ truncPowerEDist N γ p.1 p.2) μ ν := rfl

/-- Unfolding formula for `MeasureTheory.truncPowerWassersteinReal`. -/
theorem truncPowerWassersteinReal_def (N γ : ℝ) (μ ν : Measure X) :
    truncPowerWassersteinReal N γ μ ν = (truncPowerWasserstein N γ μ ν).toReal := rfl

private lemma lintegral_diagonalCoupling_truncPowerEDist_eq_zero {N γ : ℝ} (hγ : 0 < γ)
    (μ : Measure X) :
    ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂μ.diagonalCoupling = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  calc ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂μ.diagonalCoupling
      ≤ ∫⁻ x, truncPowerEDist N γ x x ∂μ := by
        rw [← μ.measurePreserving_diagonal.map_eq]
        exact lintegral_map_le _ (measurable_id'.prodMk measurable_id').aemeasurable
    _ = 0 := by simp [truncPowerEDist_self hγ]

/-- Vanishing of `MeasureTheory.truncPowerWasserstein` on identical measures for `0 < γ`. -/
@[simp, grind =]
theorem truncPowerWasserstein_self {N γ : ℝ} (hγ : 0 < γ) (μ : Measure X) :
    truncPowerWasserstein N γ μ μ = 0 :=
  nonpos_iff_eq_zero.mp <|
    (TauCeti.transportCost_le_lintegral μ.isCoupling_diagonalCoupling _).trans_eq
      (lintegral_diagonalCoupling_truncPowerEDist_eq_zero hγ μ)

/-- Vanishing of `MeasureTheory.truncPowerWassersteinReal` on identical measures for `0 < γ`. -/
@[simp, grind =]
theorem truncPowerWassersteinReal_self {N γ : ℝ} (hγ : 0 < γ) (μ : Measure X) :
    truncPowerWassersteinReal N γ μ μ = 0 := by
  simp [truncPowerWassersteinReal, truncPowerWasserstein_self hγ]

/-- Symmetry of `MeasureTheory.truncPowerWasserstein`. -/
theorem truncPowerWasserstein_symm (N γ : ℝ) (μ ν : Measure X) :
    truncPowerWasserstein N γ μ ν = truncPowerWasserstein N γ ν μ :=
  TauCeti.transportCost_comm (fun x y ↦ truncPowerEDist_symm N γ x y) μ ν

/-- Symmetry of `MeasureTheory.truncPowerWassersteinReal`. -/
theorem truncPowerWassersteinReal_symm (N γ : ℝ) (μ ν : Measure X) :
    truncPowerWassersteinReal N γ μ ν = truncPowerWassersteinReal N γ ν μ := by
  simp only [truncPowerWassersteinReal, truncPowerWasserstein_symm]

/-- The extended truncated-power Wasserstein distance between probability measures is at most `1`.
-/
theorem truncPowerWasserstein_le_one (N γ : ℝ) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : truncPowerWasserstein N γ μ ν ≤ 1 :=
  calc truncPowerWasserstein N γ μ ν
      ≤ ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂(μ.prod ν) :=
        TauCeti.transportCost_le_lintegral (isCoupling_prod μ ν) _
    _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(μ.prod ν) := lintegral_mono fun p ↦ truncPowerEDist_le_one N γ p.1 p.2
    _ = 1 := by simp

/-- Finiteness of `MeasureTheory.truncPowerWasserstein` between probability measures. -/
@[simp]
theorem truncPowerWasserstein_ne_top (N γ : ℝ) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : truncPowerWasserstein N γ μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (truncPowerWasserstein_le_one N γ μ ν)

/-- Nonnegativity of `MeasureTheory.truncPowerWassersteinReal`. -/
theorem truncPowerWassersteinReal_nonneg (N γ : ℝ) (μ ν : Measure X) :
    0 ≤ truncPowerWassersteinReal N γ μ ν :=
  ENNReal.toReal_nonneg

/-- Unit upper bound for `MeasureTheory.truncPowerWassersteinReal` between probability measures. -/
theorem truncPowerWassersteinReal_le_one (N γ : ℝ) (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : truncPowerWassersteinReal N γ μ ν ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using truncPowerWasserstein_le_one N γ μ ν)

/-- Any coupling `π` of `μ` and `ν` gives a Lebesgue-integral upper bound on
`truncPowerWasserstein N γ μ ν`. -/
theorem truncPowerWasserstein_le_lintegral_of_isCoupling {N γ : ℝ} {π : Measure (X × X)}
    {μ ν : Measure X} (hπ : IsCoupling π μ ν) :
    truncPowerWasserstein N γ μ ν ≤ ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂π :=
  TauCeti.transportCost_le_lintegral hπ _

/-- Any coupling `π` of a finite measure `μ` and `ν` gives a Bochner-integral upper bound on
`truncPowerWassersteinReal N γ μ ν`. -/
theorem truncPowerWassersteinReal_le_integral_of_isCoupling [OpensMeasurableSpace X]
    [SecondCountableTopology X] {N γ : ℝ} (hN : 0 ≤ N) (hγ : 0 < γ) {π : Measure (X × X)}
    {μ ν : Measure X} [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    truncPowerWassersteinReal N γ μ ν ≤ ∫ p, truncPowerDist N γ p.1 p.2 ∂π := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  have hint : Integrable (fun p : X × X ↦ truncPowerDist N γ p.1 p.2) π :=
    Integrable.of_bound (measurable_truncPowerDist hγ).aestronglyMeasurable 1 <|
      Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (truncPowerDist_nonneg hN p.1 p.2)]
        exact truncPowerDist_le_one N γ p.1 p.2
  have hle : truncPowerWasserstein N γ μ ν ≤
      ENNReal.ofReal (∫ p, truncPowerDist N γ p.1 p.2 ∂π) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun p ↦ truncPowerDist_nonneg hN p.1 p.2)]
    exact truncPowerWasserstein_le_lintegral_of_isCoupling hπ
  exact ENNReal.toReal_le_of_le_ofReal
    (integral_nonneg fun p ↦ truncPowerDist_nonneg hN p.1 p.2) hle

/-- Two random variables `ξ` and `η` on a common finite measure space `(Ω, P)` with laws `μ` and
`ν` yield an expectation upper bound on `truncPowerWassersteinReal N γ μ ν`. -/
theorem truncPowerWassersteinReal_le_integral_of_hasLaw [OpensMeasurableSpace X]
    [SecondCountableTopology X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {N γ : ℝ} (hN : 0 ≤ N) (hγ : 0 < γ) {ξ η : Ω → X} {μ ν : Measure X}
    (hξ : HasLaw ξ μ P) (hη : HasLaw η ν P) :
    truncPowerWassersteinReal N γ μ ν ≤ ∫ ω, truncPowerDist N γ (ξ ω) (η ω) ∂P := by
  have : IsFiniteMeasure μ := hξ.isFiniteMeasure_iff.mp ‹_›
  have hπ : IsCoupling (P.map fun ω ↦ (ξ ω, η ω)) μ ν :=
    isCoupling_map_prodMk_of_aemeasurable hξ.aemeasurable hη.aemeasurable hξ.map_eq hη.map_eq
  refine (truncPowerWassersteinReal_le_integral_of_isCoupling hN hγ hπ).trans_eq ?_
  exact integral_map (hξ.aemeasurable.prodMk hη.aemeasurable)
    (measurable_truncPowerDist hγ).aestronglyMeasurable

/-- Monge-to-Kantorovich upper bound: any transport map `T` pushing `μ` to `ν` bounds
`truncPowerWassersteinReal N γ μ ν` by `∫ x, truncPowerDist N γ x (T x) ∂μ`. -/
theorem truncPowerWassersteinReal_le_integral_of_map [OpensMeasurableSpace X]
    [SecondCountableTopology X] {N γ : ℝ} (hN : 0 ≤ N) (hγ : 0 < γ) {μ ν : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : HasLaw T ν μ) :
    truncPowerWassersteinReal N γ μ ν ≤ ∫ x, truncPowerDist N γ x (T x) ∂μ :=
  truncPowerWassersteinReal_le_integral_of_hasLaw hN hγ
    ⟨aemeasurable_id, Measure.map_id⟩ hT

/-- Exact extended truncated-power Wasserstein distance between two Dirac measures. -/
theorem truncPowerWasserstein_dirac_dirac [OpensMeasurableSpace X] [SecondCountableTopology X]
    {N γ : ℝ} (hγ : 0 < γ) (x y : X) :
    truncPowerWasserstein N γ (Measure.dirac x) (Measure.dirac y) = truncPowerEDist N γ x y :=
  TauCeti.transportCost_dirac_dirac (measurable_truncPowerEDist hγ) x y

/-- Exact real truncated-power Wasserstein distance between two Dirac measures. -/
theorem truncPowerWassersteinReal_dirac_dirac [OpensMeasurableSpace X] [SecondCountableTopology X]
    {N γ : ℝ} (hN : 0 ≤ N) (hγ : 0 < γ) (x y : X) :
    truncPowerWassersteinReal N γ (Measure.dirac x) (Measure.dirac y) = truncPowerDist N γ x y := by
  rw [truncPowerWassersteinReal, truncPowerWasserstein_dirac_dirac hγ,
    toReal_truncPowerEDist hN]

/-- **Triangle inequality** for `truncPowerWasserstein N γ` on a Standard Borel second-countable
pseudometric space (`0 ≤ N`, `0 < γ ≤ 1`), proved by coupling gluing. -/
theorem truncPowerWasserstein_triangle [OpensMeasurableSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] {N γ : ℝ} (hN : 0 ≤ N) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {μ₁ μ₂ μ₃ : Measure X} [IsFiniteMeasure μ₂] :
    truncPowerWasserstein N γ μ₁ μ₃ ≤
      truncPowerWasserstein N γ μ₁ μ₂ + truncPowerWasserstein N γ μ₂ μ₃ := by
  rw [truncPowerWasserstein_def N γ μ₁ μ₂, truncPowerWasserstein_def N γ μ₂ μ₃]
  refine tsub_le_iff_right.mp (TauCeti.le_transportCost fun π hπ ↦ ?_)
  refine tsub_le_iff_right.mpr (tsub_le_iff_left.mp (TauCeti.le_transportCost fun σ hσ ↦ ?_))
  refine tsub_le_iff_left.mpr ?_
  have : IsFiniteMeasure σ := hσ.isFiniteMeasure
  have hc : Measurable fun p : X × X ↦ truncPowerEDist N γ p.1 p.2 := measurable_truncPowerEDist hγ
  obtain ⟨ζ, hζfst, hζsnd, hζcost⟩ :=
    MeasureTheory.Measure.exists_comp_lintegral_le_of_exists_glue
      (MeasureTheory.Measure.exists_glue_of_standardBorel_right π σ
        (hπ.snd_eq.trans hσ.fst_eq.symm))
      (c := fun p : X × X ↦ truncPowerEDist N γ p.1 p.2)
      hc hc (fun x y z ↦ truncPowerEDist_triangle hN hγ hγ1 x y z)
  have hζ : IsCoupling ζ μ₁ μ₃ := ⟨hζfst.trans hπ.fst_eq, hζsnd.trans hσ.snd_eq⟩
  exact (truncPowerWasserstein_le_lintegral_of_isCoupling hζ).trans hζcost

/-- **Triangle inequality** for `truncPowerWassersteinReal N γ` on probability measures over a
Standard Borel second-countable pseudometric space (`0 ≤ N`, `0 < γ ≤ 1`). -/
theorem truncPowerWassersteinReal_triangle [OpensMeasurableSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X] {N γ : ℝ} (hN : 0 ≤ N) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {μ₁ μ₂ μ₃ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] :
    truncPowerWassersteinReal N γ μ₁ μ₃ ≤
      truncPowerWassersteinReal N γ μ₁ μ₂ + truncPowerWassersteinReal N γ μ₂ μ₃ := by
  rw [truncPowerWassersteinReal, truncPowerWassersteinReal, truncPowerWassersteinReal,
    ← ENNReal.toReal_add (truncPowerWasserstein_ne_top N γ μ₁ μ₂)
      (truncPowerWasserstein_ne_top N γ μ₂ μ₃)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨truncPowerWasserstein_ne_top N γ μ₁ μ₂,
      truncPowerWasserstein_ne_top N γ μ₂ μ₃⟩)
    (truncPowerWasserstein_triangle hN hγ hγ1)

/-- **Total-variation domination (`ℝ≥0∞`)**: without any topological, countability, or
measurable-diagonal assumptions, for finite equal-mass measures `μ` and `ν` and `0 < γ`,
`truncPowerWasserstein N γ μ ν ≤ etvDist μ ν / 2`. -/
theorem truncPowerWasserstein_le_etvDist_div_two {N γ : ℝ} (hγ : 0 < γ) {μ ν : Measure X}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    truncPowerWasserstein N γ μ ν ≤ etvDist μ ν / 2 := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  have : IsFiniteMeasure (μ - (μ ⊓ ν)) := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure (ν - (μ ⊓ ν)) := isFiniteMeasure_of_le ν Measure.sub_le
  have hres : (μ - (μ ⊓ ν)) univ = (ν - (μ ⊓ ν)) univ := sub_inf_univ_eq hmass
  have hdiag : ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂(μ ⊓ ν).diagonalCoupling = 0 :=
    lintegral_diagonalCoupling_truncPowerEDist_eq_zero hγ (μ ⊓ ν)
  have hprod : ((μ - (μ ⊓ ν)) univ)⁻¹ *
      ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂((μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν))) ≤
      (μ - (μ ⊓ ν)) univ := by
    rcases eq_or_ne ((μ - (μ ⊓ ν)) univ) 0 with h0 | h0
    · have hzero : μ - (μ ⊓ ν) = 0 := Measure.measure_univ_eq_zero.mp h0
      simp [hzero]
    · have hne : (μ - (μ ⊓ ν)) univ ≠ ⊤ := measure_ne_top _ _
      calc ((μ - (μ ⊓ ν)) univ)⁻¹ *
            ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂((μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν)))
          ≤ ((μ - (μ ⊓ ν)) univ)⁻¹ *
            ∫⁻ _, (1 : ℝ≥0∞) ∂((μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν))) :=
            mul_le_mul' le_rfl (lintegral_mono fun p ↦ truncPowerEDist_le_one N γ p.1 p.2)
        _ = ((μ - (μ ⊓ ν)) univ)⁻¹ * ((μ - (μ ⊓ ν)) univ * (ν - (μ ⊓ ν)) univ) := by
            rw [lintegral_const, one_mul, ← univ_prod_univ, Measure.prod_prod]
        _ = (μ - (μ ⊓ ν)) univ := by
            rw [← hres, ← mul_assoc, ENNReal.inv_mul_cancel h0 hne, one_mul]
  calc truncPowerWasserstein N γ μ ν
      ≤ ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂(dobrushinCoupling μ ν) :=
        truncPowerWasserstein_le_lintegral_of_isCoupling (isCoupling_dobrushinCoupling hmass)
    _ = ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂(μ ⊓ ν).diagonalCoupling +
        ((μ - (μ ⊓ ν)) univ)⁻¹ *
          ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂((μ - (μ ⊓ ν)).prod (ν - (μ ⊓ ν))) := by
        rw [dobrushinCoupling_def, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    _ ≤ (μ - (μ ⊓ ν)) univ := by rw [hdiag, zero_add]; exact hprod
    _ = etvDist μ ν / 2 := by
        rw [etvDist_eq_two_mul_sub_inf_univ hmass, div_eq_mul_inv, mul_comm (2 : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **Total-variation domination (`ℝ`)**: for probability measures `μ` and `ν` on any measurable
pseudometric space and `0 < γ`, `truncPowerWassersteinReal N γ μ ν ≤ tvDist μ ν / 2`. -/
theorem truncPowerWassersteinReal_le_tvDist_div_two {N γ : ℝ} (hγ : 0 < γ) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    truncPowerWassersteinReal N γ μ ν ≤ tvDist μ ν / 2 := by
  have hle := ENNReal.toReal_mono
    (ENNReal.div_ne_top (etvDist_ne_top μ ν) two_ne_zero)
    (truncPowerWasserstein_le_etvDist_div_two (N := N) hγ (μ := μ) (ν := ν) (by simp))
  simpa [truncPowerWassersteinReal, tvDist, ENNReal.toReal_div] using hle

/-- Monotonicity of `truncPowerWasserstein N γ` in the scale parameter `N`. -/
@[gcongr]
theorem truncPowerWasserstein_mono_left {N₁ N₂ γ : ℝ} (hN : N₁ ≤ N₂) (μ ν : Measure X) :
    truncPowerWasserstein N₁ γ μ ν ≤ truncPowerWasserstein N₂ γ μ ν :=
  TauCeti.transportCost_mono fun p ↦ ENNReal.ofReal_le_ofReal (truncPowerDist_mono_left hN p.1 p.2)

/-- Antitonicity of `truncPowerWasserstein 1 γ` in the exponent `γ` for `0 ≤ γ₁ ≤ γ₂`. -/
@[gcongr]
theorem truncPowerWasserstein_one_le_of_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (μ ν : Measure X) :
    truncPowerWasserstein 1 γ₂ μ ν ≤ truncPowerWasserstein 1 γ₁ μ ν :=
  TauCeti.transportCost_mono fun p ↦
    ENNReal.ofReal_le_ofReal (truncPowerDist_one_le_of_le hγ₁ hγ p.1 p.2)

/-- Antitonicity of `truncPowerWassersteinReal 1 γ` in the exponent `γ` for `0 ≤ γ₁ ≤ γ₂`. -/
@[gcongr]
theorem truncPowerWassersteinReal_one_le_of_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    truncPowerWassersteinReal 1 γ₂ μ ν ≤ truncPowerWassersteinReal 1 γ₁ μ ν :=
  ENNReal.toReal_mono (truncPowerWasserstein_ne_top 1 γ₁ μ ν)
    (truncPowerWasserstein_one_le_of_le hγ₁ hγ μ ν)

/-- For `1 ≤ N`, `truncPowerWasserstein 1 γ μ ν ≤ truncPowerWasserstein N γ μ ν`. -/
theorem truncPowerWasserstein_one_le {N γ : ℝ} (hN : 1 ≤ N) (μ ν : Measure X) :
    truncPowerWasserstein 1 γ μ ν ≤ truncPowerWasserstein N γ μ ν :=
  truncPowerWasserstein_mono_left hN μ ν

/-- For `1 ≤ N`, `truncPowerWassersteinReal 1 γ μ ν ≤ truncPowerWassersteinReal N γ μ ν`. -/
theorem truncPowerWassersteinReal_one_le {N γ : ℝ} (hN : 1 ≤ N) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    truncPowerWassersteinReal 1 γ μ ν ≤ truncPowerWassersteinReal N γ μ ν :=
  ENNReal.toReal_mono (truncPowerWasserstein_ne_top N γ μ ν)
    (truncPowerWasserstein_one_le hN μ ν)

/-- For `1 ≤ N`, `truncPowerWasserstein N γ μ ν ≤ ENNReal.ofReal N * truncPowerWasserstein 1 γ μ ν`.
-/
theorem truncPowerWasserstein_le_mul_one {N γ : ℝ} (hN : 1 ≤ N) (μ ν : Measure X) :
    truncPowerWasserstein N γ μ ν ≤ ENNReal.ofReal N * truncPowerWasserstein 1 γ μ ν := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  calc truncPowerWasserstein N γ μ ν
      ≤ TauCeti.transportCost
          (fun p : X × X ↦ ENNReal.ofReal N * truncPowerEDist 1 γ p.1 p.2) μ ν := by
        refine TauCeti.transportCost_mono fun p ↦ ?_
        rw [truncPowerEDist, truncPowerEDist, ← ENNReal.ofReal_mul hN0.le]
        exact ENNReal.ofReal_le_ofReal (truncPowerDist_le_mul_one hN p.1 p.2)
    _ = ENNReal.ofReal N * truncPowerWasserstein 1 γ μ ν :=
        TauCeti.transportCost_const_mul (ENNReal.ofReal_pos.mpr hN0).ne' ENNReal.ofReal_ne_top

/-- For `1 ≤ N`, `truncPowerWassersteinReal N γ μ ν ≤ N * truncPowerWassersteinReal 1 γ μ ν`. -/
theorem truncPowerWassersteinReal_le_mul_one {N γ : ℝ} (hN : 1 ≤ N) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    truncPowerWassersteinReal N γ μ ν ≤ N * truncPowerWassersteinReal 1 γ μ ν := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (truncPowerWasserstein_ne_top 1 γ μ ν))
    (truncPowerWasserstein_le_mul_one (γ := γ) hN μ ν)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hN)] at hle

end TruncatedPowerWasserstein

/-! ### 3. Generalized coupling contraction and ball contraction -/

section Contraction

/-- **Scalar tail-to-Hölder bound**: for `0 ≤ M` and `0 < s`,
`min (M * s ^ (2 * γ)) 1 / s ^ γ ≤ Real.sqrt M`. -/
theorem min_mul_rpow_two_mul_one_div_rpow_le_sqrt {M γ s : ℝ} (hM : 0 ≤ M) (hs : 0 < s) :
    min (M * s ^ (2 * γ)) 1 / s ^ γ ≤ Real.sqrt M := by
  set a := s ^ γ
  have ha : 0 < a := Real.rpow_pos_of_pos hs γ
  have ha2 : s ^ (2 * γ) = a ^ 2 := by
    rw [mul_comm, Real.rpow_mul hs.le, Real.rpow_two]
  rw [ha2, div_le_iff₀ ha]
  have hsq : M * a ^ 2 = (Real.sqrt M * a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM]
  by_cases h1 : Real.sqrt M * a ≤ 1
  · refine (min_le_left _ _).trans ?_
    rw [hsq, sq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg M) ha.le) h1
  · push Not at h1
    exact (min_le_right _ _).trans h1.le

/-- **Generalized coupling contraction estimate**: on a Standard Borel second-countable pseudometric
space, if `N * dist x y ^ γ < 1` (`0 < N`, `0 < γ ≤ 1`), `π` couples `(μ₁, μ₂)` with small
contraction-failure tail
`π.real {p | dist x y / 2 ≤ dist p.1 p.2} ≤ min (M * dist x y ^ (2 * γ)) 1`, and
`tvDist μ₂ μ₃ / 2 ≤ C * dist x y ^ γ`, then
`truncPowerWassersteinReal N γ μ₁ μ₃ ≤ (2 ^ (-γ) + Real.sqrt M / N + C / N) * d_{N,γ}(x, y)`. -/
theorem truncPowerWassersteinReal_le_of_coupling_tail_of_tvDist
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    {N γ M C : ℝ} (hN : 0 < N) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hM : 0 ≤ M)
    {μ₁ μ₂ μ₃ : Measure X} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] {x y : X} (hxy : N * dist x y ^ γ < 1)
    {π : Measure (X × X)} (hπ : IsCoupling π μ₁ μ₂)
    (hπ_tail : π.real {p : X × X | dist x y / 2 ≤ dist p.1 p.2} ≤
      min (M * dist x y ^ (2 * γ)) 1)
    (htv : tvDist μ₂ μ₃ / 2 ≤ C * dist x y ^ γ) :
    truncPowerWassersteinReal N γ μ₁ μ₃ ≤
      (2 ^ (-γ) + Real.sqrt M / N + C / N) * truncPowerDist N γ x y := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  set A : Set (X × X) := {p : X × X | dist x y / 2 ≤ dist p.1 p.2}
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_dist
  -- Step 1: verify `0 < dist x y` from the tail bound on `A`.
  have hd_pos : 0 < dist x y := by
    rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
    · exfalso
      have hA_univ : A = univ := by
        ext p
        simp only [A, mem_ofPred_eq, mem_univ, iff_true, ← h0, zero_div]
        exact dist_nonneg
      have h2γ : (2 * γ) ≠ 0 := by positivity
      rw [hA_univ, probReal_univ, ← h0, Real.zero_rpow h2γ, mul_zero,
        min_eq_left zero_le_one] at hπ_tail
      linarith
    · exact hpos
  have hd_eq : truncPowerDist N γ x y = N * dist x y ^ γ := min_eq_left hxy.le
  set c₀ : ℝ := 2 ^ (-γ) * (N * dist x y ^ γ)
  have hc₀_nonneg : 0 ≤ c₀ := by positivity
  -- Step 2: bound `truncPowerEDist` pointwise by `c₀` off `A` and `1` on `A`, then integrate.
  have hpt : ∀ p : X × X,
      truncPowerEDist N γ p.1 p.2 ≤ ENNReal.ofReal c₀ + A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
    intro p
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp]
      exact (truncPowerEDist_le_one N γ p.1 p.2).trans le_add_self
    · rw [Set.indicator_of_notMem hp, add_zero]
      have hlt : dist p.1 p.2 < dist x y / 2 := lt_of_not_ge hp
      have hle : truncPowerDist N γ p.1 p.2 ≤ c₀ := by
        calc truncPowerDist N γ p.1 p.2
            ≤ N * dist p.1 p.2 ^ γ := truncPowerDist_le_mul_rpow N γ p.1 p.2
          _ ≤ N * (dist x y / 2) ^ γ := by gcongr
          _ = N * (dist x y ^ γ / 2 ^ γ) := by
              rw [Real.div_rpow dist_nonneg zero_le_two]
          _ = c₀ := by
              dsimp only [c₀]
              rw [Real.rpow_neg zero_le_two, div_eq_mul_inv]
              ring
      exact ENNReal.ofReal_le_ofReal hle
  have hW12_e : truncPowerWasserstein N γ μ₁ μ₂ ≤ ENNReal.ofReal c₀ + π A := by
    calc truncPowerWasserstein N γ μ₁ μ₂
        ≤ ∫⁻ p, truncPowerEDist N γ p.1 p.2 ∂π :=
          truncPowerWasserstein_le_lintegral_of_isCoupling hπ
      _ ≤ ∫⁻ p, (ENNReal.ofReal c₀ + A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ∂π :=
          lintegral_mono hpt
      _ = (∫⁻ _, ENNReal.ofReal c₀ ∂π) + ∫⁻ p, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂π :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal c₀ + π A := by
          rw [lintegral_const, measure_univ, mul_one, lintegral_indicator_const hA, one_mul]
  have hW12 : truncPowerWassersteinReal N γ μ₁ μ₂ ≤ c₀ + π.real A := by
    have hfin : ENNReal.ofReal c₀ + π A ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, measure_ne_top π A⟩
    have hto := ENNReal.toReal_mono hfin hW12_e
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top π A),
      ENNReal.toReal_ofReal hc₀_nonneg, ← measureReal_def] at hto
  -- Step 3: convert the tail bound and TV bound via the triangle inequality.
  have htail_bound : π.real A ≤ Real.sqrt M * dist x y ^ γ := by
    have hsc := min_mul_rpow_two_mul_one_div_rpow_le_sqrt (γ := γ) hM hd_pos
    have hrpow_pos : 0 < dist x y ^ γ := Real.rpow_pos_of_pos hd_pos γ
    exact hπ_tail.trans ((div_le_iff₀ hrpow_pos).mp hsc)
  have hW23 : truncPowerWassersteinReal N γ μ₂ μ₃ ≤ C * dist x y ^ γ :=
    (truncPowerWassersteinReal_le_tvDist_div_two hγ).trans htv
  have htri := truncPowerWassersteinReal_triangle hN.le hγ hγ1 (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃)
  calc truncPowerWassersteinReal N γ μ₁ μ₃
      ≤ truncPowerWassersteinReal N γ μ₁ μ₂ + truncPowerWassersteinReal N γ μ₂ μ₃ := htri
    _ ≤ (c₀ + Real.sqrt M * dist x y ^ γ) + C * dist x y ^ γ := by linarith
    _ = (2 ^ (-γ) + Real.sqrt M / N + C / N) * truncPowerDist N γ x y := by
        rw [hd_eq]
        have hNne : N ≠ 0 := hN.ne'
        dsimp only [c₀]
        field_simp [hNne]

/-- **Existence of a strict contraction threshold**: for any `0 < γ` and real constants `M, C`,
there exist `N₀ : ℕ` with `1 ≤ N₀` and `θ₁ ∈ Set.Ioo (2 ^ (-γ)) 1` such that
`2 ^ (-γ) + Real.sqrt M / N + C / N ≤ θ₁` for every real `N ≥ N₀`. -/
theorem exists_truncPower_contraction_factor {γ : ℝ} (hγ : 0 < γ) (M C : ℝ) :
    ∃ (N₀ : ℕ), 1 ≤ N₀ ∧ ∃ θ₁ ∈ Ioo ((2 : ℝ) ^ (-γ)) 1,
      ∀ N : ℝ, (N₀ : ℝ) ≤ N → 2 ^ (-γ) + Real.sqrt M / N + C / N ≤ θ₁ := by
  have h2lt : (2 : ℝ) ^ (-γ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) one_lt_two (neg_lt_zero.mpr hγ)
  set θ₁ : ℝ := (2 ^ (-γ) + 1) / 2
  have hθ_mem : θ₁ ∈ Ioo ((2 : ℝ) ^ (-γ)) 1 := ⟨by dsimp [θ₁]; linarith, by dsimp [θ₁]; linarith⟩
  set δ : ℝ := θ₁ - 2 ^ (-γ)
  have hδ : 0 < δ := by dsimp [δ]; linarith [hθ_mem.1]
  set K : ℝ := max (Real.sqrt M + C) 0
  set N₀ : ℕ := max 1 ⌈K / δ⌉₊
  refine ⟨N₀, le_max_left 1 _, θ₁, hθ_mem, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_left 1 ⌈K / δ⌉₊
    linarith
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  have hKdiv : K / δ ≤ N := by
    have h1 : K / δ ≤ (⌈K / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K / δ⌉₊ : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right 1 ⌈K / δ⌉₊
    linarith
  have hKmul : Real.sqrt M + C ≤ δ * N := by
    have hKle : Real.sqrt M + C ≤ K := le_max_left _ _
    have hKd : K ≤ δ * N := ((div_le_iff₀ hδ).mp hKdiv).trans_eq (mul_comm N δ)
    exact hKle.trans hKd
  have hdiv : (Real.sqrt M + C) / N ≤ δ := (div_le_iff₀ hNpos).mpr (by linarith)
  have hsum : Real.sqrt M / N + C / N = (Real.sqrt M + C) / N := (add_div _ _ _).symm
  dsimp [δ] at hdiv
  linarith

/-- **Independent-coupling ball contraction**: on a normed additive group `X` with measurable open
sets, if `0 < N`, `0 < γ`, `0 ≤ p`, and both probability measures `μ` and `ν` assign mass at least
`p` to the closed ball of radius `1 / (2 ^ (1 + 1 / γ) * N ^ (1 / γ))` around `0`, then
`truncPowerWassersteinReal N γ μ ν ≤ 1 - p ^ 2 / 2`. -/
theorem truncPowerWassersteinReal_le_one_sub_sq_div_two
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {N γ p : ℝ} (hN : 0 < N) (hγ : 0 < γ) (hp : 0 ≤ p) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : p ≤ μ.real {z : X | ‖z‖ ≤ 1 / (2 ^ (1 + 1 / γ) * N ^ (1 / γ))})
    (hν : p ≤ ν.real {z : X | ‖z‖ ≤ 1 / (2 ^ (1 + 1 / γ) * N ^ (1 / γ))}) :
    truncPowerWassersteinReal N γ μ ν ≤ 1 - p ^ 2 / 2 := by
  set R : ℝ := 1 / (2 ^ (1 + 1 / γ) * N ^ (1 / γ))
  set B : Set X := {z : X | ‖z‖ ≤ R}
  have hB : MeasurableSet B := isClosed_le continuous_norm continuous_const |>.measurableSet
  have hBB : MeasurableSet (B ×ˢ B) := hB.prod hB
  -- Step 1: evaluate `N * (2 * R) ^ γ = 1 / 2` and bound `truncPowerEDist` off/on `B ×ˢ B`.
  have h2R_rpow : N * (2 * R) ^ γ = 1 / 2 := by
    have h2pow : (2 : ℝ) ^ (1 + 1 / γ) = 2 * (2 : ℝ) ^ (1 / γ) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have h2R : 2 * R = (2 ^ (1 / γ) * N ^ (1 / γ))⁻¹ := by
      dsimp only [R]
      rw [h2pow]
      field_simp
    rw [h2R, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hN.le, one_div_mul_cancel hγ.ne',
      Real.rpow_one, Real.rpow_one]
    field_simp
  have hpt : ∀ z : X × X,
      truncPowerEDist N γ z.1 z.2 ≤
        (B ×ˢ B).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) z +
          (B ×ˢ B)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    intro z
    by_cases hz : z ∈ B ×ˢ B
    · rw [Set.indicator_of_mem hz, Set.indicator_of_notMem (not_notMem.mpr hz), add_zero]
      have hdist : dist z.1 z.2 ≤ 2 * R := by
        rw [dist_eq_norm]
        calc ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
          _ ≤ R + R := add_le_add hz.1 hz.2
          _ = 2 * R := (two_mul R).symm
      have hle : truncPowerDist N γ z.1 z.2 ≤ 1 / 2 := by
        calc truncPowerDist N γ z.1 z.2
            ≤ N * dist z.1 z.2 ^ γ := truncPowerDist_le_mul_rpow N γ z.1 z.2
          _ ≤ N * (2 * R) ^ γ := by gcongr
          _ = 1 / 2 := h2R_rpow
      exact ENNReal.ofReal_le_ofReal hle
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_mem hz, zero_add]
      exact truncPowerEDist_le_one N γ z.1 z.2
  -- Step 2: integrate against the product coupling `μ.prod ν` and apply the ball mass bounds.
  have hWe : truncPowerWasserstein N γ μ ν ≤
      ENNReal.ofReal (1 / 2) * (μ.prod ν) (B ×ˢ B) + (μ.prod ν) (B ×ˢ B)ᶜ := by
    calc truncPowerWasserstein N γ μ ν
        ≤ ∫⁻ z, truncPowerEDist N γ z.1 z.2 ∂(μ.prod ν) :=
          truncPowerWasserstein_le_lintegral_of_isCoupling (isCoupling_prod μ ν)
      _ ≤ ∫⁻ z, ((B ×ˢ B).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) z +
            (B ×ˢ B)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ∂(μ.prod ν) := lintegral_mono hpt
      _ = (∫⁻ z, (B ×ˢ B).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) z ∂(μ.prod ν)) +
            ∫⁻ z, (B ×ˢ B)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂(μ.prod ν) :=
          lintegral_add_left (measurable_const.indicator hBB) _
      _ = ENNReal.ofReal (1 / 2) * (μ.prod ν) (B ×ˢ B) + (μ.prod ν) (B ×ˢ B)ᶜ := by
          rw [lintegral_indicator_const hBB, lintegral_indicator_const hBB.compl, one_mul]
  have hcompl : ((μ.prod ν) (B ×ˢ B)ᶜ).toReal = 1 - μ.real B * ν.real B := by
    rw [measure_compl hBB (measure_ne_top _ _), measure_univ, Measure.prod_prod,
      ENNReal.toReal_sub_of_le (by
        calc μ B * ν B ≤ μ univ * ν univ :=
              mul_le_mul' (measure_mono (subset_univ B)) (measure_mono (subset_univ B))
          _ = 1 := by simp) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have hfin : ENNReal.ofReal (1 / 2) * (μ.prod ν) (B ×ˢ B) + (μ.prod ν) (B ×ˢ B)ᶜ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      measure_ne_top _ _⟩
  have hWreal : truncPowerWassersteinReal N γ μ ν ≤ 1 - μ.real B * ν.real B / 2 := by
    have hto := ENNReal.toReal_mono hfin hWe
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (measure_ne_top _ _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), Measure.prod_prod,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hcompl,
      ← truncPowerWassersteinReal_def] at hto
    linarith
  have hp2 : p ^ 2 ≤ μ.real B * ν.real B := by
    rw [sq]
    exact mul_le_mul hμ hν hp measureReal_nonneg
  linarith

end Contraction

/-! ### 4. Concrete examples and sharpness counterexample on `ℝ` -/

section Examples

/-- Explicit evaluation on `ℝ`: for `N = 2` and `γ = 1 / 2`, the truncated-power Wasserstein
distance between `δ_0` and `δ_{1/16}` equals `1 / 2`. -/
theorem truncPowerWassersteinReal_dirac_zero_inv_sixteen :
    truncPowerWassersteinReal 2 (1 / 2)
      (Measure.dirac (0 : ℝ)) (Measure.dirac ((1 : ℝ) / 16)) = 1 / 2 := by
  rw [truncPowerWassersteinReal_dirac_dirac (by norm_num) (by norm_num), truncPowerDist_apply,
    Real.dist_eq]
  have hsqrt : |(0 : ℝ) - 1 / 16| ^ ((1 : ℝ) / 2) = 1 / 4 := by
    rw [← Real.sqrt_eq_rpow, show |(0 : ℝ) - 1 / 16| = (1 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- Sharpness of `γ ≤ 1` in `truncPowerDist_triangle`: for `γ = 2 > 1`, `truncPowerDist 1 2`
fails the triangle inequality at `0, 1 / 2, 1` on `ℝ`. -/
theorem not_truncPowerDist_triangle_sq :
    ¬ (truncPowerDist 1 2 (0 : ℝ) 1 ≤
      truncPowerDist 1 2 (0 : ℝ) (1 / 2) + truncPowerDist 1 2 (1 / 2 : ℝ) 1) := by
  simp only [truncPowerDist_apply, Real.dist_eq, one_mul]
  norm_num

end Examples

end MeasureTheory
