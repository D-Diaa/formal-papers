/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Quadratically Regularized Optimal Transport

Foundational definitions and variational bounds for quadratically regularized optimal transport
(QOT) on measurable spaces: the extended-real $L^2(\mu \otimes \nu)$ penalty and the
quadratically regularized transport cost $\mathrm{QOT}_\varepsilon(c; \mu, \nu)$.

## Main declarations
* `MeasureTheory.quadraticallyRegularizedL2Penalty`: extended-real $L^2(\mu \otimes \nu)$
  penalty of a coupling $\pi$ relative to a reference measure $R$, with the Cauchy–Schwarz lower
  bound `MeasureTheory.one_le_quadraticallyRegularizedL2Penalty`.
* `MeasureTheory.quadraticallyRegularizedTransportCost`: quadratically regularized optimal
  transport cost $\mathrm{QOT}_\varepsilon(c; \mu, \nu)$, with monotonicity, zero-temperature
  reduction, product-coupling upper bound, value-gap penalty control, and constant-cost and Dirac
  evaluations.
-/

public section

open TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Quadratic $L^2$ coupling penalty and regularized transport cost -/

section QOTCost

variable {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} {μ : Measure X} {ν : Measure Y}

/-- The extended-real quadratic $L^2(R)$ penalty of a measure `π` relative to `R`, defined as
`∫⁻ z, (π.rnDeriv R z) ^ 2 ∂R` when `π ≪ R` and `⊤` otherwise. -/
noncomputable def quadraticallyRegularizedL2Penalty (π R : Measure (X × Y)) : ℝ≥0∞ :=
  by
    classical
    exact if π ≪ R then ∫⁻ z, (π.rnDeriv R z) ^ 2 ∂R else ⊤

/-- Unfolding lemma for `quadraticallyRegularizedL2Penalty` under absolute continuity. -/
theorem quadraticallyRegularizedL2Penalty_of_ac {π R : Measure (X × Y)} (hπ : π ≪ R) :
    quadraticallyRegularizedL2Penalty π R = ∫⁻ z, (π.rnDeriv R z) ^ 2 ∂R := by
  classical
  simp [quadraticallyRegularizedL2Penalty, hπ]

/-- Unfolding lemma for `quadraticallyRegularizedL2Penalty` when `¬ (π ≪ R)`. -/
theorem quadraticallyRegularizedL2Penalty_of_not_ac {π R : Measure (X × Y)} (hπ : ¬ π ≪ R) :
    quadraticallyRegularizedL2Penalty π R = ⊤ := by
  classical
  simp [quadraticallyRegularizedL2Penalty, hπ]

/-- The quadratic $L^2(R)$ penalty of a probability measure `R` with respect to itself is `1`. -/
@[simp]
theorem quadraticallyRegularizedL2Penalty_self (R : Measure (X × Y)) [IsProbabilityMeasure R] :
    quadraticallyRegularizedL2Penalty R R = 1 := by
  rw [quadraticallyRegularizedL2Penalty_of_ac (Measure.AbsolutelyContinuous.refl R)]
  have h : (fun z ↦ (R.rnDeriv R z) ^ 2) =ᵐ[R] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [R.rnDeriv_self] with z hz
    simp [hz]
  rw [lintegral_congr_ae h, lintegral_const, measure_univ, one_mul]

/-- For probability measures `π` and `R`, the quadratic $L^2(R)$ penalty is at least `1`. -/
theorem one_le_quadraticallyRegularizedL2Penalty (π R : Measure (X × Y))
    [IsProbabilityMeasure π] [IsProbabilityMeasure R] :
    1 ≤ quadraticallyRegularizedL2Penalty π R := by
  by_cases hac : π ≪ R
  · rw [quadraticallyRegularizedL2Penalty_of_ac hac]
    have h1 : ∫⁻ z, π.rnDeriv R z ∂R = 1 := by
      rw [Measure.lintegral_rnDeriv hac, measure_univ]
    have hpt : ∀ z, 2 * π.rnDeriv R z ≤ (π.rnDeriv R z) ^ 2 + 1 := by
      intro z
      cases hval : π.rnDeriv R z using ENNReal.recTopCoe with
      | top => simp
      | coe r =>
        exact_mod_cast (by nlinarith [sq_nonneg ((r : ℝ) - 1)] :
          (2 : ℝ) * r ≤ (r : ℝ) ^ 2 + 1)
    have hint : ∫⁻ z, 2 * π.rnDeriv R z ∂R ≤ ∫⁻ z, ((π.rnDeriv R z) ^ 2 + 1) ∂R :=
      lintegral_mono hpt
    rw [lintegral_const_mul' 2 _ (by norm_num), h1, mul_one,
      lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul] at hint
    have h2 : (1 : ℝ≥0∞) + 1 ≤ (∫⁻ z, (π.rnDeriv R z) ^ 2 ∂R) + 1 := by
      simpa [one_add_one_eq_two] using hint
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp h2
  · rw [quadraticallyRegularizedL2Penalty_of_not_ac hac]
    exact le_top

/-- The quadratically regularized optimal transport cost of `μ` and `ν` for cost `c` and
regularization parameter `ε : ℝ≥0`, defined as the infimum of
`∫⁻ z, c z ∂π + (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν)` over all
couplings `π` of `μ` and `ν`. -/
noncomputable def quadraticallyRegularizedTransportCost
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν),
    (∫⁻ z, c z ∂π + (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν))

/-- Defining infimum representation of `quadraticallyRegularizedTransportCost`. -/
theorem quadraticallyRegularizedTransportCost_def
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (μ : Measure X) (ν : Measure Y) :
    quadraticallyRegularizedTransportCost c ε μ ν =
      ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν),
        (∫⁻ z, c z ∂π + (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν)) := by
  unfold quadraticallyRegularizedTransportCost
  rfl

/-- Every coupling bounds the quadratically regularized transport cost from above. -/
theorem quadraticallyRegularizedTransportCost_le {π : Measure (X × Y)} (hπ : IsCoupling π μ ν)
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) :
    quadraticallyRegularizedTransportCost c ε μ ν ≤
      ∫⁻ z, c z ∂π + (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) :=
  iInf₂_le π hπ

/-- A lower bound valid for every coupling bounds `quadraticallyRegularizedTransportCost` below. -/
theorem le_quadraticallyRegularizedTransportCost {a : ℝ≥0∞}
    (h : ∀ π, IsCoupling π μ ν →
      a ≤ ∫⁻ z, c z ∂π + (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν)) :
    a ≤ quadraticallyRegularizedTransportCost c ε μ ν :=
  le_iInf₂ h

/-- Characterization of `quadraticallyRegularizedTransportCost c ε μ ν < a`. -/
theorem quadraticallyRegularizedTransportCost_lt_iff {a : ℝ≥0∞} :
    quadraticallyRegularizedTransportCost c ε μ ν < a ↔
      ∃ π, IsCoupling π μ ν ∧
        ∫⁻ z, c z ∂π + (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) < a := by
  simp only [quadraticallyRegularizedTransportCost, iInf_lt_iff, exists_prop]

/-- Monotonicity of `quadraticallyRegularizedTransportCost` in the cost and regularization. -/
theorem quadraticallyRegularizedTransportCost_mono {c c' : X × Y → ℝ≥0∞} {ε ε' : ℝ≥0}
    (hc : c ≤ c') (hε : ε ≤ ε') (μ : Measure X) (ν : Measure Y) :
    quadraticallyRegularizedTransportCost c ε μ ν ≤
      quadraticallyRegularizedTransportCost c' ε' μ ν := by
  refine iInf₂_mono fun π _ ↦ add_le_add (lintegral_mono hc) ?_
  gcongr

/-- At zero regularization, `quadraticallyRegularizedTransportCost` equals `transportCost`. -/
@[simp]
theorem quadraticallyRegularizedTransportCost_zero
    (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    quadraticallyRegularizedTransportCost c 0 μ ν = transportCost c μ ν := by
  simp [quadraticallyRegularizedTransportCost, transportCost_def]

/-- The quadratically regularized transport cost dominates the unregularized transport cost. -/
theorem transportCost_le_quadraticallyRegularizedTransportCost
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (μ : Measure X) (ν : Measure Y) :
    transportCost c μ ν ≤ quadraticallyRegularizedTransportCost c ε μ ν := by
  rw [transportCost_def]
  exact iInf₂_mono fun _ _ ↦ le_self_add

/-- Testing the product coupling `μ.prod ν` bounds `quadraticallyRegularizedTransportCost` by
`∫⁻ z, c z ∂(μ.prod ν) + ε / 2`. -/
theorem quadraticallyRegularizedTransportCost_le_lintegral_prod_add_half
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) :
    quadraticallyRegularizedTransportCost c ε μ ν ≤
      ∫⁻ z, c z ∂(μ.prod ν) + (ε : ℝ≥0∞) / 2 := by
  calc
    quadraticallyRegularizedTransportCost c ε μ ν
      ≤ ∫⁻ z, c z ∂(μ.prod ν) +
          (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty (μ.prod ν) (μ.prod ν) :=
        quadraticallyRegularizedTransportCost_le (isCoupling_prod μ ν) c ε
    _ = ∫⁻ z, c z ∂(μ.prod ν) + (ε : ℝ≥0∞) / 2 := by
        rw [quadraticallyRegularizedL2Penalty_self, mul_one]

/-- For an optimal coupling `π` attaining `quadraticallyRegularizedTransportCost`, the quadratic
penalty term is bounded above by the value gap `QOT_ε - OT` whenever `OT < ⊤`. -/
theorem le_quadraticallyRegularizedTransportCost_sub_transportCost_of_opt
    {π : Measure (X × Y)} (hπ : IsCoupling π μ ν)
    (hfin : transportCost c μ ν ≠ ⊤)
    (hopt : ∫⁻ z, c z ∂π + (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) =
      quadraticallyRegularizedTransportCost c ε μ ν) :
    (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) ≤
      quadraticallyRegularizedTransportCost c ε μ ν - transportCost c μ ν := by
  have hot : transportCost c μ ν ≤ ∫⁻ z, c z ∂π := transportCost_le_lintegral hπ c
  have h1 : (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) +
      transportCost c μ ν ≤
      (quadraticallyRegularizedTransportCost c ε μ ν - transportCost c μ ν) +
        transportCost c μ ν := by
    rw [tsub_add_cancel_of_le (transportCost_le_quadraticallyRegularizedTransportCost c ε μ ν)]
    calc
      (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) + transportCost c μ ν
        ≤ (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) + ∫⁻ z, c z ∂π :=
          add_le_add_right hot _
      _ = ∫⁻ z, c z ∂π + (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) :=
          add_comm _ _
      _ = quadraticallyRegularizedTransportCost c ε μ ν := hopt
  exact (ENNReal.add_le_add_iff_right hfin).mp h1

/-- For a constant cost `a`, `quadraticallyRegularizedTransportCost` of two probability measures
equals `a + ε / 2`. -/
@[simp]
theorem quadraticallyRegularizedTransportCost_const
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : ℝ≥0∞) (ε : ℝ≥0) :
    quadraticallyRegularizedTransportCost (fun _ ↦ a) ε μ ν = a + (ε : ℝ≥0∞) / 2 := by
  apply le_antisymm
  · calc
      quadraticallyRegularizedTransportCost (fun _ ↦ a) ε μ ν
        ≤ ∫⁻ _, a ∂(μ.prod ν) + (ε : ℝ≥0∞) / 2 :=
          quadraticallyRegularizedTransportCost_le_lintegral_prod_add_half _ ε
      _ = a + (ε : ℝ≥0∞) / 2 := by simp
  · refine le_quadraticallyRegularizedTransportCost fun π hπ ↦ ?_
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hcost : ∫⁻ _, a ∂π = a := by simp
    rw [hcost]
    have hmul : (ε : ℝ≥0∞) / 2 * 1 ≤
        (ε : ℝ≥0∞) / 2 * quadraticallyRegularizedL2Penalty π (μ.prod ν) :=
      mul_le_mul_right (one_le_quadraticallyRegularizedL2Penalty π (μ.prod ν)) ((ε : ℝ≥0∞) / 2)
    rw [mul_one] at hmul
    exact add_le_add_right hmul a

/-- For Dirac measures, `quadraticallyRegularizedTransportCost` evaluates to `c (x, y) + ε / 2`. -/
@[simp]
theorem quadraticallyRegularizedTransportCost_dirac_dirac
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (c : X × Y → ℝ≥0∞) (ε : ℝ≥0) (x : X) (y : Y) :
    quadraticallyRegularizedTransportCost c ε (Measure.dirac x) (Measure.dirac y) =
      c (x, y) + (ε : ℝ≥0∞) / 2 := by
  apply le_antisymm
  · calc
      quadraticallyRegularizedTransportCost c ε (Measure.dirac x) (Measure.dirac y)
        ≤ ∫⁻ z, c z ∂((Measure.dirac x).prod (Measure.dirac y)) + (ε : ℝ≥0∞) / 2 :=
          quadraticallyRegularizedTransportCost_le_lintegral_prod_add_half c ε
      _ = c (x, y) + (ε : ℝ≥0∞) / 2 := by
          rw [Measure.dirac_prod_dirac, lintegral_dirac]
  · refine le_quadraticallyRegularizedTransportCost fun π hπ ↦ ?_
    have hpi : π = (Measure.dirac x).prod (Measure.dirac y) := by
      rw [Measure.dirac_prod_dirac]
      exact hπ.eq_dirac
    rw [hpi, quadraticallyRegularizedL2Penalty_self, mul_one,
      Measure.dirac_prod_dirac, lintegral_dirac]

end QOTCost

end MeasureTheory
