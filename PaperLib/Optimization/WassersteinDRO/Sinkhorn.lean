/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.Optimization.WassersteinDRO.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Entropic.Stability
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# General-Prior Sinkhorn Distance and Ambiguity Ball Correspondences

Reusable theory of the Sinkhorn optimal transport discrepancy with an arbitrary prior measure
`ν` and the associated Sinkhorn distributionally robust ambiguity balls:

1. **General-cost Sinkhorn discrepancy (`Optimization.sinkhornCost`) and Sinkhorn distance
   (`Optimization.sinkhornEDist`)**: the infimum over couplings `π ∈ Π(μ, ρ)` of
   `∫⁻ z, c z ∂π + δ * klDiv π (μ.prod ν)`, recovering `TauCeti.transportCost` / `W₁` at `δ = 0`.
2. **Prior-disintegration identity**: for probability measures `μ, ρ, ν` on standard Borel spaces
   and any coupling `π ∈ Π(μ, ρ)`, `klDiv π (μ.prod ν) = klDiv π (μ.prod ρ) + klDiv ρ ν`,
   yielding `sinkhornCost c δ ν μ ρ = TauCeti.entropicTransportCost c δ μ ρ + δ * klDiv ρ ν`.
3. **Weak lower semicontinuity, finite moments, attainment, convexity, and weak compactness**:
   joint weak lower semicontinuity on Polish Borel spaces, finite first-moment inheritance and
   bounds in `Optimization.sinkhornProbaBall`, optimal coupling attainment, convexity in the second
   marginal, tightness, and weak compactness.
4. **Continuity in the first marginal along `WassersteinSpace 1`**: gluing `W₁`-optimal plans
   with `klDiv` data processing gives `Tendsto` of `sinkhornEDist δ ν (μs i) ρ` in `ℝ≥0∞`.
5. **Hemicontinuity of the Sinkhorn ball correspondence**: upper and lower hemicontinuity (and
   hence `MeasureTheory.IsContinuousCorrespondence`) for continuous `WassersteinSpace 1`-valued
   center maps.

## Main declarations

- `InformationTheory.klDiv_coupling_prod_eq_add`: disintegration of `klDiv π (μ.prod ν)`.
- `Optimization.sinkhornCost`, `Optimization.sinkhornEDist`, `Optimization.sinkhornBall`,
  `Optimization.sinkhornProbaBall` and their APIs (`_def`, `_iff`, `_zero`, monotonicity).
- `Optimization.sinkhornCost_eq_entropicTransportCost_add`,
  `Optimization.sinkhornEDist_eq_entropicTransportCost_add`.
- `Optimization.lowerSemicontinuous_sinkhornCost`,
  `Optimization.lowerSemicontinuous_sinkhornEDist`,
  `Optimization.exists_isCoupling_eq_sinkhornCost`,
  `Optimization.exists_isCoupling_eq_sinkhornEDist`,
  `Optimization.sinkhornCost_convex`, `Optimization.sinkhornEDist_convex`.
- `Optimization.hasFiniteMoment_of_mem_sinkhornProbaBall`,
  `Optimization.lintegral_edist_le_of_mem_sinkhornProbaBall`,
  `Optimization.integral_dist_le_of_mem_sinkhornProbaBall`,
  `Optimization.isTightMeasureSet_sinkhornProbaBall`,
  `Optimization.isTightMeasureSet_sinkhornProbaBall_of_pos`,
  `Optimization.isCompact_sinkhornProbaBall`, `Optimization.isCompact_sinkhornProbaBall_of_pos`.
- `Optimization.tendsto_sinkhornEDist_of_tendsto_wassersteinSpace`.
- `Optimization.upperHemicontinuous_sinkhornProbaBall`,
  `Optimization.lowerHemicontinuous_sinkhornProbaBall`,
  `Optimization.isContinuousCorrespondence_sinkhornProbaBall`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal ProbabilityTheory Topology

section KLDisintegration

namespace InformationTheory

/-- **Prior-disintegration identity for couplings.** For probability measures `μ, ρ, ν` on
standard Borel spaces and any coupling `π` of `μ` and `ρ`, the relative entropy of `π` against
`μ.prod ν` splits additively into `klDiv π (μ.prod ρ) + klDiv ρ ν`. -/
theorem klDiv_coupling_prod_eq_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] {μ : Measure X} {ρ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {π : Measure (X × Y)} (hπ : IsCoupling π μ ρ) :
    klDiv π (μ.prod ν) = klDiv π (μ.prod ρ) + klDiv ρ ν := by
  have hne : Nonempty X := μ.nonempty_of_neZero
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let πs : Measure (Y × X) := π.map Prod.swap
  have hπs : IsCoupling πs ρ μ := hπ.swap
  have hdis : ρ ⊗ₘ πs.condKernel = πs := hπs.compProd_condKernel
  have hkl1 : klDiv π (μ.prod ν) = klDiv πs (ν.prod μ) := by
    refine le_antisymm ?_ ?_
    · have hswap := klDiv_map_le πs (ν.prod μ) measurable_swap
      simpa only [πs, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
        Measure.map_id, Measure.prod_swap] using hswap
    · simpa only [πs, Measure.prod_swap] using klDiv_map_le π (μ.prod ν) measurable_swap
  have hkl2 : klDiv π (μ.prod ρ) = klDiv πs (ρ.prod μ) := by
    refine le_antisymm ?_ ?_
    · have hswap := klDiv_map_le πs (ρ.prod μ) measurable_swap
      simpa only [πs, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
        Measure.map_id, Measure.prod_swap] using hswap
    · simpa only [πs, Measure.prod_swap] using klDiv_map_le π (μ.prod ρ) measurable_swap
  rw [hkl1, hkl2, ← hdis, ← Measure.compProd_const (μ := ν) (ν := μ),
    ← Measure.compProd_const (μ := ρ) (ν := μ), klDiv_compProd_eq_add, add_comm]

end InformationTheory

end KLDisintegration

namespace Optimization

section SinkhornCost

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The general-prior Sinkhorn optimal transport cost between `μ` and `ρ` with cost `c`,
regularization temperature `δ : ℝ≥0`, and prior `ν : Measure Y`:
`⨅ π ∈ Π(μ, ρ), (∫⁻ z, c z ∂π + δ * klDiv π (μ.prod ν))`. -/
@[expose] def sinkhornCost (c : X × Y → ℝ≥0∞) (δ : ℝ≥0) (ν : Measure Y)
    (μ : Measure X) (ρ : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ρ),
    (∫⁻ z, c z ∂π + (δ : ℝ≥0∞) * klDiv π (μ.prod ν))

/-- Definitional formula for `Optimization.sinkhornCost`. -/
theorem sinkhornCost_def (c : X × Y → ℝ≥0∞) (δ : ℝ≥0) (ν : Measure Y)
    (μ : Measure X) (ρ : Measure Y) :
    sinkhornCost c δ ν μ ρ =
      ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ρ),
        (∫⁻ z, c z ∂π + (δ : ℝ≥0∞) * klDiv π (μ.prod ν)) :=
  rfl

/-- Every coupling of `μ` and `ρ` yields an upper bound on `Optimization.sinkhornCost`. -/
theorem sinkhornCost_le {μ : Measure X} {ρ : Measure Y} {π : Measure (X × Y)}
    (hπ : IsCoupling π μ ρ) (c : X × Y → ℝ≥0∞) (δ : ℝ≥0) (ν : Measure Y) :
    sinkhornCost c δ ν μ ρ ≤ ∫⁻ z, c z ∂π + (δ : ℝ≥0∞) * klDiv π (μ.prod ν) :=
  iInf₂_le π hπ

/-- A lower bound on every coupling of `μ` and `ρ` yields a lower bound on
`Optimization.sinkhornCost`. -/
theorem le_sinkhornCost {c : X × Y → ℝ≥0∞} {δ : ℝ≥0} {ν : Measure Y}
    {μ : Measure X} {ρ : Measure Y} {a : ℝ≥0∞}
    (h : ∀ π, IsCoupling π μ ρ → a ≤ ∫⁻ z, c z ∂π + (δ : ℝ≥0∞) * klDiv π (μ.prod ν)) :
    a ≤ sinkhornCost c δ ν μ ρ :=
  le_iInf₂ h

/-- Characterization of strict upper bounds on `Optimization.sinkhornCost`. -/
theorem sinkhornCost_lt_iff {c : X × Y → ℝ≥0∞} {δ : ℝ≥0} {ν : Measure Y}
    {μ : Measure X} {ρ : Measure Y} {a : ℝ≥0∞} :
    sinkhornCost c δ ν μ ρ < a ↔
      ∃ π, IsCoupling π μ ρ ∧ ∫⁻ z, c z ∂π + (δ : ℝ≥0∞) * klDiv π (μ.prod ν) < a := by
  simp only [sinkhornCost, iInf_lt_iff, exists_prop]

/-- `Optimization.sinkhornCost` is monotone in both the cost `c` and the regularization `δ`. -/
theorem sinkhornCost_mono {c c' : X × Y → ℝ≥0∞} (hc : c ≤ c') {δ δ' : ℝ≥0} (hδ : δ ≤ δ')
    (ν : Measure Y) (μ : Measure X) (ρ : Measure Y) :
    sinkhornCost c δ ν μ ρ ≤ sinkhornCost c' δ' ν μ ρ :=
  iInf₂_mono fun _ _ ↦ add_le_add (lintegral_mono hc) (by gcongr)

/-- At temperature `δ = 0`, `Optimization.sinkhornCost` reduces to `TauCeti.transportCost`. -/
@[simp]
theorem sinkhornCost_zero (c : X × Y → ℝ≥0∞) (ν : Measure Y) (μ : Measure X) (ρ : Measure Y) :
    sinkhornCost c 0 ν μ ρ = transportCost c μ ρ := by
  simp [sinkhornCost, transportCost_def]

/-- `TauCeti.transportCost` is bounded above by `Optimization.sinkhornCost`. -/
theorem transportCost_le_sinkhornCost (c : X × Y → ℝ≥0∞) (δ : ℝ≥0) (ν : Measure Y)
    (μ : Measure X) (ρ : Measure Y) :
    transportCost c μ ρ ≤ sinkhornCost c δ ν μ ρ := by
  rw [← sinkhornCost_zero c ν μ ρ]
  exact sinkhornCost_mono le_rfl (bot_le : (0 : ℝ≥0) ≤ δ) ν μ ρ

/-- Evaluating at the product coupling `μ.prod ν` bounds `sinkhornCost` when `ρ = ν`. -/
theorem sinkhornCost_self_prior_le (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X × Y → ℝ≥0∞) (δ : ℝ≥0) :
    sinkhornCost c δ ν μ ν ≤ ∫⁻ z, c z ∂μ.prod ν :=
  (sinkhornCost_le (isCoupling_prod μ ν) c δ ν).trans_eq (by simp)

/-- **Decomposition of general-prior Sinkhorn cost into entropic OT and prior KL divergence.**
For probability measures `μ, ρ, ν` with `X` standard Borel,
`sinkhornCost c δ ν μ ρ = entropicTransportCost c δ μ ρ + δ * klDiv ρ ν`. -/
theorem sinkhornCost_eq_entropicTransportCost_add [StandardBorelSpace X]
    (c : X × Y → ℝ≥0∞) (δ : ℝ≥0) (ν : Measure Y) (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    sinkhornCost c δ ν μ ρ =
      entropicTransportCost c δ μ ρ + (δ : ℝ≥0∞) * klDiv ρ ν := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
    obtain ⟨h1, _⟩ := ENNReal.add_ne_top.mp hfin.ne
    obtain ⟨π, hπ, hπlt⟩ := entropicTransportCost_lt_iff.1
      (ENNReal.lt_add_right h1 (ENNReal.coe_pos.2 hε).ne')
    refine (sinkhornCost_le hπ c δ ν).trans ?_
    rw [klDiv_coupling_prod_eq_add hπ, mul_add, ← add_assoc]
    exact (add_le_add hπlt.le le_rfl).trans_eq (add_right_comm _ _ _)
  · refine le_sinkhornCost fun π hπ ↦ ?_
    rw [klDiv_coupling_prod_eq_add hπ, mul_add, ← add_assoc]
    exact add_le_add (entropicTransportCost_le hπ c δ) le_rfl

/-- **Convexity of `sinkhornCost` in the second marginal.** For any `a, b : ℝ≥0` with `a + b = 1`,
measures `ρ₁, ρ₂`, and probability measures `μ, ν`, `sinkhornCost c δ ν μ (a • ρ₁ + b • ρ₂)` is at
most `a * sinkhornCost c δ ν μ ρ₁ + b * sinkhornCost c δ ν μ ρ₂`. -/
theorem sinkhornCost_convex (c : X × Y → ℝ≥0∞) (δ : ℝ≥0) (ν : Measure Y) (μ : Measure X)
    (ρ₁ ρ₂ : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ≥0} (hab : a + b = 1) :
    sinkhornCost c δ ν μ ((a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂) ≤
      (a : ℝ≥0∞) * sinkhornCost c δ ν μ ρ₁ + (b : ℝ≥0∞) * sinkhornCost c δ ν μ ρ₂ := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 1 := by simpa using hab
    simp [hb]
  rcases eq_or_ne b 0 with rfl | hb
  · have ha1 : a = 1 := by simpa using hab
    simp [ha1]
  by_cases h1 : sinkhornCost c δ ν μ ρ₁ = ∞
  · simp [h1, ha]
  by_cases h2 : sinkhornCost c δ ν μ ρ₂ = ∞
  · simp [h2, hb]
  refine ENNReal.le_of_forall_pos_le_add fun η _ hfin ↦ ?_
  have hηa : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos (by positivity)
  have hlt1 : sinkhornCost c δ ν μ ρ₁ < sinkhornCost c δ ν μ ρ₁ + η / 2 :=
    ENNReal.lt_add_right h1 hηa.ne'
  have hlt2 : sinkhornCost c δ ν μ ρ₂ < sinkhornCost c δ ν μ ρ₂ + η / 2 :=
    ENNReal.lt_add_right h2 hηa.ne'
  obtain ⟨π₁, hπ₁, hπ₁lt⟩ := sinkhornCost_lt_iff.1 hlt1
  obtain ⟨π₂, hπ₂, hπ₂lt⟩ := sinkhornCost_lt_iff.1 hlt2
  have : IsProbabilityMeasure π₁ := hπ₁.isProbabilityMeasure
  have : IsProbabilityMeasure π₂ := hπ₂.isProbabilityMeasure
  have habE : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  have hπ_mix : IsCoupling ((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂) μ
      ((a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂) := by
    have h := (hπ₁.smul (a : ℝ≥0∞)).add (hπ₂.smul (b : ℝ≥0∞))
    rwa [← add_smul, habE, one_smul] at h
  calc sinkhornCost c δ ν μ ((a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂)
      ≤ ∫⁻ z, c z ∂((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂) +
          (δ : ℝ≥0∞) * klDiv ((a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂) (μ.prod ν) :=
        sinkhornCost_le hπ_mix c δ ν
    _ ≤ ((a : ℝ≥0∞) * ∫⁻ z, c z ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, c z ∂π₂) +
          (δ : ℝ≥0∞) * ((a : ℝ≥0∞) * klDiv π₁ (μ.prod ν) + (b : ℝ≥0∞) * klDiv π₂ (μ.prod ν)) := by
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
        refine add_le_add le_rfl (mul_le_mul_right ?_ _)
        have hkl := klDiv_smul_add_smul_le (μ := π₁) (ν := π₂) (ρ := μ.prod ν) hab
        simpa [Measure.coe_nnreal_smul] using hkl
    _ = (a : ℝ≥0∞) * (∫⁻ z, c z ∂π₁ + (δ : ℝ≥0∞) * klDiv π₁ (μ.prod ν)) +
          (b : ℝ≥0∞) * (∫⁻ z, c z ∂π₂ + (δ : ℝ≥0∞) * klDiv π₂ (μ.prod ν)) := by ring
    _ ≤ (a : ℝ≥0∞) * (sinkhornCost c δ ν μ ρ₁ + η / 2) +
          (b : ℝ≥0∞) * (sinkhornCost c δ ν μ ρ₂ + η / 2) :=
        add_le_add (mul_le_mul_right hπ₁lt.le _) (mul_le_mul_right hπ₂lt.le _)
    _ = ((a : ℝ≥0∞) * sinkhornCost c δ ν μ ρ₁ + (b : ℝ≥0∞) * sinkhornCost c δ ν μ ρ₂) +
          ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * (η / 2) := by ring
    _ ≤ ((a : ℝ≥0∞) * sinkhornCost c δ ν μ ρ₁ + (b : ℝ≥0∞) * sinkhornCost c δ ν μ ρ₂) + η := by
        rw [habE, one_mul]
        exact add_le_add le_rfl ENNReal.half_le_self

end SinkhornCost

section SinkhornEDist

variable {X : Type*} [MeasurableSpace X] [EDist X]

/-- The Sinkhorn optimal transport discrepancy between `μ` and `ρ` with prior `ν` and
regularization `δ : ℝ≥0`, using the ground extended distance `edist`. -/
@[expose] def sinkhornEDist (δ : ℝ≥0) (ν μ ρ : Measure X) : ℝ≥0∞ :=
  sinkhornCost (fun z : X × X ↦ edist z.1 z.2) δ ν μ ρ

/-- Definitional formula for `Optimization.sinkhornEDist`. -/
theorem sinkhornEDist_def (δ : ℝ≥0) (ν μ ρ : Measure X) :
    sinkhornEDist δ ν μ ρ = sinkhornCost (fun z : X × X ↦ edist z.1 z.2) δ ν μ ρ :=
  rfl

/-- `Optimization.sinkhornEDist` is monotone in the regularization parameter `δ`. -/
theorem sinkhornEDist_mono_temp {δ δ' : ℝ≥0} (hδ : δ ≤ δ') (ν μ ρ : Measure X) :
    sinkhornEDist δ ν μ ρ ≤ sinkhornEDist δ' ν μ ρ :=
  sinkhornCost_mono le_rfl hδ ν μ ρ

/-- At `δ = 0`, `Optimization.sinkhornEDist` coincides with `TauCeti.wassersteinEDist 1`
whenever `edist` is jointly measurable. -/
@[simp]
theorem sinkhornEDist_zero (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (ν μ ρ : Measure X) :
    sinkhornEDist 0 ν μ ρ = wassersteinEDist 1 μ ρ := by
  rw [sinkhornEDist_def, sinkhornCost_zero, wassersteinEDist_one_eq_transportCost hd]

/-- The `1`-Wasserstein distance is bounded above by `Optimization.sinkhornEDist`. -/
theorem wassersteinEDist_one_le_sinkhornEDist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (δ : ℝ≥0) (ν μ ρ : Measure X) :
    wassersteinEDist 1 μ ρ ≤ sinkhornEDist δ ν μ ρ := by
  rw [← sinkhornEDist_zero hd ν μ ρ]
  exact sinkhornEDist_mono_temp (bot_le : (0 : ℝ≥0) ≤ δ) ν μ ρ

/-- Decomposition of `Optimization.sinkhornEDist` into entropic transport cost and prior KL
divergence on standard Borel spaces. -/
theorem sinkhornEDist_eq_entropicTransportCost_add [StandardBorelSpace X]
    (δ : ℝ≥0) (ν μ ρ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    sinkhornEDist δ ν μ ρ =
      entropicTransportCost (fun z : X × X ↦ edist z.1 z.2) δ μ ρ +
        (δ : ℝ≥0∞) * klDiv ρ ν :=
  sinkhornCost_eq_entropicTransportCost_add _ δ ν μ ρ

/-- Convexity of `Optimization.sinkhornEDist` in the second marginal. -/
theorem sinkhornEDist_convex (δ : ℝ≥0) (ν μ ρ₁ ρ₂ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ≥0} (hab : a + b = 1) :
    sinkhornEDist δ ν μ ((a : ℝ≥0∞) • ρ₁ + (b : ℝ≥0∞) • ρ₂) ≤
      (a : ℝ≥0∞) * sinkhornEDist δ ν μ ρ₁ + (b : ℝ≥0∞) * sinkhornEDist δ ν μ ρ₂ :=
  sinkhornCost_convex _ δ ν μ ρ₁ ρ₂ hab

/-- The Sinkhorn distance ambiguity ball on `Measure X` of radius `ε` centered at `μ` with
support constraint `S`, regularization `δ`, and prior `ν`. -/
@[expose] def sinkhornBall (δ : ℝ≥0) (ν : Measure X) (S : Set X) (μ : Measure X) (ε : ℝ) :
    Set (Measure X) :=
  {ρ | IsProbabilityMeasure ρ ∧ ρ Sᶜ = 0 ∧ sinkhornEDist δ ν μ ρ ≤ ENNReal.ofReal ε}

/-- Definitional formula for `Optimization.sinkhornBall`. -/
theorem sinkhornBall_def (δ : ℝ≥0) (ν : Measure X) (S : Set X) (μ : Measure X) (ε : ℝ) :
    sinkhornBall δ ν S μ ε =
      {ρ | IsProbabilityMeasure ρ ∧ ρ Sᶜ = 0 ∧ sinkhornEDist δ ν μ ρ ≤ ENNReal.ofReal ε} :=
  rfl

/-- Membership characterization for `Optimization.sinkhornBall`. -/
@[simp]
theorem mem_sinkhornBall_iff {δ : ℝ≥0} {ν : Measure X} {S : Set X} {μ : Measure X} {ε : ℝ}
    {ρ : Measure X} :
    ρ ∈ sinkhornBall δ ν S μ ε ↔
      IsProbabilityMeasure ρ ∧ ρ Sᶜ = 0 ∧ sinkhornEDist δ ν μ ρ ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- At `δ = 0`, `Optimization.sinkhornBall` agrees with `Optimization.transportAmbiguityBall`
for the ground extended distance. -/
theorem sinkhornBall_zero_eq_transportAmbiguityBall
    (ν : Measure X) (S : Set X) (μ : Measure X) (ε : ℝ) :
    sinkhornBall 0 ν S μ ε =
      transportAmbiguityBall (fun z : X × X ↦ edist z.1 z.2) S μ ε := by
  ext ρ
  simp [sinkhornEDist_def, sinkhornCost_zero]

/-- `Optimization.sinkhornBall` is monotone in the radius `ε`. -/
theorem sinkhornBall_mono_radius (δ : ℝ≥0) (ν : Measure X) (S : Set X) (μ : Measure X)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    sinkhornBall δ ν S μ ε₁ ⊆ sinkhornBall δ ν S μ ε₂ := fun _ h ↦
  ⟨h.1, h.2.1, h.2.2.trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- `Optimization.sinkhornBall` is antitone in the regularization parameter `δ`. -/
theorem sinkhornBall_anti_temp {δ₁ δ₂ : ℝ≥0} (hδ : δ₁ ≤ δ₂) (ν : Measure X) (S : Set X)
    (μ : Measure X) (ε : ℝ) :
    sinkhornBall δ₂ ν S μ ε ⊆ sinkhornBall δ₁ ν S μ ε := fun _ h ↦
  ⟨h.1, h.2.1, (sinkhornEDist_mono_temp hδ ν μ _).trans h.2.2⟩

/-- The Sinkhorn distance ambiguity ball on `ProbabilityMeasure X` of radius `ε` centered at `μ`
with regularization `δ` and prior `ν`. -/
@[expose] def sinkhornProbaBall (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (ε : ℝ) :
    Set (ProbabilityMeasure X) :=
  {ρ | sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal ε}

/-- Definitional formula for `Optimization.sinkhornProbaBall`. -/
theorem sinkhornProbaBall_def (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (ε : ℝ) :
    sinkhornProbaBall δ ν μ ε =
      {ρ | sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal ε} :=
  rfl

/-- Membership characterization for `Optimization.sinkhornProbaBall`. -/
@[simp]
theorem mem_sinkhornProbaBall_iff {δ : ℝ≥0} {ν μ ρ : ProbabilityMeasure X} {ε : ℝ} :
    ρ ∈ sinkhornProbaBall δ ν μ ε ↔
      sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure ≤ ENNReal.ofReal ε :=
  Iff.rfl

/-- `Optimization.sinkhornProbaBall` is monotone in the radius `ε`. -/
theorem sinkhornProbaBall_mono_radius (δ : ℝ≥0) (ν μ : ProbabilityMeasure X)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    sinkhornProbaBall δ ν μ ε₁ ⊆ sinkhornProbaBall δ ν μ ε₂ := fun _ h ↦
  le_trans h (ENNReal.ofReal_le_ofReal hε)

/-- `Optimization.sinkhornProbaBall` is antitone in the regularization parameter `δ`. -/
theorem sinkhornProbaBall_anti_temp {δ₁ δ₂ : ℝ≥0} (hδ : δ₁ ≤ δ₂)
    (ν μ : ProbabilityMeasure X) (ε : ℝ) :
    sinkhornProbaBall δ₂ ν μ ε ⊆ sinkhornProbaBall δ₁ ν μ ε := fun ρ h ↦
  (sinkhornEDist_mono_temp hδ ν.toMeasure μ.toMeasure ρ.toMeasure).trans h

end SinkhornEDist

section LowerSemicontinuous

/-- **Joint weak lower semicontinuity of general-prior Sinkhorn cost.** On Polish Borel spaces,
for a lower semicontinuous cost `c`, `sinkhornCost c δ ν μ ρ` is jointly weakly lower
semicontinuous in `(μ, ρ)`. -/
theorem lowerSemicontinuous_sinkhornCost {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (δ : ℝ≥0) (ν : ProbabilityMeasure Y) :
    LowerSemicontinuous fun q : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      sinkhornCost c δ ν.toMeasure q.1.toMeasure q.2.toMeasure := by
  have heq :
      (fun q : ProbabilityMeasure X × ProbabilityMeasure Y ↦
        sinkhornCost c δ ν.toMeasure q.1.toMeasure q.2.toMeasure) =
      fun q : ProbabilityMeasure X × ProbabilityMeasure Y ↦
        entropicTransportCost c δ q.1.toMeasure q.2.toMeasure +
          (δ : ℝ≥0∞) * klDiv q.2.toMeasure ν.toMeasure := by
    ext q
    exact sinkhornCost_eq_entropicTransportCost_add c δ ν.toMeasure q.1.toMeasure q.2.toMeasure
  rw [heq]
  refine (lowerSemicontinuous_entropicTransportCost hc δ).add ?_
  have hkl : LowerSemicontinuous fun q : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      klDiv q.2.toMeasure ν.toMeasure :=
    lowerSemicontinuous_klDiv_probabilityMeasure.comp (continuous_snd.prodMk continuous_const)
  exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous hkl
    fun _ _ h ↦ mul_le_mul_right h _

/-- **Joint weak lower semicontinuity of the Sinkhorn discrepancy.** On a Polish Borel
pseudometric space, `sinkhornEDist δ ν μ ρ` is jointly weakly lower semicontinuous in `(μ, ρ)`. -/
theorem lowerSemicontinuous_sinkhornEDist {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (δ : ℝ≥0) (ν : ProbabilityMeasure X) :
    LowerSemicontinuous fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
      sinkhornEDist δ ν.toMeasure q.1.toMeasure q.2.toMeasure :=
  lowerSemicontinuous_sinkhornCost continuous_edist.lowerSemicontinuous δ ν

/-- **Existence of an optimal coupling for general-prior Sinkhorn cost.** On Polish Borel spaces
with lower semicontinuous cost `c`, the infimum defining `sinkhornCost` is attained on `Π(μ, ρ)`. -/
theorem exists_isCoupling_eq_sinkhornCost {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (δ : ℝ≥0)
    (ν : ProbabilityMeasure Y) (μ : ProbabilityMeasure X) (ρ : ProbabilityMeasure Y) :
    ∃ π : ProbabilityMeasure (X × Y),
      IsCoupling π.toMeasure μ.toMeasure ρ.toMeasure ∧
      ∫⁻ z, c z ∂π.toMeasure + (δ : ℝ≥0∞) * klDiv π.toMeasure (μ.toMeasure.prod ν.toMeasure) =
        sinkhornCost c δ ν.toMeasure μ.toMeasure ρ.toMeasure := by
  let S : Set (ProbabilityMeasure (X × Y)) :=
    {π | IsCoupling π.toMeasure μ.toMeasure ρ.toMeasure}
  have hSne : S.Nonempty := ⟨⟨μ.toMeasure.prod ρ.toMeasure, inferInstance⟩,
    isCoupling_prod μ.toMeasure ρ.toMeasure⟩
  have hScomp : IsCompact S := isCompact_setOfPred_isCoupling_of_polishSpace μ ρ
  let F : ProbabilityMeasure (X × Y) → ℝ≥0∞ := fun π ↦
    ∫⁻ z, c z ∂π.toMeasure + (δ : ℝ≥0∞) * klDiv π.toMeasure (μ.toMeasure.prod ν.toMeasure)
  let _ : PseudoMetricSpace (X × Y) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
  have hF_lsc : LowerSemicontinuous F := by
    refine (lowerSemicontinuous_lintegral_probabilityMeasure hc).add ?_
    have hkl : LowerSemicontinuous fun π : ProbabilityMeasure (X × Y) ↦
        klDiv π.toMeasure (μ.toMeasure.prod ν.toMeasure) :=
      lowerSemicontinuous_klDiv_probabilityMeasure.comp
        (continuous_id.prodMk
          (continuous_const (y := ⟨μ.toMeasure.prod ν.toMeasure, inferInstance⟩)))
    exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous hkl
      fun _ _ h ↦ mul_le_mul_right h _
  obtain ⟨π, hπS, hπmin⟩ := LowerSemicontinuousOn.exists_isMinOn hSne hScomp
    (hF_lsc.lowerSemicontinuousOn S)
  refine ⟨π, hπS, le_antisymm ?_ (sinkhornCost_le hπS c δ ν.toMeasure)⟩
  refine le_sinkhornCost fun γ hγ ↦ ?_
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  exact hπmin (show (⟨γ, inferInstance⟩ : ProbabilityMeasure (X × Y)) ∈ S from hγ)

/-- **Existence of an optimal coupling for the Sinkhorn discrepancy.** -/
theorem exists_isCoupling_eq_sinkhornEDist {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (δ : ℝ≥0) (ν μ ρ : ProbabilityMeasure X) :
    ∃ π : ProbabilityMeasure (X × X),
      IsCoupling π.toMeasure μ.toMeasure ρ.toMeasure ∧
      ∫⁻ z, edist z.1 z.2 ∂π.toMeasure +
          (δ : ℝ≥0∞) * klDiv π.toMeasure (μ.toMeasure.prod ν.toMeasure) =
        sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure :=
  exists_isCoupling_eq_sinkhornCost continuous_edist.lowerSemicontinuous δ ν μ ρ

end LowerSemicontinuous

section MomentsAndCompactness

section Moments

variable {X : Type*} [PseudoMetricSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Triangle-inequality bound on the first moment of any measure in a Sinkhorn ball:
`∫⁻ y, edist x₀ y ∂ρ ≤ ∫⁻ x, edist x₀ x ∂μ + ENNReal.ofReal ε`. -/
theorem lintegral_edist_le_of_mem_sinkhornProbaBall {δ : ℝ≥0} {ν μ ρ : ProbabilityMeasure X}
    {ε : ℝ} (hρ : ρ ∈ sinkhornProbaBall δ ν μ ε) (x₀ : X) :
    ∫⁻ y, edist x₀ y ∂(ρ : Measure X) ≤
      ∫⁻ x, edist x₀ x ∂(μ : Measure X) + ENNReal.ofReal ε := by
  have hm_x0 : Measurable (edist x₀) := (continuous_const.edist continuous_id).measurable
  have hm_xy : Measurable (fun z : X × X ↦ edist z.1 z.2) := measurable_edist
  have hW₁ : wassersteinEDist 1 (μ : Measure X) (ρ : Measure X) ≤ ENNReal.ofReal ε :=
    (wassersteinEDist_one_le_sinkhornEDist hm_xy δ ν.toMeasure μ.toMeasure ρ.toMeasure).trans hρ
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hlt : wassersteinEDist 1 (μ : Measure X) (ρ : Measure X) < ENNReal.ofReal ε + η :=
    hW₁.trans_lt (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.coe_pos.2 hη).ne')
  obtain ⟨π, hπ, hπlt⟩ := wassersteinEDist_lt_iff.1 hlt
  have h_snd : ∫⁻ z : X × X, edist x₀ z.2 ∂π = ∫⁻ y, edist x₀ y ∂π.snd :=
    (lintegral_map hm_x0 measurable_snd).symm
  have h_fst : ∫⁻ z : X × X, edist x₀ z.1 ∂π = ∫⁻ x, edist x₀ x ∂π.fst :=
    (lintegral_map hm_x0 measurable_fst).symm
  calc ∫⁻ y, edist x₀ y ∂(ρ : Measure X)
      = ∫⁻ z : X × X, edist x₀ z.2 ∂π := by rw [h_snd, hπ.snd_eq]
    _ ≤ ∫⁻ z : X × X, (edist x₀ z.1 + edist z.1 z.2) ∂π :=
          lintegral_mono fun z ↦ edist_triangle x₀ z.1 z.2
    _ = ∫⁻ z : X × X, edist x₀ z.1 ∂π + ∫⁻ z : X × X, edist z.1 z.2 ∂π :=
          lintegral_add_left (hm_x0.comp measurable_fst) _
    _ = ∫⁻ x, edist x₀ x ∂(μ : Measure X) + eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π := by
          rw [h_fst, hπ.fst_eq, eLpNorm_one_eq_lintegral_eNorm hm_xy.aestronglyMeasurable]
          simp [eNorm_eq_self]
    _ ≤ ∫⁻ x, edist x₀ x ∂(μ : Measure X) + (ENNReal.ofReal ε + η) :=
          add_le_add le_rfl hπlt.le
    _ = (∫⁻ x, edist x₀ x ∂(μ : Measure X) + ENNReal.ofReal ε) + η := by
          rw [add_assoc]

/-- Every probability measure in a Sinkhorn ball centered at a finite-first-moment measure has
finite first moment. -/
theorem hasFiniteMoment_of_mem_sinkhornProbaBall {δ : ℝ≥0} {ν μ ρ : ProbabilityMeasure X}
    {ε : ℝ} (hμ : HasFiniteMoment 1 (μ : Measure X))
    (hρ : ρ ∈ sinkhornProbaBall δ ν μ ε) :
    HasFiniteMoment 1 (ρ : Measure X) := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact hE.elim ρ.nonempty.some
  have hbd := lintegral_edist_le_of_mem_sinkhornProbaBall hρ x₀
  have hμfin : ∫⁻ x, edist x₀ x ∂(μ : Measure X) ≠ ∞ := by
    have hm := (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (p := 1) one_ne_zero
      ENNReal.one_ne_top x₀ (μ : Measure X)).1 hμ
    simpa using hm
  have hρfin : ∫⁻ y, edist x₀ y ∂(ρ : Measure X) < ∞ :=
    hbd.trans_lt (ENNReal.add_lt_top.2 ⟨hμfin.lt_top, ENNReal.ofReal_lt_top⟩)
  exact (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (p := 1) one_ne_zero
    ENNReal.one_ne_top x₀ (ρ : Measure X)).2 (by simpa using hρfin.ne)

/-- Real-valued first-moment bound on a Sinkhorn ball around a finite-first-moment measure for
`0 ≤ ε`. -/
theorem integral_dist_le_of_mem_sinkhornProbaBall {δ : ℝ≥0} {ν μ ρ : ProbabilityMeasure X}
    {ε : ℝ} (hε : 0 ≤ ε) (hμ : HasFiniteMoment 1 (μ : Measure X))
    (hρ : ρ ∈ sinkhornProbaBall δ ν μ ε) (x₀ : X) :
    ∫ y, dist x₀ y ∂(ρ : Measure X) ≤ ∫ x, dist x₀ x ∂(μ : Measure X) + ε := by
  have hρmom : HasFiniteMoment 1 (ρ : Measure X) := hasFiniteMoment_of_mem_sinkhornProbaBall hμ hρ
  have hLip : LipschitzWith 1 (dist x₀) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm x₀ x, dist_comm x₀ y]
    exact abs_dist_sub_le x y x₀
  have hμint : Integrable (fun x ↦ dist x₀ x) (μ : Measure X) :=
    hμ.integrable_of_lipschitzWith hLip
  have hρint : Integrable (fun y ↦ dist x₀ y) (ρ : Measure X) :=
    hρmom.integrable_of_lipschitzWith hLip
  have hl := lintegral_edist_le_of_mem_sinkhornProbaBall hρ x₀
  have hofR : ENNReal.ofReal (∫ y, dist x₀ y ∂(ρ : Measure X)) ≤
      ENNReal.ofReal (∫ x, dist x₀ x ∂(μ : Measure X) + ε) := by
    rw [ofReal_integral_eq_lintegral_ofReal hρint (ae_of_all _ fun _ ↦ dist_nonneg),
      ENNReal.ofReal_add (integral_nonneg fun _ ↦ dist_nonneg) hε,
      ofReal_integral_eq_lintegral_ofReal hμint (ae_of_all _ fun _ ↦ dist_nonneg)]
    simpa only [edist_dist] using hl
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg fun _ ↦ dist_nonneg) hε)).1
    hofR

/-- **Tightness of Sinkhorn balls at any temperature `δ ≥ 0` on proper Polish spaces.** -/
theorem isTightMeasureSet_sinkhornProbaBall [ProperSpace X] (δ : ℝ≥0)
    (ν μ : ProbabilityMeasure X) (hμ : HasFiniteMoment 1 (μ : Measure X)) (ε : ℝ) :
    IsTightMeasureSet
      {((ρ : ProbabilityMeasure X) : Measure X) | ρ ∈ sinkhornProbaBall δ ν μ ε} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro η hη
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact hE.elim μ.nonempty.some
  have hμfin : ∫⁻ x, edist x₀ x ∂(μ : Measure X) ≠ ∞ := by
    have hm := (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (p := 1) one_ne_zero
      ENNReal.one_ne_top x₀ (μ : Measure X)).1 hμ
    simpa using hm
  set C : ℝ≥0∞ := ∫⁻ x, edist x₀ x ∂(μ : Measure X) + ENNReal.ofReal ε
  have hC : C ≠ ∞ := ENNReal.add_ne_top.2 ⟨hμfin, ENNReal.ofReal_ne_top⟩
  rcases le_or_gt 1 η with hη1 | hη1
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨ρ, -, rfl⟩
    simpa using hη1
  have hη_ne_top : η ≠ ∞ := (hη1.trans_le le_top).ne_top
  obtain ⟨R, hRpos, hCR⟩ : ∃ R : ℝ, 0 < R ∧ C / ENNReal.ofReal R ≤ η := by
    set R0 : ℝ := (C.toReal / η.toReal) + 1
    have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_ne_top
    refine ⟨R0, by positivity, ?_⟩
    have hR0_pos : (0 : ℝ) < R0 := by positivity
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hR0_pos).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_toReal hη_ne_top,
      ← ENNReal.ofReal_mul hηr.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hηr.le hR0_pos.le)]
    have hdiv : C.toReal / η.toReal ≤ R0 := le_add_of_nonneg_right zero_le_one
    calc C.toReal = η.toReal * (C.toReal / η.toReal) := by field_simp
      _ ≤ η.toReal * R0 := mul_le_mul_of_nonneg_left hdiv hηr.le
  refine ⟨Metric.closedBall x₀ R, isCompact_closedBall x₀ R, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  have hmarkov : ENNReal.ofReal R * (ρ : Measure X) (Metric.closedBall x₀ R)ᶜ ≤
      ∫⁻ y, edist x₀ y ∂(ρ : Measure X) := by
    calc ENNReal.ofReal R * (ρ : Measure X) (Metric.closedBall x₀ R)ᶜ
        = ∫⁻ _ in (Metric.closedBall x₀ R)ᶜ, ENNReal.ofReal R ∂(ρ : Measure X) := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ y in (Metric.closedBall x₀ R)ᶜ, edist x₀ y ∂(ρ : Measure X) := by
            refine setLIntegral_mono_ae' (Metric.isClosed_closedBall.measurableSet.compl)
              (ae_of_all _ fun y hy ↦ ?_)
            simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
            rw [edist_dist, dist_comm]
            exact ENNReal.ofReal_le_ofReal hy.le
      _ ≤ ∫⁻ y, edist x₀ y ∂(ρ : Measure X) := setLIntegral_le_lintegral _ _
  have hmle := hmarkov.trans (lintegral_edist_le_of_mem_sinkhornProbaBall hρ x₀)
  exact ((ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hRpos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])).trans hCR

end Moments

section PolishCompactness

variable {X : Type*} [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Tightness of positive-temperature Sinkhorn balls on arbitrary Polish spaces** (without
`ProperSpace`), via the KL sublevel-set criterion. -/
theorem isTightMeasureSet_sinkhornProbaBall_of_pos
    {δ : ℝ≥0} (hδ : 0 < δ) (ν μ : ProbabilityMeasure X) (ε : ℝ) :
    IsTightMeasureSet
      {((ρ : ProbabilityMeasure X) : Measure X) | ρ ∈ sinkhornProbaBall δ ν μ ε} := by
  have htight_ν : IsTightMeasureSet {(ν : Measure X)} := isTightMeasureSet_singleton
  have hsub : {((ρ : ProbabilityMeasure X) : Measure X) | ρ ∈ sinkhornProbaBall δ ν μ ε} ⊆
      {ρ : Measure X | IsFiniteMeasure ρ ∧ klDiv ρ (ν : Measure X) ≤ ENNReal.ofReal ε / δ} := by
    rintro _ ⟨ρ, hρ, rfl⟩
    refine ⟨inferInstance, ?_⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hδ.ne'))
      (Or.inl ENNReal.coe_ne_top), mul_comm]
    calc (δ : ℝ≥0∞) * klDiv (ρ : Measure X) (ν : Measure X)
        ≤ entropicTransportCost (fun z : X × X ↦ edist z.1 z.2) δ (μ : Measure X)
            (ρ : Measure X) + (δ : ℝ≥0∞) * klDiv (ρ : Measure X) (ν : Measure X) :=
          le_add_self
      _ = sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure :=
          (sinkhornEDist_eq_entropicTransportCost_add δ ν.toMeasure μ.toMeasure ρ.toMeasure).symm
      _ ≤ ENNReal.ofReal ε := hρ
  exact (isTightMeasureSet_setOf_klDiv_le htight_ν
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.coe_ne_zero.2 hδ.ne'))).subset hsub

/-- **Weak compactness of Sinkhorn balls at any temperature `δ ≥ 0` on proper Polish spaces.** -/
theorem isCompact_sinkhornProbaBall [ProperSpace X]
    (δ : ℝ≥0) (ν μ : ProbabilityMeasure X) (hμ : HasFiniteMoment 1 (μ : Measure X)) (ε : ℝ) :
    IsCompact (sinkhornProbaBall δ ν μ ε) := by
  have hclosed : IsClosed (sinkhornProbaBall δ ν μ ε) := by
    have hsc : LowerSemicontinuous fun ρ : ProbabilityMeasure X ↦
        sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure :=
      (lowerSemicontinuous_sinkhornEDist δ ν).comp
        ((continuous_const (y := μ)).prodMk continuous_id)
    exact hsc.isClosed_preimage (ENNReal.ofReal ε)
  exact (isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_sinkhornProbaBall δ ν μ hμ ε)).of_isClosed_subset hclosed subset_closure

/-- **Weak compactness of positive-temperature Sinkhorn balls on arbitrary Polish spaces.** -/
theorem isCompact_sinkhornProbaBall_of_pos
    {δ : ℝ≥0} (hδ : 0 < δ) (ν μ : ProbabilityMeasure X) (ε : ℝ) :
    IsCompact (sinkhornProbaBall δ ν μ ε) := by
  have hclosed : IsClosed (sinkhornProbaBall δ ν μ ε) := by
    have hsc : LowerSemicontinuous fun ρ : ProbabilityMeasure X ↦
        sinkhornEDist δ ν.toMeasure μ.toMeasure ρ.toMeasure :=
      (lowerSemicontinuous_sinkhornEDist δ ν).comp
        ((continuous_const (y := μ)).prodMk continuous_id)
    exact hsc.isClosed_preimage (ENNReal.ofReal ε)
  exact (isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_sinkhornProbaBall_of_pos hδ ν μ ε)).of_isClosed_subset hclosed subset_closure

end PolishCompactness

end MomentsAndCompactness

section ContinuityInWasserstein

/-- **Continuity of the Sinkhorn discrepancy in the first marginal under `W₁`-convergence.**
Let `μs` converge to `μ` in `TauCeti.WassersteinSpace 1 X`. Then `sinkhornEDist δ ν (μs i) ρ`
converges to `sinkhornEDist δ ν μ ρ` in `ℝ≥0∞` (even when `sinkhornEDist` takes value `∞`). -/
theorem tendsto_sinkhornEDist_of_tendsto_wassersteinSpace {X ι : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} (δ : ℝ≥0) (ν ρ : ProbabilityMeasure X)
    {μs : ι → WassersteinSpace 1 X} {μ : WassersteinSpace 1 X}
    (hμ : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ sinkhornEDist δ ν.toMeasure
        ((μs i : ProbabilityMeasure X) : Measure X) (ρ : Measure X))
      l (𝓝 (sinkhornEDist δ ν.toMeasure ((μ : ProbabilityMeasure X) : Measure X)
        (ρ : Measure X))) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · have hμw : Tendsto (fun i ↦ (μs i : ProbabilityMeasure X)) l
        (𝓝 (μ : ProbabilityMeasure X)) :=
      (WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
        (p := 1) (by simp) (Nonempty.some ρ.nonempty)).1 hμ |>.1
    exact ((lowerSemicontinuous_sinkhornEDist δ ν).le_liminf
      ((μ : ProbabilityMeasure X), ρ)).trans
        ((hμw.prodMk_nhds tendsto_const_nhds).liminf_le_liminf_comp)
  · have hne : Nonempty X := ρ.nonempty
    have hW₁_lim : Tendsto (fun i ↦ wassersteinEDist 1
        ((μs i : ProbabilityMeasure X) : Measure X)
        ((μ : ProbabilityMeasure X) : Measure X)) l (𝓝 0) := by
      have hed := hμ.edist (tendsto_const_nhds (x := μ))
      simpa only [WassersteinSpace.edist_def, edist_self] using hed
    rw [sinkhornEDist_def]
    refine le_sinkhornCost fun π hπ ↦ ?_
    let V : ℝ≥0∞ := ∫⁻ z : X × X, edist z.1 z.2 ∂π +
      (δ : ℝ≥0∞) * klDiv π (((μ : ProbabilityMeasure X) : Measure X).prod (ν : Measure X))
    have hle_i : ∀ i : ι, sinkhornEDist δ ν.toMeasure
        ((μs i : ProbabilityMeasure X) : Measure X) (ρ : Measure X) ≤
        wassersteinEDist 1 ((μs i : ProbabilityMeasure X) : Measure X)
          ((μ : ProbabilityMeasure X) : Measure X) + V := fun i ↦ by
      obtain ⟨γi, hγi, hγi_cost⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist
        (p := 1) one_ne_zero ENNReal.one_ne_top
        (μ := ((μs i : ProbabilityMeasure X) : Measure X))
        (ν := ((μ : ProbabilityMeasure X) : Measure X))
        ⟨_, isCoupling_prod _ _⟩
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have : IsProbabilityMeasure γi := hγi.isProbabilityMeasure
      let κ : ProbabilityTheory.Kernel (X × X) X :=
        ProbabilityTheory.Kernel.comap π.condKernel Prod.snd measurable_snd
      let αi_left : Measure ((X × X) × X) := γi ⊗ₘ κ
      let αi : Measure (X × X × X) := αi_left.map MeasurableEquiv.prodAssoc
      have hdis_π : ((μ : ProbabilityMeasure X) : Measure X) ⊗ₘ π.condKernel = π :=
        hπ.compProd_condKernel
      have hfst_α : αi.map (Prod.map id Prod.fst) = γi := by
        have hcomp : (Prod.map (id : X → X) (Prod.fst : X × X → X)) ∘
            ⇑(MeasurableEquiv.prodAssoc (α := X) (β := X) (γ := X)) = Prod.fst := rfl
        rw [show αi = αi_left.map MeasurableEquiv.prodAssoc from rfl,
          Measure.map_map (measurable_id.prodMap measurable_fst)
            MeasurableEquiv.prodAssoc.measurable, hcomp]
        exact Measure.fst_compProd γi κ
      have hsnd_α : αi.snd = π := by
        have hcomp : (Prod.snd : X × X × X → X × X) ∘
            ⇑(MeasurableEquiv.prodAssoc (α := X) (β := X) (γ := X)) =
            Prod.map Prod.snd id := rfl
        rw [show αi = αi_left.map MeasurableEquiv.prodAssoc from rfl, Measure.snd,
          Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.measurable, hcomp,
          γi.map_prodMap_compProd_comap π.condKernel measurable_snd,
          show Measure.map Prod.snd γi = γi.snd from rfl, hγi.snd_eq, hdis_π]
      let πi : Measure (X × X) := αi.map (Prod.map id Prod.snd)
      have hπi : IsCoupling πi ((μs i : ProbabilityMeasure X) : Measure X) (ρ : Measure X) :=
        ⟨by rw [Measure.fst_map_prodMap_id_snd hfst_α, hγi.fst_eq],
          by rw [Measure.snd_map_prodMap_id_snd hsnd_α, hπ.snd_eq]⟩
      dsimp only [V]
      rw [← add_assoc]
      refine (sinkhornCost_le hπi _ δ ν.toMeasure).trans (add_le_add ?_ ?_)
      · have hcost_γ : ∫⁻ z : X × X, edist z.1 z.2 ∂γi =
            wassersteinEDist 1 ((μs i : ProbabilityMeasure X) : Measure X)
              ((μ : ProbabilityMeasure X) : Measure X) := by
          rw [← hγi_cost, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
          simp [eNorm_eq_self]
        rw [← hcost_γ]
        exact MeasureTheory.lintegral_map_prodMap_id_snd_le (c := fun z : X × X ↦ edist z.1 z.2)
          hfst_α hsnd_α measurable_edist measurable_edist (fun x y z ↦ edist_triangle x y z)
      · gcongr
        let f : X × X × X → X × X := Prod.map id Prod.snd
        have hf_meas : Measurable f := measurable_id.prodMap measurable_snd
        have hmap_ref : (γi.prod (ν : Measure X)).map
            (f ∘ ⇑MeasurableEquiv.prodAssoc) =
            ((μs i : ProbabilityMeasure X) : Measure X).prod (ν : Measure X) := by
          have hcomp : (f ∘ ⇑MeasurableEquiv.prodAssoc : (X × X) × X → X × X) =
              Prod.map Prod.fst id := by
            ext p <;> rfl
          rw [hcomp, ← Measure.map_prod_map γi (ν : Measure X) measurable_fst measurable_id,
            ← Measure.fst, hγi.fst_eq, Measure.map_id]
        have hmap_α : αi_left.map (f ∘ ⇑MeasurableEquiv.prodAssoc) = πi := by
          rw [← Measure.map_map hf_meas MeasurableEquiv.prodAssoc.measurable]
        have hdp := klDiv_map_le αi_left (γi.prod (ν : Measure X))
          (hf_meas.comp MeasurableEquiv.prodAssoc.measurable)
        rw [hmap_α, hmap_ref] at hdp
        refine hdp.trans_eq ?_
        rw [← Measure.compProd_const (μ := γi) (ν := (ν : Measure X)),
          klDiv_compProd_right]
        have hkl_pi : klDiv π (((μ : ProbabilityMeasure X) : Measure X).prod (ν : Measure X)) =
            ∫⁻ x, klDiv (π.condKernel x) (ν : Measure X)
              ∂((μ : ProbabilityMeasure X) : Measure X) := by
          conv_lhs => rw [← hdis_π, ← Measure.compProd_const]
          exact klDiv_compProd_right
        rw [hkl_pi]
        calc ∫⁻ w : X × X, klDiv (κ w) (ν : Measure X) ∂γi
            = ∫⁻ w : X × X, klDiv (π.condKernel w.2) (ν : Measure X) ∂γi := by
                simp [κ, ProbabilityTheory.Kernel.comap_apply]
          _ = ∫⁻ x : X, klDiv (π.condKernel x) (ν : Measure X) ∂γi.snd := by
              have hm : Measurable fun x : X ↦ klDiv (π.condKernel x) (ν : Measure X) := by
                simpa only [ProbabilityTheory.Kernel.const_apply] using
                  ProbabilityTheory.Kernel.measurable_klDiv π.condKernel
                    (ProbabilityTheory.Kernel.const X (ν : Measure X))
              exact (lintegral_map hm measurable_snd).symm
          _ = ∫⁻ x : X, klDiv (π.condKernel x) (ν : Measure X)
                ∂((μ : ProbabilityMeasure X) : Measure X) := by
              rw [hγi.snd_eq]
    have hlim_rhs : Tendsto (fun i ↦ wassersteinEDist 1
        ((μs i : ProbabilityMeasure X) : Measure X)
        ((μ : ProbabilityMeasure X) : Measure X) + V) l (𝓝 V) := by
      simpa only [zero_add] using hW₁_lim.add tendsto_const_nhds
    exact (Filter.limsup_le_limsup (Eventually.of_forall hle_i)).trans_eq hlim_rhs.limsup_eq

end ContinuityInWasserstein

section Hemicontinuity

/-- **Upper hemicontinuity of the Sinkhorn ball correspondence.**
Let `Phat : Z → WassersteinSpace 1 X` be continuous on a first-countable space `Z`, where `X` is
a proper Polish Borel metric space. Then `z ↦ sinkhornProbaBall δ ν (Phat z) ε` is upper
hemicontinuous for every `δ ≥ 0` and `ε : ℝ`. -/
theorem upperHemicontinuous_sinkhornProbaBall {X Z : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    [TopologicalSpace Z] [FirstCountableTopology Z]
    (δ : ℝ≥0) (ν : ProbabilityMeasure X)
    {Phat : Z → WassersteinSpace 1 X} (hP : Continuous Phat) (ε : ℝ) :
    UpperHemicontinuous (fun z ↦ sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X) ε) := by
  intro z₀
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact hE.elim ν.nonempty.some
  let m : Z → ℝ≥0∞ := fun z ↦
    ∫⁻ y, edist x₀ y ∂(((Phat z : ProbabilityMeasure X) : Measure X))
  have hm_cont : Continuous m := by
    convert (WassersteinSpace.continuous_lintegral_edist_rpow (p := 1) x₀).comp hP using 1
    ext z
    simp [m]
  have hm_fin : m z₀ ≠ ∞ := by
    have hm := (hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (p := 1) one_ne_zero
      ENNReal.one_ne_top x₀ ((Phat z₀ : ProbabilityMeasure X) : Measure X)).1
      (Phat z₀).hasFiniteMoment
    simpa using hm
  let M : ℝ≥0∞ := m z₀ + 1
  have hM_fin : M ≠ ∞ := ENNReal.add_ne_top.2 ⟨hm_fin, ENNReal.one_ne_top⟩
  have hM_lt : m z₀ < M := ENNReal.lt_add_right hm_fin one_ne_zero
  have hm_ev : ∀ᶠ z in 𝓝 z₀, m z ≤ M :=
    (hm_cont.continuousAt.eventually (isOpen_Iio.mem_nhds hM_lt)).mono fun _ hz ↦ hz.le
  let S : Set (ProbabilityMeasure X) :=
    {ρ | ∫⁻ y, edist x₀ y ∂(ρ : Measure X) ≤ M + ENNReal.ofReal ε}
  have hS_tight : IsTightMeasureSet {((ρ : ProbabilityMeasure X) : Measure X) | ρ ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro η hη
    rcases le_or_gt 1 η with hη1 | hη1
    · refine ⟨∅, isCompact_empty, ?_⟩
      rintro _ ⟨ρ, -, rfl⟩
      simpa using hη1
    have hC : M + ENNReal.ofReal ε ≠ ∞ := ENNReal.add_ne_top.2 ⟨hM_fin, ENNReal.ofReal_ne_top⟩
    have hη_ne_top : η ≠ ∞ := (hη1.trans_le le_top).ne_top
    obtain ⟨R, hRpos, hCR⟩ : ∃ R : ℝ, 0 < R ∧ (M + ENNReal.ofReal ε) / ENNReal.ofReal R ≤ η := by
      set R0 : ℝ := ((M + ENNReal.ofReal ε).toReal / η.toReal) + 1
      have hηr : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_ne_top
      refine ⟨R0, by positivity, ?_⟩
      have hR0_pos : (0 : ℝ) < R0 := by positivity
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hR0_pos).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_toReal hη_ne_top,
        ← ENNReal.ofReal_mul hηr.le, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hηr.le hR0_pos.le)]
      have hdiv : (M + ENNReal.ofReal ε).toReal / η.toReal ≤ R0 :=
        le_add_of_nonneg_right zero_le_one
      calc (M + ENNReal.ofReal ε).toReal
          = η.toReal * ((M + ENNReal.ofReal ε).toReal / η.toReal) := by field_simp
        _ ≤ η.toReal * R0 := mul_le_mul_of_nonneg_left hdiv hηr.le
    refine ⟨Metric.closedBall x₀ R, isCompact_closedBall x₀ R, ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    have hmarkov : ENNReal.ofReal R * (ρ : Measure X) (Metric.closedBall x₀ R)ᶜ ≤
        ∫⁻ y, edist x₀ y ∂(ρ : Measure X) := by
      calc ENNReal.ofReal R * (ρ : Measure X) (Metric.closedBall x₀ R)ᶜ
          = ∫⁻ _ in (Metric.closedBall x₀ R)ᶜ, ENNReal.ofReal R ∂(ρ : Measure X) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ y in (Metric.closedBall x₀ R)ᶜ, edist x₀ y ∂(ρ : Measure X) := by
              refine setLIntegral_mono_ae' (Metric.isClosed_closedBall.measurableSet.compl)
                (ae_of_all _ fun y hy ↦ ?_)
              simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
              rw [edist_dist, dist_comm]
              exact ENNReal.ofReal_le_ofReal hy.le
        _ ≤ ∫⁻ y, edist x₀ y ∂(ρ : Measure X) := setLIntegral_le_lintegral _ _
    have hmle := hmarkov.trans hρ
    exact ((ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hRpos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])).trans hCR
  let K : Set (ProbabilityMeasure X) := closure S
  have hK_comp : IsCompact K := isCompact_closure_of_isTightMeasureSet hS_tight
  have hK_seq : IsSeqCompact K := hK_comp.isSeqCompact
  refine UpperHemicontinuousAt.of_sequences hK_seq (hm_ev.mono fun z hz ρ hρ ↦ ?_) ?_
  · exact subset_closure ((lintegral_edist_le_of_mem_sinkhornProbaBall hρ x₀).trans
      (add_le_add hz le_rfl))
  · intro zs hzs ys hys y₀ hy₀
    have hμw : Tendsto (fun n ↦ (Phat (zs n) : ProbabilityMeasure X)) atTop
        (𝓝 (Phat z₀ : ProbabilityMeasure X)) :=
      (WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
        (p := 1) (by simp) x₀).1 (hP.continuousAt.tendsto.comp hzs) |>.1
    have hlsc := (lowerSemicontinuous_sinkhornEDist δ ν).le_liminf
      ((Phat z₀ : ProbabilityMeasure X), y₀)
    have hcomp := (hμw.prodMk_nhds hy₀).liminf_le_liminf_comp
      (u := fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
        sinkhornEDist δ ν.toMeasure q.1.toMeasure q.2.toMeasure)
    have hle : Filter.liminf (fun n ↦ sinkhornEDist δ ν.toMeasure
        ((Phat (zs n) : ProbabilityMeasure X) : Measure X) (ys n : Measure X)) atTop ≤
        ENNReal.ofReal ε :=
      Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hys n)
    exact hlsc.trans (hcomp.trans hle)

/-- **Lower hemicontinuity of the Sinkhorn ball correspondence.**
Let `Phat : Z → WassersteinSpace 1 X` be continuous on any topological space `Z`, where `X` is a
Polish Borel metric space. Provided `ε > 0` and every reference law `Phat z` lies inside its own
Sinkhorn ball, the correspondence `z ↦ sinkhornProbaBall δ ν (Phat z) ε` is lower
hemicontinuous. -/
theorem lowerHemicontinuous_sinkhornProbaBall {X Z : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z]
    (δ : ℝ≥0) (ν : ProbabilityMeasure X)
    {Phat : Z → WassersteinSpace 1 X} (hP : Continuous Phat) {ε : ℝ} (hε : 0 < ε)
    (hmem : ∀ z, (Phat z : ProbabilityMeasure X) ∈
      sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X) ε) :
    LowerHemicontinuous (fun z ↦ sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X) ε) := by
  refine lowerHemicontinuous_iff.mpr fun z₀ ↦
    lowerHemicontinuousAt_iff.mpr fun U hU ⟨ρ, hρ_ball, hρU⟩ ↦ ?_
  let μ₀ : ProbabilityMeasure X := (Phat z₀ : ProbabilityMeasure X)
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · exact hE.elim ν.nonempty.some
  by_cases hopen : ∃ ρ₀ : ProbabilityMeasure X,
      sinkhornEDist δ ν.toMeasure μ₀.toMeasure ρ₀.toMeasure < ENNReal.ofReal ε
  · obtain ⟨ρ₀, hρ₀⟩ := hopen
    let t : ℕ → ℝ≥0 := fun n ↦ ((n + 2 : ℕ) : ℝ≥0)⁻¹
    have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
    have ht_le : ∀ n, t n ≤ 1 := fun n ↦ by
      dsimp [t]
      rw [inv_le_one₀ (by positivity)]
      norm_cast
      omega
    have ht_sum : ∀ n, (t n : ℝ≥0∞) + ((1 - t n : ℝ≥0) : ℝ≥0∞) = 1 := fun n ↦ by
      exact_mod_cast add_tsub_cancel_of_le (ht_le n)
    have hρ_tend : Tendsto (fun n : ℕ ↦
        ProbabilityMeasure.convexComb (ht_sum n) ρ₀ ρ) atTop (𝓝 ρ) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have h_eq : ∀ n : ℕ, ∫ ω, f ω ∂((ProbabilityMeasure.convexComb (ht_sum n) ρ₀ ρ :
            ProbabilityMeasure X) : Measure X) =
          ((t n : ℝ) * ∫ ω, f ω ∂(ρ₀ : Measure X) +
            ((1 : ℝ) - (t n : ℝ)) * ∫ ω, f ω ∂(ρ : Measure X)) := by
        intro n
        rw [ProbabilityMeasure.toMeasure_convexComb,
          integral_add_measure ((f.integrable _).smul_measure ENNReal.coe_ne_top)
            ((f.integrable _).smul_measure ENNReal.coe_ne_top),
          integral_smul_measure, integral_smul_measure]
        simp only [ENNReal.coe_toReal, NNReal.coe_sub (ht_le n), NNReal.coe_one, smul_eq_mul]
      simp_rw [h_eq]
      have ht0 : Tendsto (fun n : ℕ ↦ (t n : ℝ)) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ (t n : ℝ)) = fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ := by
          ext n
          dsimp [t]
          push_cast
          rfl
        rw [heq]
        exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (t n : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht0
      have hlim : Tendsto (fun n : ℕ ↦ (t n : ℝ) * ∫ ω, f ω ∂(ρ₀ : Measure X) +
          ((1 : ℝ) - (t n : ℝ)) * ∫ ω, f ω ∂(ρ : Measure X)) atTop
          (𝓝 (0 * ∫ ω, f ω ∂(ρ₀ : Measure X) + 1 * ∫ ω, f ω ∂(ρ : Measure X))) :=
        (ht0.mul_const _).add (ht1.mul_const _)
      simpa only [zero_mul, one_mul, zero_add] using hlim
    obtain ⟨N, hNU⟩ := (hρ_tend.eventually (hU.mem_nhds hρU)).exists
    let ρN : ProbabilityMeasure X := ProbabilityMeasure.convexComb (ht_sum N) ρ₀ ρ
    have hρN_U : ρN ∈ U := hNU
    have hρN_lt : sinkhornEDist δ ν.toMeasure μ₀.toMeasure ρN.toMeasure < ENNReal.ofReal ε := by
      have hconv := sinkhornEDist_convex δ ν.toMeasure μ₀.toMeasure ρ₀.toMeasure ρ.toMeasure
        (add_tsub_cancel_of_le (ht_le N))
      have hcov_eq : (ρN : Measure X) =
          (t N : ℝ≥0∞) • ρ₀.toMeasure + ((1 - t N : ℝ≥0) : ℝ≥0∞) • ρ.toMeasure :=
        ProbabilityMeasure.toMeasure_convexComb (ht_sum N) ρ₀ ρ
      rw [← hcov_eq] at hconv
      refine hconv.trans_lt ?_
      have h1 : (t N : ℝ≥0∞) * sinkhornEDist δ ν.toMeasure μ₀.toMeasure ρ₀.toMeasure <
          (t N : ℝ≥0∞) * ENNReal.ofReal ε :=
        ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.2 (ht_pos N).ne') ENNReal.coe_ne_top hρ₀
      have h2 : ((1 - t N : ℝ≥0) : ℝ≥0∞) * sinkhornEDist δ ν.toMeasure μ₀.toMeasure ρ.toMeasure ≤
          ((1 - t N : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ε :=
        mul_le_mul_right hρ_ball _
      have hsum_eps : (t N : ℝ≥0∞) * ENNReal.ofReal ε +
          ((1 - t N : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ε = ENNReal.ofReal ε := by
        rw [← add_mul, ht_sum N, one_mul]
      rw [← hsum_eps]
      exact ENNReal.add_lt_add_of_lt_of_le
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h2)
        h1 h2
    have htend : Tendsto (fun z ↦ sinkhornEDist δ ν.toMeasure
        ((Phat z : ProbabilityMeasure X) : Measure X) ρN.toMeasure)
        (𝓝 z₀) (𝓝 (sinkhornEDist δ ν.toMeasure μ₀.toMeasure ρN.toMeasure)) :=
      tendsto_sinkhornEDist_of_tendsto_wassersteinSpace δ ν ρN hP.continuousAt.tendsto
    exact (htend.eventually (isOpen_Iio.mem_nhds hρN_lt)).mono fun z hz ↦ ⟨ρN, hz.le, hρN_U⟩
  · push Not at hopen
    have hδ_pos : 0 < δ := by
      by_contra hδ0
      have hδeq : δ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hδ0)
      subst hδeq
      have hlt : sinkhornEDist 0 ν.toMeasure μ₀.toMeasure μ₀.toMeasure < ENNReal.ofReal ε := by
        rw [sinkhornEDist_zero measurable_edist, wassersteinEDist_self]
        exact ENNReal.ofReal_pos.2 hε
      exact not_lt_of_ge (hopen μ₀) hlt
    have hρ_eq : ρ = μ₀ := by
      by_contra hne
      obtain ⟨π₁, hπ₁, hπ₁eq⟩ := exists_isCoupling_eq_sinkhornEDist δ ν μ₀ ρ
      obtain ⟨π₂, hπ₂, hπ₂eq⟩ := exists_isCoupling_eq_sinkhornEDist δ ν μ₀ μ₀
      have hπ_ne : π₁.toMeasure ≠ π₂.toMeasure := fun h ↦ hne
        (ProbabilityMeasure.toMeasure_injective (by rw [← hπ₁.snd_eq, h, hπ₂.snd_eq]))
      have hπ₁_le : ∫⁻ z, edist z.1 z.2 ∂π₁.toMeasure +
          (δ : ℝ≥0∞) * klDiv π₁.toMeasure (μ₀.toMeasure.prod ν.toMeasure) ≤ ENNReal.ofReal ε :=
        hπ₁eq.trans_le hρ_ball
      have hπ₂_le : ∫⁻ z, edist z.1 z.2 ∂π₂.toMeasure +
          (δ : ℝ≥0∞) * klDiv π₂.toMeasure (μ₀.toMeasure.prod ν.toMeasure) ≤ ENNReal.ofReal ε :=
        hπ₂eq.trans_le (hmem z₀)
      have hkl₁ : klDiv π₁.toMeasure (μ₀.toMeasure.prod ν.toMeasure) ≠ ∞ := fun hinf ↦ by
        rw [hinf, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hδ_pos.ne'), add_top] at hπ₁_le
        exact absurd hπ₁_le (not_le_of_gt ENNReal.ofReal_lt_top)
      have hkl₂ : klDiv π₂.toMeasure (μ₀.toMeasure.prod ν.toMeasure) ≠ ∞ := fun hinf ↦ by
        rw [hinf, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hδ_pos.ne'), add_top] at hπ₂_le
        exact absurd hπ₂_le (not_le_of_gt ENNReal.ofReal_lt_top)
      have hhalf : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
      have hhalfE : ((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
        exact_mod_cast hhalf
      let πm : Measure (X × X) :=
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • π₁.toMeasure + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • π₂.toMeasure
      let ρm : ProbabilityMeasure X := ProbabilityMeasure.convexComb hhalfE ρ μ₀
      have hπm : IsCoupling πm μ₀.toMeasure ρm.toMeasure := by
        have h := (hπ₁.smul ((1 / 2 : ℝ≥0) : ℝ≥0∞)).add (hπ₂.smul ((1 / 2 : ℝ≥0) : ℝ≥0∞))
        rwa [← add_smul, hhalfE, one_smul,
          ← ProbabilityMeasure.toMeasure_convexComb hhalfE ρ μ₀] at h
      have hkl_lt := klDiv_smul_add_smul_lt (a := (1 / 2 : ℝ≥0)) (b := (1 / 2 : ℝ≥0))
        (by norm_num) (by norm_num) hhalf hkl₁ hkl₂ hπ_ne
      simp_rw [← Measure.coe_nnreal_smul] at hkl_lt
      have hsm_lt : sinkhornEDist δ ν.toMeasure μ₀.toMeasure ρm.toMeasure < ENNReal.ofReal ε := by
        calc sinkhornEDist δ ν.toMeasure μ₀.toMeasure ρm.toMeasure
            ≤ ∫⁻ z, edist z.1 z.2 ∂πm +
                (δ : ℝ≥0∞) * klDiv πm (μ₀.toMeasure.prod ν.toMeasure) :=
              sinkhornCost_le hπm _ δ ν.toMeasure
          _ < (((1 / 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂π₁.toMeasure +
                ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂π₂.toMeasure) +
                (δ : ℝ≥0∞) * (((1 / 2 : ℝ≥0) : ℝ≥0∞) *
                    klDiv π₁.toMeasure (μ₀.toMeasure.prod ν.toMeasure) +
                  ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
                    klDiv π₂.toMeasure (μ₀.toMeasure.prod ν.toMeasure)) := by
              rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
              refine ENNReal.add_lt_add_of_le_of_lt ?_ le_rfl
                (ENNReal.mul_lt_mul_right (ENNReal.coe_ne_zero.2 hδ_pos.ne')
                  ENNReal.coe_ne_top hkl_lt)
              refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ?_,
                ENNReal.mul_ne_top ENNReal.coe_ne_top ?_⟩
              · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hπ₁_le)
              · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hπ₂_le)
          _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (∫⁻ z, edist z.1 z.2 ∂π₁.toMeasure +
                  (δ : ℝ≥0∞) * klDiv π₁.toMeasure (μ₀.toMeasure.prod ν.toMeasure)) +
                ((1 / 2 : ℝ≥0) : ℝ≥0∞) * (∫⁻ z, edist z.1 z.2 ∂π₂.toMeasure +
                  (δ : ℝ≥0∞) * klDiv π₂.toMeasure (μ₀.toMeasure.prod ν.toMeasure)) := by ring
          _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ε +
                ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ε :=
              add_le_add (mul_le_mul_right hπ₁_le _) (mul_le_mul_right hπ₂_le _)
          _ = ENNReal.ofReal ε := by rw [← add_mul, hhalfE, one_mul]
      exact not_lt_of_ge (hopen ρm) hsm_lt
    subst hρ_eq
    have hμw : Tendsto (fun z ↦ (Phat z : ProbabilityMeasure X)) (𝓝 z₀) (𝓝 μ₀) :=
      (WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
        (p := 1) (by simp) x₀).1 hP.continuousAt.tendsto |>.1
    exact (hμw.eventually (hU.mem_nhds hρU)).mono fun z hz ↦
      ⟨(Phat z : ProbabilityMeasure X), hmem z, hz⟩

/-- **Continuous correspondence theorem for Sinkhorn balls.** Let `Phat : Z → WassersteinSpace 1 X`
be continuous on a first-countable space `Z` with `X` proper Polish Borel, `ε > 0`, and
`Phat z ∈ sinkhornProbaBall δ ν (Phat z) ε` for all `z`. Then `z ↦ sinkhornProbaBall δ ν (Phat z) ε`
is a continuous correspondence (`MeasureTheory.IsContinuousCorrespondence`). -/
theorem isContinuousCorrespondence_sinkhornProbaBall {X Z : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X]
    [TopologicalSpace Z] [FirstCountableTopology Z]
    (δ : ℝ≥0) (ν : ProbabilityMeasure X)
    {Phat : Z → WassersteinSpace 1 X} (hP : Continuous Phat) {ε : ℝ} (hε : 0 < ε)
    (hmem : ∀ z, (Phat z : ProbabilityMeasure X) ∈
      sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X) ε) :
    IsContinuousCorrespondence
      (fun z ↦ sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X) ε) :=
  ⟨fun z ↦ ⟨(Phat z : ProbabilityMeasure X), hmem z⟩,
   fun z ↦ isCompact_sinkhornProbaBall δ ν (Phat z : ProbabilityMeasure X)
     (Phat z).hasFiniteMoment ε,
   upperHemicontinuous_sinkhornProbaBall δ ν hP ε,
   lowerHemicontinuous_sinkhornProbaBall δ ν hP hε hmem⟩

end Hemicontinuity

end Optimization
