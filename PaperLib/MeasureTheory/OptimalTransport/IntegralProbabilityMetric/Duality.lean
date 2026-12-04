module

public import PaperLib.MeasureTheory.OptimalTransport.IntegralProbabilityMetric.Basic

import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# IPM-Regularized Unbalanced Optimal Transport and Sion Minimax Duality

This module develops Integral Probability Metric (IPM) regularized unbalanced optimal transport,
weak Kantorovich duality, and strong Kantorovich–Sion minimax duality with dual attainment on
compact spaces under standard Lean axioms.

## Main declarations

* `MeasureTheory.ipmUnbalancedTransportCost`, `MeasureTheory.ipmUnbalancedRealCost`: extended
  nonnegative and extended real IPM-regularized unbalanced optimal transport costs, with
  `MeasureTheory.coe_ipmUnbalancedTransportCost_of_nonneg` bridging the two for nonnegative
  measurable costs.
* `MeasureTheory.ipmUnbalancedDualSet`, `MeasureTheory.ipmUnbalancedDualValue`: dual feasible
  potentials `(f, g) ∈ (λ₁ • G) ×ˢ (λ₂ • G)` satisfying `f x + g y ≤ c (x, y)` and the dual
  objective supremum, with weak duality `MeasureTheory.ipmUnbalancedDualValue_le_realCost` and
  `MeasureTheory.ipmUnbalancedDualValue_le_transportCost`.
* `MeasureTheory.ipmUnbalancedRealCost_eq_dualValue`,
  `MeasureTheory.ipmUnbalancedTransportCost_eq_dualValue`,
  `MeasureTheory.exists_dual_maximizer_ipmUnbalancedRealCost`,
  `MeasureTheory.exists_dual_maximizer_ipmUnbalancedTransportCost`: strong Kantorovich–Sion
  minimax duality and dual attainment on compact spaces, together with compact metric and
  Arzelà–Ascoli weak-continuity specializations.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter Function Metric Set TopologicalSpace Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. IPM-Regularized Unbalanced Optimal Transport and Barycenter Problems -/

section Definitions

/-- Extended nonnegative IPM-regularized unbalanced optimal transport cost between `μ` and `ν`
with generating class `G`, ground cost `c : X × X → ℝ≥0∞`, and marginal penalties `lam₁, lam₂`. -/
def ipmUnbalancedTransportCost {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ≥0∞) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × X)) (_ : IsFiniteMeasure π),
    (∫⁻ z, c z ∂π) + (lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ +
      (lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν

/-- Definitional unfolding of `MeasureTheory.ipmUnbalancedTransportCost`. -/
theorem ipmUnbalancedTransportCost_def {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ≥0∞) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) :
    ipmUnbalancedTransportCost G c lam₁ lam₂ μ ν =
      ⨅ (π : Measure (X × X)) (_ : IsFiniteMeasure π),
        (∫⁻ z, c z ∂π) + (lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ +
          (lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν := by
  rfl

/-- Every finite plan `π` bounds `MeasureTheory.ipmUnbalancedTransportCost` from above. -/
theorem ipmUnbalancedTransportCost_le {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ≥0∞) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X)
    {π : Measure (X × X)} (hπ : IsFiniteMeasure π) :
    ipmUnbalancedTransportCost G c lam₁ lam₂ μ ν ≤
      (∫⁻ z, c z ∂π) + (lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ +
        (lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν := by
  rw [ipmUnbalancedTransportCost_def]
  exact iInf₂_le π hπ

/-- A lower bound on every finite plan bounds `MeasureTheory.ipmUnbalancedTransportCost` from
below. -/
theorem le_ipmUnbalancedTransportCost {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ≥0∞) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) {a : ℝ≥0∞}
    (h : ∀ π : Measure (X × X), IsFiniteMeasure π →
      a ≤ (∫⁻ z, c z ∂π) + (lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ +
        (lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν) :
    a ≤ ipmUnbalancedTransportCost G c lam₁ lam₂ μ ν := by
  rw [ipmUnbalancedTransportCost_def]
  exact le_iInf₂ h

/-- Evaluating `MeasureTheory.ipmUnbalancedTransportCost` between two zero measures yields `0`. -/
@[simp, grind =]
theorem ipmUnbalancedTransportCost_zero_zero {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ≥0∞) (lam₁ lam₂ : ℝ≥0) :
    ipmUnbalancedTransportCost G c lam₁ lam₂ 0 0 = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : IsFiniteMeasure (0 : Measure (X × X)) := inferInstance
  have hself : ipmEDist G 0 0 = 0 := ipmEDist_self fun _ _ ↦ integrable_zero_measure
  have hle := ipmUnbalancedTransportCost_le G c lam₁ lam₂ 0 0 h0
  simp only [lintegral_zero_measure, Measure.map_zero, hself, mul_zero, add_zero] at hle
  exact hle

private lemma ipmUnbalancedTransportCost_swap_le {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ≥0∞) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) :
    ipmUnbalancedTransportCost G (fun z ↦ c z.swap) lam₁ lam₂ μ ν ≤
      ipmUnbalancedTransportCost G c lam₂ lam₁ ν μ := by
  refine le_ipmUnbalancedTransportCost G c lam₂ lam₁ ν μ fun π hπ ↦ ?_
  have hswap : IsFiniteMeasure (π.map Prod.swap) := Measure.isFiniteMeasure_map π Prod.swap
  refine (ipmUnbalancedTransportCost_le G (fun z ↦ c z.swap) lam₁ lam₂ μ ν hswap).trans_eq ?_
  have heq : (Prod.swap : X × X → X × X) = MeasurableEquiv.prodComm := rfl
  rw [heq, lintegral_map_equiv (fun z ↦ c (MeasurableEquiv.prodComm z)) MeasurableEquiv.prodComm,
    ← heq]
  simp only [Prod.swap_swap]
  rw [Measure.map_map measurable_fst measurable_swap,
    Measure.map_map measurable_snd measurable_swap]
  change (∫⁻ z, c z ∂π) + (lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) μ +
      (lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) ν =
    (∫⁻ z, c z ∂π) + (lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) ν +
      (lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) μ
  ring

/-- Coordinate-swap symmetry for `MeasureTheory.ipmUnbalancedTransportCost`. -/
theorem ipmUnbalancedTransportCost_swap {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ≥0∞) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) :
    ipmUnbalancedTransportCost G (fun z ↦ c z.swap) lam₁ lam₂ μ ν =
      ipmUnbalancedTransportCost G c lam₂ lam₁ ν μ :=
  le_antisymm (ipmUnbalancedTransportCost_swap_le G c lam₁ lam₂ μ ν) (by
    simpa only [Prod.swap_swap] using
      ipmUnbalancedTransportCost_swap_le G (fun z ↦ c z.swap) lam₂ lam₁ ν μ)

/-- Symmetry of `MeasureTheory.ipmUnbalancedTransportCost` when `c` is symmetric. -/
theorem ipmUnbalancedTransportCost_comm {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    {c : X × X → ℝ≥0∞} (hc : ∀ x y : X, c (x, y) = c (y, x)) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) :
    ipmUnbalancedTransportCost G c lam₁ lam₂ μ ν =
      ipmUnbalancedTransportCost G c lam₂ lam₁ ν μ := by
  have hceq : (fun z : X × X ↦ c z.swap) = c := funext fun ⟨x, y⟩ ↦ hc y x
  rw [← ipmUnbalancedTransportCost_swap G c lam₁ lam₂ μ ν, hceq]

/-- Extended real IPM-regularized unbalanced optimal transport cost for a real-valued cost
`c : X × X → ℝ`. -/
def ipmUnbalancedRealCost {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) : EReal :=
  ⨅ (π : Measure (X × X)) (_ : IsFiniteMeasure π),
    (have := Classical.propDecidable (Integrable c π)
     if Integrable c π then ((∫ z, c z ∂π : ℝ) : EReal) else ⊤) +
      ((lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ : EReal) +
      ((lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν : EReal)

/-- Definitional unfolding of `MeasureTheory.ipmUnbalancedRealCost`. -/
theorem ipmUnbalancedRealCost_def {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) :
    ipmUnbalancedRealCost G c lam₁ lam₂ μ ν =
      ⨅ (π : Measure (X × X)) (_ : IsFiniteMeasure π),
        (have := Classical.propDecidable (Integrable c π)
         if Integrable c π then ((∫ z, c z ∂π : ℝ) : EReal) else ⊤) +
          ((lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ : EReal) +
          ((lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν : EReal) := by
  rfl

/-- Every finite plan `π` bounds `MeasureTheory.ipmUnbalancedRealCost` from above. -/
theorem ipmUnbalancedRealCost_le {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X)
    {π : Measure (X × X)} (hπ : IsFiniteMeasure π) :
    ipmUnbalancedRealCost G c lam₁ lam₂ μ ν ≤
      (have := Classical.propDecidable (Integrable c π)
       if Integrable c π then ((∫ z, c z ∂π : ℝ) : EReal) else ⊤) +
        ((lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ : EReal) +
        ((lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν : EReal) := by
  rw [ipmUnbalancedRealCost_def]
  exact iInf₂_le π hπ

/-- A lower bound on every finite plan bounds `MeasureTheory.ipmUnbalancedRealCost` from below. -/
theorem le_ipmUnbalancedRealCost {X : Type*} [MeasurableSpace X] (G : Set (X → ℝ))
    (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) {a : EReal}
    (h : ∀ π : Measure (X × X), IsFiniteMeasure π →
      a ≤ (have := Classical.propDecidable (Integrable c π)
           if Integrable c π then ((∫ z, c z ∂π : ℝ) : EReal) else ⊤) +
            ((lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ : EReal) +
            ((lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν : EReal)) :
    a ≤ ipmUnbalancedRealCost G c lam₁ lam₂ μ ν := by
  rw [ipmUnbalancedRealCost_def]
  exact le_iInf₂ h

private lemma coe_lintegral_ofReal_eq_ite {Ω : Type*} [MeasurableSpace Ω] {c : Ω → ℝ}
    (hc_meas : Measurable c) (hc_nonneg : ∀ z, 0 ≤ c z) (π : Measure Ω) :
    ((∫⁻ z, ENNReal.ofReal (c z) ∂π : ℝ≥0∞) : EReal) =
      have := Classical.propDecidable (Integrable c π)
      if Integrable c π then ((∫ z, c z ∂π : ℝ) : EReal) else ⊤ := by
  classical
  by_cases hint : Integrable c π
  · rw [ite_eq_left hint, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hc_nonneg),
      EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hc_nonneg)]
  · rw [ite_eq_right hint]
    have htop : (∫⁻ z, ENNReal.ofReal (c z) ∂π) = ⊤ := by
      by_contra hne
      have heq : (fun z ↦ ‖c z‖ₑ) = fun z ↦ ENNReal.ofReal (c z) := funext fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hc_nonneg z)]
      exact hint ⟨hc_meas.aestronglyMeasurable,
        by rw [hasFiniteIntegral_iff_eNorm, heq]; exact lt_top_iff_ne_top.mpr hne⟩
    rw [htop, EReal.coe_ennreal_top]

/-- Bridge between `MeasureTheory.ipmUnbalancedTransportCost` and
`MeasureTheory.ipmUnbalancedRealCost` when `c : X × X → ℝ` is measurable and nonnegative. -/
theorem coe_ipmUnbalancedTransportCost_of_nonneg {X : Type*} [MeasurableSpace X]
    (G : Set (X → ℝ)) {c : X × X → ℝ} (hc_meas : Measurable c) (hc_nonneg : ∀ z, 0 ≤ c z)
    (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) :
    (ipmUnbalancedTransportCost G (fun z ↦ ENNReal.ofReal (c z)) lam₁ lam₂ μ ν : EReal) =
      ipmUnbalancedRealCost G c lam₁ lam₂ μ ν := by
  have hterm : ∀ π : Measure (X × X),
      (((∫⁻ z, ENNReal.ofReal (c z) ∂π) + (lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ +
        (lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν : ℝ≥0∞) : EReal) =
      (have := Classical.propDecidable (Integrable c π)
       if Integrable c π then ((∫ z, c z ∂π : ℝ) : EReal) else ⊤) +
        ((lam₁ : ℝ≥0∞) * ipmEDist G (π.map Prod.fst) μ : EReal) +
        ((lam₂ : ℝ≥0∞) * ipmEDist G (π.map Prod.snd) ν : EReal) := fun π ↦ by
    rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add, EReal.coe_ennreal_mul,
      EReal.coe_ennreal_mul, coe_lintegral_ofReal_eq_ite hc_meas hc_nonneg]
  refine le_antisymm ?_ ?_
  · refine le_ipmUnbalancedRealCost G c lam₁ lam₂ μ ν fun π hπ ↦ ?_
    rw [← hterm π]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (ipmUnbalancedTransportCost_le G (fun z ↦ ENNReal.ofReal (c z)) lam₁ lam₂ μ ν hπ)
  · set v := ipmUnbalancedRealCost G c lam₁ lam₂ μ ν
    have hv0 : 0 ≤ v := le_ipmUnbalancedRealCost G c lam₁ lam₂ μ ν fun π _ ↦ by
      rw [← hterm π]; exact EReal.coe_ennreal_nonneg _
    rw [← EReal.coe_toENNReal hv0, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_ipmUnbalancedTransportCost G (fun z ↦ ENNReal.ofReal (c z)) lam₁ lam₂ μ ν
      fun π hπ ↦ ?_
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hv0, hterm π]
    exact ipmUnbalancedRealCost_le G c lam₁ lam₂ μ ν hπ

/-- Continuous specialization of `MeasureTheory.coe_ipmUnbalancedTransportCost_of_nonneg`. -/
theorem coe_ipmUnbalancedTransportCost_of_continuous_nonneg {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace (X × X)] (G : Set (X → ℝ)) {c : X × X → ℝ}
    (hc_cont : Continuous c) (hc_nonneg : ∀ z, 0 ≤ c z) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) :
    (ipmUnbalancedTransportCost G (fun z ↦ ENNReal.ofReal (c z)) lam₁ lam₂ μ ν : EReal) =
      ipmUnbalancedRealCost G c lam₁ lam₂ μ ν :=
  coe_ipmUnbalancedTransportCost_of_nonneg G hc_cont.measurable hc_nonneg lam₁ lam₂ μ ν

/-- Dual feasible potential pairs `(f, g) ∈ (lam₁ • G) ×ˢ (lam₂ • G)` satisfying
`f x + g y ≤ c (x, y)` for all `x, y : X`. -/
def ipmUnbalancedDualSet {X : Type*} [TopologicalSpace X] (G : Set C(X, ℝ))
    (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) : Set (C(X, ℝ) × C(X, ℝ)) :=
  {p | p.1 ∈ (lam₁ : ℝ) • G ∧ p.2 ∈ (lam₂ : ℝ) • G ∧ ∀ x y : X, p.1 x + p.2 y ≤ c (x, y)}

/-- Definitional unfolding of `MeasureTheory.ipmUnbalancedDualSet`. -/
theorem ipmUnbalancedDualSet_def {X : Type*} [TopologicalSpace X] (G : Set C(X, ℝ))
    (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) :
    ipmUnbalancedDualSet G c lam₁ lam₂ =
      {p | p.1 ∈ (lam₁ : ℝ) • G ∧ p.2 ∈ (lam₂ : ℝ) • G ∧ ∀ x y : X, p.1 x + p.2 y ≤ c (x, y)} := by
  rfl

/-- Membership characterization for `MeasureTheory.ipmUnbalancedDualSet`. -/
@[simp, grind =]
theorem mem_ipmUnbalancedDualSet_iff {X : Type*} [TopologicalSpace X] (G : Set C(X, ℝ))
    (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) (p : C(X, ℝ) × C(X, ℝ)) :
    p ∈ ipmUnbalancedDualSet G c lam₁ lam₂ ↔
      p.1 ∈ (lam₁ : ℝ) • G ∧ p.2 ∈ (lam₂ : ℝ) • G ∧ ∀ x y : X, p.1 x + p.2 y ≤ c (x, y) := by
  rw [ipmUnbalancedDualSet_def]
  rfl

/-- Dual objective value `⨆ (f, g) ∈ ipmUnbalancedDualSet G c lam₁ lam₂, ∫ f dμ + ∫ g dν` in
`EReal`. -/
def ipmUnbalancedDualValue {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (G : Set C(X, ℝ)) (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) : EReal :=
  ⨆ p ∈ ipmUnbalancedDualSet G c lam₁ lam₂,
    ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal)

/-- Definitional unfolding of `MeasureTheory.ipmUnbalancedDualValue`. -/
theorem ipmUnbalancedDualValue_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (G : Set C(X, ℝ)) (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) :
    ipmUnbalancedDualValue G c lam₁ lam₂ μ ν =
      ⨆ p ∈ ipmUnbalancedDualSet G c lam₁ lam₂,
        ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal) := by
  rfl

/-- Every dual feasible pair bounds `MeasureTheory.ipmUnbalancedDualValue` from below. -/
theorem le_ipmUnbalancedDualValue {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {G : Set C(X, ℝ)} {c : X × X → ℝ} {lam₁ lam₂ : ℝ≥0} {p : C(X, ℝ) × C(X, ℝ)}
    (hp : p ∈ ipmUnbalancedDualSet G c lam₁ lam₂) (μ ν : Measure X) :
    ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal) ≤
      ipmUnbalancedDualValue G c lam₁ lam₂ μ ν := by
  rw [ipmUnbalancedDualValue_def]
  exact le_iSup₂_of_le p hp le_rfl

/-- An upper bound on every dual feasible pair bounds `MeasureTheory.ipmUnbalancedDualValue` from
above. -/
theorem ipmUnbalancedDualValue_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (G : Set C(X, ℝ)) (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) {a : EReal}
    (h : ∀ p ∈ ipmUnbalancedDualSet G c lam₁ lam₂,
      ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal) ≤ a) :
    ipmUnbalancedDualValue G c lam₁ lam₂ μ ν ≤ a := by
  rw [ipmUnbalancedDualValue_def]
  exact iSup₂_le h

/-- Pointwise upper bound on `ENNReal.ofReal (∫ f dμ - ∫ f dη)` for `f ∈ (lam : ℝ) • G` in
terms of `(lam : ℝ≥0∞) * ipmEDist ((↑) '' G) η μ`. -/
theorem ofReal_integral_sub_le_smul_ipmEDist {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {G : Set C(X, ℝ)} {lam : ℝ≥0}
    {f : C(X, ℝ)} (hf : f ∈ (lam : ℝ) • G) (η μ : Measure X)
    [IsFiniteMeasure η] [IsFiniteMeasure μ] :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂η) ≤
      (lam : ℝ≥0∞) * ipmEDist ((↑) '' G) η μ := by
  have hle : ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂η) ≤
      ipmContinuousEDist ((lam : ℝ) • G) η μ := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans (le_ipmContinuousEDist hf η μ)
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [ipmContinuousEDist_smul, abs_of_nonneg (NNReal.coe_nonneg lam),
    ENNReal.ofReal_coe_nnreal, ipmContinuousEDist_def] at hle
  exact hle

private lemma integrable_continuousMap_comp {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : C(X, ℝ)) {φ : Ω → X} (hφ : Measurable φ) (π : Measure Ω) [IsFiniteMeasure π] :
    Integrable (fun z ↦ f (φ z)) π := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · have : IsEmpty Ω := ⟨fun z ↦ hE.false (φ z)⟩
    exact Integrable.of_bound (f.continuous.measurable.comp hφ).aestronglyMeasurable 0
      (Filter.Eventually.of_forall fun z ↦ isEmptyElim z)
  · have := hNE
    obtain ⟨C, hC⟩ := (isCompact_range f.continuous.norm).bddAbove
    exact Integrable.of_bound (f.continuous.measurable.comp hφ).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z ↦ hC ⟨φ z, rfl⟩)

private lemma integral_sub_map_le_smul_ipmEDist {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {G : Set C(X, ℝ)} {lam : ℝ≥0}
    {f : C(X, ℝ)} (hf : f ∈ (lam : ℝ) • G) (η μ : Measure X)
    [IsFiniteMeasure η] [IsFiniteMeasure μ] :
    ((∫ x, f x ∂μ - ∫ x, f x ∂η : ℝ) : EReal) ≤
      ((lam : ℝ≥0∞) * ipmEDist ((↑) '' G) η μ : EReal) := by
  rcases le_total (∫ x, f x ∂μ - ∫ x, f x ∂η) 0 with h0 | h0
  · exact (EReal.coe_nonpos.mpr h0).trans
      (mul_nonneg (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _))
  · have hcoe : ((∫ x, f x ∂μ - ∫ x, f x ∂η : ℝ) : EReal) =
        ((ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂η) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left h0]
    rw [hcoe, ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact ofReal_integral_sub_le_smul_ipmEDist hf η μ

/-- **Weak duality** for `MeasureTheory.ipmUnbalancedRealCost`: the dual value never exceeds the
primal extended real cost. -/
theorem ipmUnbalancedDualValue_le_realCost {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (G : Set C(X, ℝ)) (c : X × X → ℝ)
    (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmUnbalancedDualValue G c lam₁ lam₂ μ ν ≤
      ipmUnbalancedRealCost ((↑) '' G) c lam₁ lam₂ μ ν := by
  classical
  refine ipmUnbalancedDualValue_le G c lam₁ lam₂ μ ν fun ⟨f, g⟩ hfg ↦ ?_
  refine le_ipmUnbalancedRealCost (DFunLike.coe '' G) c lam₁ lam₂ μ ν fun π hπ ↦ ?_
  rw [mem_ipmUnbalancedDualSet_iff] at hfg
  rcases hfg with ⟨hfG, hgG, hle⟩
  by_cases hintc : Integrable c π
  · rw [ite_eq_left hintc]
    have hπ₁ : IsFiniteMeasure (π.map Prod.fst) := Measure.isFiniteMeasure_map π Prod.fst
    have hπ₂ : IsFiniteMeasure (π.map Prod.snd) := Measure.isFiniteMeasure_map π Prod.snd
    have hint_fst : Integrable (fun z : X × X ↦ f z.1) π :=
      integrable_continuousMap_comp f measurable_fst π
    have hint_snd : Integrable (fun z : X × X ↦ g z.2) π :=
      integrable_continuousMap_comp g measurable_snd π
    have hmf : ∫ z : X × X, f z.1 ∂π = ∫ x, f x ∂(π.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable).symm
    have hmg : ∫ z : X × X, g z.2 ∂π = ∫ y, g y ∂(π.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable g.continuous.measurable.aestronglyMeasurable).symm
    have hint_c : ∫ x, f x ∂(π.map Prod.fst) + ∫ y, g y ∂(π.map Prod.snd) ≤ ∫ z, c z ∂π := by
      rw [← hmf, ← hmg, ← integral_add hint_fst hint_snd]
      exact integral_mono (hint_fst.add hint_snd) hintc fun z ↦ hle z.1 z.2
    have hsplit : ∫ x, (f, g).1 x ∂μ + ∫ y, (f, g).2 y ∂ν =
        (∫ x, f x ∂(π.map Prod.fst) + ∫ y, g y ∂(π.map Prod.snd)) +
          (∫ x, f x ∂μ - ∫ x, f x ∂(π.map Prod.fst)) +
          (∫ y, g y ∂ν - ∫ y, g y ∂(π.map Prod.snd)) := by
      dsimp only
      ring
    rw [hsplit, EReal.coe_add, EReal.coe_add]
    exact add_le_add_three (EReal.coe_le_coe_iff.mpr hint_c)
      (integral_sub_map_le_smul_ipmEDist hfG (π.map Prod.fst) μ)
      (integral_sub_map_le_smul_ipmEDist hgG (π.map Prod.snd) ν)
  · rw [ite_eq_right hintc]
    have h1 : (((lam₁ : ℝ≥0∞) : EReal) *
        (ipmEDist (DFunLike.coe '' G) (π.map Prod.fst) μ : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le EReal.bot_lt_zero
        (mul_nonneg (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _))).ne'
    have h2 : (((lam₂ : ℝ≥0∞) : EReal) *
        (ipmEDist (DFunLike.coe '' G) (π.map Prod.snd) ν : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le EReal.bot_lt_zero
        (mul_nonneg (EReal.coe_ennreal_nonneg _) (EReal.coe_ennreal_nonneg _))).ne'
    rw [EReal.top_add_of_ne_bot h1, EReal.top_add_of_ne_bot h2]
    exact le_top

/-- **Weak duality** for `MeasureTheory.ipmUnbalancedTransportCost` when `c` is measurable and
nonnegative. -/
theorem ipmUnbalancedDualValue_le_transportCost {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (G : Set C(X, ℝ)) {c : X × X → ℝ}
    (hc_meas : Measurable c) (hc_nonneg : ∀ z, 0 ≤ c z) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmUnbalancedDualValue G c lam₁ lam₂ μ ν ≤
      (ipmUnbalancedTransportCost ((↑) '' G) (fun z ↦ ENNReal.ofReal (c z))
        lam₁ lam₂ μ ν : EReal) := by
  rw [coe_ipmUnbalancedTransportCost_of_nonneg (DFunLike.coe '' G) hc_meas hc_nonneg]
  exact ipmUnbalancedDualValue_le_realCost G c lam₁ lam₂ μ ν

/-- Continuous weak duality for `MeasureTheory.ipmUnbalancedTransportCost` when `c` is continuous
and nonnegative. -/
theorem ipmUnbalancedDualValue_le_transportCost_of_continuous {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [BorelSpace (X × X)]
    (G : Set C(X, ℝ)) {c : X × X → ℝ} (hc_cont : Continuous c) (hc_nonneg : ∀ z, 0 ≤ c z)
    (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmUnbalancedDualValue G c lam₁ lam₂ μ ν ≤
      (ipmUnbalancedTransportCost ((↑) '' G) (fun z ↦ ENNReal.ofReal (c z))
        lam₁ lam₂ μ ν : EReal) :=
  ipmUnbalancedDualValue_le_transportCost G hc_cont.measurable hc_nonneg lam₁ lam₂ μ ν

end Definitions

/-! ### 2. Strong Kantorovich–Sion Minimax Duality and Dual Attainment -/

section SionDuality

private lemma zero_mem_of_convex_symmetric {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G : Set E} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G) (hG_sym : ∀ f ∈ G, -f ∈ G) :
    (0 : E) ∈ G := by
  obtain ⟨f₀, hf₀⟩ := hG_ne
  simpa using hG_conv hf₀ (hG_sym f₀ hf₀)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private lemma continuous_integral_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun f : C(X, ℝ) ↦ ∫ x, f x ∂μ) := by
  refine LipschitzWith.continuous (K := (⟨(μ Set.univ).toReal, ENNReal.toReal_nonneg⟩ : ℝ≥0))
    (LipschitzWith.of_dist_le_mul fun f g ↦ ?_)
  have hintf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hintg : Integrable g μ := g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub hintf hintg]
  have h1 : |∫ x, (f x - g x) ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f x - g x)
  refine h1.trans ((integral_mono (hintf.sub hintg).abs (integrable_const _) fun x ↦ by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) x).trans
    (le_of_eq ?_))
  rw [integral_const, smul_eq_mul, Measure.real_def]
  rfl

private def cSubB {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (cMap : X × X →ᵇ ℝ) (p : (X →ᵇ ℝ) × (X →ᵇ ℝ)) : X × X →ᵇ ℝ :=
  let e := ContinuousMap.linearIsometryBoundedOfCompact X ℝ ℝ
  let eprod := ContinuousMap.linearIsometryBoundedOfCompact (X × X) ℝ ℝ
  eprod (eprod.symm cMap - (e.symm p.1).comp ContinuousMap.fst -
    (e.symm p.2).comp ContinuousMap.snd)

@[simp]
private lemma cSubB_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (cMap : X × X →ᵇ ℝ) (p : (X →ᵇ ℝ) × (X →ᵇ ℝ)) (z : X × X) :
    cSubB cMap p z = cMap z - p.1 z.1 - p.2 z.2 := rfl

private lemma continuous_cSubB {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (cMap : X × X →ᵇ ℝ) : Continuous (cSubB cMap) := by
  let e := ContinuousMap.linearIsometryBoundedOfCompact X ℝ ℝ
  let eprod := ContinuousMap.linearIsometryBoundedOfCompact (X × X) ℝ ℝ
  exact eprod.continuous.comp ((continuous_const.sub
    ((ContinuousMap.continuous_precomp ContinuousMap.fst).comp
      (e.symm.continuous.comp continuous_fst))).sub
    ((ContinuousMap.continuous_precomp ContinuousMap.snd).comp
      (e.symm.continuous.comp continuous_snd)))

private lemma cSubB_smul_add {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (cMap : X × X →ᵇ ℝ) (p q : (X →ᵇ ℝ) × (X →ᵇ ℝ)) {a b : ℝ} (hab : a + b = 1) :
    cSubB cMap (a • p + b • q) = a • cSubB cMap p + b • cSubB cMap q := by
  ext ⟨x, y⟩
  simp only [cSubB_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  linear_combination -cMap (x, y) * hab

private def measureToWeakDualB {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace (X × X)] (π : Measure (X × X)) [IsFiniteMeasure π] :
    WeakDual ℝ (X × X →ᵇ ℝ) :=
  let Λ : (X × X →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ ∫ z, h z ∂π
      map_add' := fun h₁ h₂ ↦ integral_add
        (h₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (h₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun r h ↦ integral_smul r h }
  StrongDual.toWeakDual <| Λ.mkContinuous ((π Set.univ).toReal) fun h ↦ by
    change |∫ z, h z ∂π| ≤ (π Set.univ).toReal * ‖h‖
    have h1 : |∫ z, h z ∂π| ≤ ∫ z, |h z| ∂π := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z ↦ h z)
    refine h1.trans ((integral_mono
      (h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).abs
      (integrable_const ‖h‖) fun z ↦ by
        simpa [Real.norm_eq_abs] using h.norm_coe_le_norm z).trans (le_of_eq ?_))
    rw [integral_const, smul_eq_mul, Measure.real_def]

@[simp]
private lemma measureToWeakDualB_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace (X × X)] (π : Measure (X × X)) [IsFiniteMeasure π]
    (h : X × X →ᵇ ℝ) :
    measureToWeakDualB π h = ∫ z, h z ∂π := rfl

private lemma weakDualB_pos_exists_finite_measure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace (X × X)]
    (φ : WeakDual ℝ (X × X →ᵇ ℝ)) (hφ : ∀ h : X × X →ᵇ ℝ, 0 ≤ h → 0 ≤ φ h) :
    ∃ π : Measure (X × X), IsFiniteMeasure π ∧ ∀ h : X × X →ᵇ ℝ, ∫ z, h z ∂π = φ h := by
  let e := ContinuousMap.linearIsometryBoundedOfCompact (X × X) ℝ ℝ
  let L : C(X × X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ φ (e h)
      map_add' := fun h₁ h₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r h ↦ by simp only [map_smul, smul_eq_mul, RingHom.id_apply] }
  obtain ⟨π, _, hπ⟩ := LinearMap.exists_regular_integral_eq L fun h hh ↦ hφ (e h) hh
  refine ⟨π, ⟨isCompact_univ.measure_lt_top⟩, fun h ↦ ?_⟩
  have h1 : ∫ x, (e.symm h) x ∂π = φ (e (e.symm h)) := hπ (e.symm h)
  rw [e.apply_symm_apply] at h1
  exact h1

private lemma iSup_smul_sub_integral_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {G : Set C(X, ℝ)} (hG_ne : G.Nonempty)
    (hG_conv : Convex ℝ G) (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    (lam : ℝ≥0) (η μ : Measure X) [IsFiniteMeasure η] [IsFiniteMeasure μ] :
    ∃ u : ℝ, 0 ≤ u ∧
      (∀ f ∈ (lam : ℝ) • G, ∫ x, f x ∂μ - ∫ x, f x ∂η ≤ u) ∧
      (∀ ε : ℝ, 0 < ε → ∃ f ∈ (lam : ℝ) • G, u - ε < ∫ x, f x ∂μ - ∫ x, f x ∂η) ∧
      ((u : ℝ) : EReal) = ((lam : ℝ≥0∞) * ipmEDist ((↑) '' G) η μ : EReal) := by
  let F : C(X, ℝ) → ℝ := fun f ↦ ∫ x, f x ∂μ - ∫ x, f x ∂η
  have hF_cont : Continuous F :=
    (continuous_integral_continuousMap μ).sub (continuous_integral_continuousMap η)
  have h0S : (0 : C(X, ℝ)) ∈ (lam : ℝ) • G :=
    ⟨0, zero_mem_of_convex_symmetric hG_ne hG_conv hG_sym, smul_zero _⟩
  have hS_ne : ((lam : ℝ) • G).Nonempty := ⟨0, h0S⟩
  have hS_comp : IsCompact ((lam : ℝ) • G) := hG_comp.image (continuous_const_smul (lam : ℝ))
  have hbdd : BddAbove (F '' ((lam : ℝ) • G)) := (hS_comp.image hF_cont).bddAbove
  refine ⟨sSup (F '' ((lam : ℝ) • G)), le_csSup hbdd ⟨0, h0S, by simp [F]⟩,
    fun f hf ↦ le_csSup hbdd ⟨f, hf, rfl⟩, ?_, ?_⟩
  · intro ε hε
    obtain ⟨_, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hS_ne.image F) (sub_lt_self _ hε)
    exact ⟨f, hf, hy⟩
  · have hu0 : 0 ≤ sSup (F '' ((lam : ℝ) • G)) := le_csSup hbdd ⟨0, h0S, by simp [F]⟩
    have hcoe : ((sSup (F '' ((lam : ℝ) • G)) : ℝ) : EReal) =
        ((ENNReal.ofReal (sSup (F '' ((lam : ℝ) • G))) : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hu0]
    rw [hcoe, ← EReal.coe_ennreal_mul, EReal.coe_ennreal_eq_coe_ennreal_iff]
    refine le_antisymm ?_ ?_
    · obtain ⟨M, hM⟩ := (hG_comp.image hF_cont.abs).bddAbove
      have hipm : ipmEDist ((↑) '' G) η μ ≤ ENNReal.ofReal M := by
        rw [← ipmContinuousEDist_def]
        exact ipmContinuousEDist_le fun g hg ↦ ENNReal.ofReal_le_ofReal (by
          rw [abs_sub_comm]; exact hM ⟨g, hg, rfl⟩)
      have hfin : (lam : ℝ≥0∞) * ipmEDist ((↑) '' G) η μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hipm)
      rw [ENNReal.ofReal_le_iff_le_toReal hfin]
      refine csSup_le (hS_ne.image F) ?_
      rintro _ ⟨f, hf, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_integral_sub_le_smul_ipmEDist hf η μ)
    · rcases eq_or_ne lam 0 with rfl | hlam
      · simp
      · have hpos : (0 : ℝ) < lam := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hlam)
        rw [← ipmContinuousEDist_def, ipmContinuousEDist_eq_iSup, ENNReal.mul_iSup]
        refine iSup_le fun g ↦ ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun hg ↦ ?_
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hpos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total 0 (∫ x, g x ∂η - ∫ x, g x ∂μ) with h0 | h0
        · rw [abs_of_nonneg h0]
          refine (le_csSup hbdd ⟨_, ⟨-g, hG_sym g hg, rfl⟩, rfl⟩).trans_eq' ?_
          simp only [F, ContinuousMap.coe_smul, ContinuousMap.coe_neg, Pi.smul_apply, Pi.neg_apply,
            smul_eq_mul, mul_neg, integral_neg, integral_const_mul]
          ring
        · rw [abs_of_nonpos h0]
          refine (le_csSup hbdd ⟨_, ⟨g, hg, rfl⟩, rfl⟩).trans_eq' ?_
          simp only [F, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
          ring

private lemma iSup_prod_ereal_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [BorelSpace (X × X)]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    (cMap : X × X →ᵇ ℝ) (lam₁ lam₂ : ℝ≥0) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (π : Measure (X × X)) [IsFiniteMeasure π] :
    let e := ContinuousMap.linearIsometryBoundedOfCompact X ℝ ℝ
    let B : Set ((X →ᵇ ℝ) × (X →ᵇ ℝ)) :=
      (e '' ((lam₁ : ℝ) • G)) ×ˢ (e '' ((lam₂ : ℝ) • G))
    (⨆ p ∈ B,
      (((∫ x, p.1 x ∂μ) + (∫ y, p.2 y ∂ν) + measureToWeakDualB π (cSubB cMap p) : ℝ) : EReal)) =
      ((∫ z, cMap z ∂π : ℝ) : EReal) +
        ((lam₁ : ℝ≥0∞) * ipmEDist ((↑) '' G) (π.map Prod.fst) μ : EReal) +
        ((lam₂ : ℝ≥0∞) * ipmEDist ((↑) '' G) (π.map Prod.snd) ν : EReal) := by
  intro e B
  have hπ₁ : IsFiniteMeasure (π.map Prod.fst) := Measure.isFiniteMeasure_map π Prod.fst
  have hπ₂ : IsFiniteMeasure (π.map Prod.snd) := Measure.isFiniteMeasure_map π Prod.snd
  obtain ⟨u₁, _, hu₁_le, hu₁_approx, hu₁_coe⟩ :=
    iSup_smul_sub_integral_eq hG_ne hG_conv hG_sym hG_comp lam₁ (π.map Prod.fst) μ
  obtain ⟨u₂, _, hu₂_le, hu₂_approx, hu₂_coe⟩ :=
    iSup_smul_sub_integral_eq hG_ne hG_conv hG_sym hG_comp lam₂ (π.map Prod.snd) ν
  have hintc : Integrable cMap π :=
    cMap.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hobj_eq : ∀ p : (X →ᵇ ℝ) × (X →ᵇ ℝ),
      (∫ x, p.1 x ∂μ) + (∫ y, p.2 y ∂ν) + measureToWeakDualB π (cSubB cMap p) =
      (∫ z, cMap z ∂π) + (∫ x, p.1 x ∂μ - ∫ x, p.1 x ∂(π.map Prod.fst)) +
        (∫ y, p.2 y ∂ν - ∫ y, p.2 y ∂(π.map Prod.snd)) := fun ⟨f, g⟩ ↦ by
    dsimp only
    have hint_f : Integrable (fun z : X × X ↦ f z.1) π :=
      (f.continuous.comp continuous_fst).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hint_g : Integrable (fun z : X × X ↦ g z.2) π :=
      (g.continuous.comp continuous_snd).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hmf : ∫ z : X × X, f z.1 ∂π = ∫ x, f x ∂(π.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable).symm
    have hmg : ∫ z : X × X, g z.2 ∂π = ∫ y, g y ∂(π.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable g.continuous.measurable.aestronglyMeasurable).symm
    have h1 : ∫ z : X × X, (cMap z - f z.1 - g z.2) ∂π =
        ∫ z : X × X, (cMap z - f z.1) ∂π - ∫ z : X × X, g z.2 ∂π :=
      integral_sub (hintc.sub hint_f) hint_g
    have h2 : ∫ z : X × X, (cMap z - f z.1) ∂π =
        ∫ z : X × X, cMap z ∂π - ∫ z : X × X, f z.1 ∂π :=
      integral_sub hintc hint_f
    rw [measureToWeakDualB_apply]
    change (∫ x, f x ∂μ) + (∫ y, g y ∂ν) + ∫ z, (cMap z - f z.1 - g z.2) ∂π = _
    rw [h1, h2, hmf, hmg]
    ring
  rw [← hu₁_coe, ← hu₂_coe, ← EReal.coe_add, ← EReal.coe_add]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le ?_
    rintro ⟨f, g⟩ ⟨⟨f', hf', rfl⟩, ⟨g', hg', rfl⟩⟩
    rw [hobj_eq, EReal.coe_le_coe_iff]
    exact add_le_add_three le_rfl (hu₁_le f' hf') (hu₂_le g' hg')
  · set S := ⨆ p ∈ B,
      (((∫ x, p.1 x ∂μ) + (∫ y, p.2 y ∂ν) + measureToWeakDualB π (cSubB cMap p) : ℝ) : EReal)
    have h0₁ : (0 : X →ᵇ ℝ) ∈ e '' ((lam₁ : ℝ) • G) :=
      ⟨0, ⟨0, zero_mem_of_convex_symmetric hG_ne hG_conv hG_sym, smul_zero _⟩, map_zero e⟩
    have h0₂ : (0 : X →ᵇ ℝ) ∈ e '' ((lam₂ : ℝ) • G) :=
      ⟨0, ⟨0, zero_mem_of_convex_symmetric hG_ne hG_conv hG_sym, smul_zero _⟩, map_zero e⟩
    have h0_le : (((∫ z, cMap z ∂π : ℝ)) : EReal) ≤ S := by
      refine le_iSup₂_of_le ((0 : X →ᵇ ℝ), (0 : X →ᵇ ℝ)) ⟨h0₁, h0₂⟩ ?_
      rw [hobj_eq]
      simp
    have hS_bot : S ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) h0_le).ne'
    have hS_top : S ≠ ⊤ := by
      have hle : S ≤ (((∫ z, cMap z ∂π) + u₁ + u₂ : ℝ) : EReal) := by
        refine iSup₂_le ?_
        rintro ⟨f, g⟩ ⟨⟨f', hf', rfl⟩, ⟨g', hg', rfl⟩⟩
        rw [hobj_eq, EReal.coe_le_coe_iff]
        exact add_le_add_three le_rfl (hu₁_le f' hf') (hu₂_le g' hg')
      exact (lt_of_le_of_lt hle (EReal.coe_lt_top _)).ne
    rw [← EReal.coe_toReal hS_top hS_bot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨f, hf, hfu₁⟩ := hu₁_approx (ε / 2) (half_pos hε)
    obtain ⟨g, hg, hgu₂⟩ := hu₂_approx (ε / 2) (half_pos hε)
    have hle : (((∫ x, (e f) x ∂μ) + (∫ y, (e g) y ∂ν) +
        measureToWeakDualB π (cSubB cMap (e f, e g)) : ℝ) : EReal) ≤ S :=
      le_iSup₂_of_le (e f, e g) ⟨⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩⟩ le_rfl
    rw [← EReal.coe_toReal hS_top hS_bot, EReal.coe_le_coe_iff, hobj_eq (e f, e g)] at hle
    change (∫ z, cMap z ∂π) + u₁ + u₂ ≤ S.toReal + ε
    have h1 : (∫ x, (e f) x ∂μ - ∫ x, (e f) x ∂(π.map Prod.fst)) =
        (∫ x, f x ∂μ - ∫ x, f x ∂(π.map Prod.fst)) := rfl
    have h2 : (∫ y, (e g) y ∂ν - ∫ y, (e g) y ∂(π.map Prod.snd)) =
        (∫ y, g y ∂ν - ∫ y, g y ∂(π.map Prod.snd)) := rfl
    rw [h1, h2] at hle
    linarith

private lemma iInf_weakDualB_eval_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] (cMap : X × X →ᵇ ℝ) (μ ν : Measure X)
    (p : (X →ᵇ ℝ) × (X →ᵇ ℝ)) :
    (⨅ φ ∈ {φ : WeakDual ℝ (X × X →ᵇ ℝ) | ∀ h : X × X →ᵇ ℝ, 0 ≤ h → 0 ≤ φ h},
      (((∫ x, p.1 x ∂μ) + (∫ y, p.2 y ∂ν) + φ (cSubB cMap p) : ℝ) : EReal)) =
      have := Classical.propDecidable (∀ x y : X, p.1 x + p.2 y ≤ cMap (x, y))
      if ∀ x y : X, p.1 x + p.2 y ≤ cMap (x, y) then
        ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal)
      else ⊥ := by
  classical
  let A : Set (WeakDual ℝ (X × X →ᵇ ℝ)) :=
    {φ | ∀ h : X × X →ᵇ ℝ, 0 ≤ h → 0 ≤ φ h}
  by_cases hfeas : ∀ x y : X, p.1 x + p.2 y ≤ cMap (x, y)
  · rw [ite_eq_left hfeas]
    have hcsub_nonneg : (0 : X × X →ᵇ ℝ) ≤ cSubB cMap p := fun ⟨x, y⟩ ↦ by
      change 0 ≤ cMap (x, y) - p.1 x - p.2 y
      linarith [hfeas x y]
    refine le_antisymm ?_ (le_iInf₂ fun φ hφ ↦ EReal.coe_le_coe_iff.mpr (by
      linarith [hφ (cSubB cMap p) hcsub_nonneg]))
    refine iInf₂_le_of_le (0 : WeakDual ℝ (X × X →ᵇ ℝ)) (fun _ _ ↦ le_rfl) ?_
    have hzero : (0 : WeakDual ℝ (X × X →ᵇ ℝ)) (cSubB cMap p) = 0 := rfl
    rw [hzero, add_zero]
  · rw [ite_eq_right hfeas, eq_bot_iff, le_bot_iff]
    push Not at hfeas
    obtain ⟨x₀, y₀, hlt⟩ := hfeas
    let ev₀ : WeakDual ℝ (X × X →ᵇ ℝ) := StrongDual.toWeakDual <|
      { toFun := fun h ↦ h (x₀, y₀)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_eval_const (x₀, y₀) }
    have hev₀_mem : ∀ t : ℝ, 0 ≤ t → t • ev₀ ∈ A := fun t ht h hh ↦
      mul_nonneg ht (hh (x₀, y₀))
    rw [iInf_eq_bot]
    intro b hb
    induction b using EReal.rec with
    | bot => exact absurd hb (lt_irrefl _)
    | coe r =>
      have hneg : cSubB cMap p (x₀, y₀) < 0 := by simp [cSubB_apply]; linarith
      set d : ℝ := -cSubB cMap p (x₀, y₀)
      have hd : 0 < d := neg_pos.mpr hneg
      set t : ℝ := max (((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν) - r + 1) / d) 0
      have ht0 : 0 ≤ t := le_max_right _ _
      refine ⟨t • ev₀, ?_⟩
      rw [iInf_pos (hev₀_mem t ht0), EReal.coe_lt_coe_iff]
      have hval : (t • ev₀) (cSubB cMap p) = -t * d := by
        change t * cSubB cMap p (x₀, y₀) = -t * (-cSubB cMap p (x₀, y₀))
        ring
      have htd : ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν) - r + 1) ≤ t * d :=
        (div_le_iff₀ hd).mp (le_max_left _ _)
      linarith
    | top =>
      have h0A : (0 : WeakDual ℝ (X × X →ᵇ ℝ)) ∈ A := fun _ _ ↦ le_rfl
      refine ⟨0, ?_⟩
      rw [iInf_pos h0A]
      exact EReal.coe_lt_top _

private lemma weakDual_sInf_sSup_eq {H F : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    (A : Set (WeakDual ℝ H)) (B : Set F) (L : WeakDual ℝ H → F → ℝ)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) (hB_comp : IsCompact B)
    (hcont_x : ∀ p ∈ B, ContinuousOn (fun φ ↦ L φ p) A)
    (hconv_x : ∀ p ∈ B, ConvexOn ℝ A (fun φ ↦ L φ p))
    (hcont_y : ∀ φ ∈ A, ContinuousOn (fun p ↦ L φ p) B)
    (hconc_y : ∀ φ ∈ A, ConcaveOn ℝ B (fun p ↦ L φ p)) :
    (∃ pStar ∈ B, (⨅ φ ∈ A, (L φ pStar : EReal)) = ⨅ φ ∈ A, ⨆ p ∈ B, (L φ p : EReal)) ∧
    (⨆ p ∈ B, ⨅ φ ∈ A, (L φ p : EReal)) = ⨅ φ ∈ A, ⨆ p ∈ B, (L φ p : EReal) :=
  ⟨Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
     hB_ne hB_conv hB_comp hcont_x hconv_x hcont_y hconc_y,
   Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
     hB_ne hB_conv hB_comp hcont_x hconv_x hcont_y hconc_y⟩

private lemma minimax_setup_eq {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [BorelSpace (X × X)]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    {c : X × X → ℝ} (hc : Continuous c) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ pStar ∈ ((lam₁ : ℝ) • G) ×ˢ ((lam₂ : ℝ) • G),
      (have := Classical.propDecidable (∀ x y : X, pStar.1 x + pStar.2 y ≤ c (x, y))
       if ∀ x y : X, pStar.1 x + pStar.2 y ≤ c (x, y) then
         ((∫ x, pStar.1 x ∂μ + ∫ y, pStar.2 y ∂ν : ℝ) : EReal)
       else ⊥) =
        ipmUnbalancedRealCost ((↑) '' G) c lam₁ lam₂ μ ν ∧
      ipmUnbalancedRealCost ((↑) '' G) c lam₁ lam₂ μ ν =
        ipmUnbalancedDualValue G c lam₁ lam₂ μ ν := by
  classical
  let e := ContinuousMap.linearIsometryBoundedOfCompact X ℝ ℝ
  let eprod := ContinuousMap.linearIsometryBoundedOfCompact (X × X) ℝ ℝ
  let cMap : X × X →ᵇ ℝ := eprod ⟨c, hc⟩
  let A : Set (WeakDual ℝ (X × X →ᵇ ℝ)) :=
    {φ | ∀ h : X × X →ᵇ ℝ, 0 ≤ h → 0 ≤ φ h}
  let B : Set ((X →ᵇ ℝ) × (X →ᵇ ℝ)) :=
    (e '' ((lam₁ : ℝ) • G)) ×ˢ (e '' ((lam₂ : ℝ) • G))
  let L : WeakDual ℝ (X × X →ᵇ ℝ) → ((X →ᵇ ℝ) × (X →ᵇ ℝ)) → ℝ :=
    fun φ p ↦ (∫ x, p.1 x ∂μ) + (∫ y, p.2 y ∂ν) + φ (cSubB cMap p)
  have hA_conv : Convex ℝ A := fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb _ h hh ↦
    add_nonneg (mul_nonneg ha (hφ₁ h hh)) (mul_nonneg hb (hφ₂ h hh))
  have hB_ne : B.Nonempty :=
    ⟨(0, 0),
     ⟨0, ⟨0, zero_mem_of_convex_symmetric hG_ne hG_conv hG_sym, smul_zero _⟩, map_zero e⟩,
     ⟨0, ⟨0, zero_mem_of_convex_symmetric hG_ne hG_conv hG_sym, smul_zero _⟩, map_zero e⟩⟩
  have hB_conv : Convex ℝ B :=
    ((hG_conv.smul (lam₁ : ℝ)).linear_image e.toLinearMap).prod
      ((hG_conv.smul (lam₂ : ℝ)).linear_image e.toLinearMap)
  have hB_comp : IsCompact B :=
    ((hG_comp.image (continuous_const_smul (lam₁ : ℝ))).image e.continuous).prod
      ((hG_comp.image (continuous_const_smul (lam₂ : ℝ))).image e.continuous)
  have hcont_x : ∀ p ∈ B, ContinuousOn (fun φ ↦ L φ p) A := fun p _ ↦
    (continuous_const.add (WeakDual.eval_continuous (cSubB cMap p))).continuousOn
  have hconv_x : ∀ p ∈ B, ConvexOn ℝ A (fun φ ↦ L φ p) := fun p _ ↦
    ⟨hA_conv, fun φ₁ _ φ₂ _ a b _ _ hab ↦ by
      dsimp only [L]
      have hlin : (a • φ₁ + b • φ₂) (cSubB cMap p) =
          a * φ₁ (cSubB cMap p) + b * φ₂ (cSubB cMap p) := rfl
      rw [hlin]
      linear_combination -((∫ x, p.1 x ∂μ) + (∫ y, p.2 y ∂ν)) * hab⟩
  have hcont_y : ∀ φ ∈ A, ContinuousOn (fun p ↦ L φ p) B := fun φ _ ↦
    (((continuous_integral_continuousMap μ).comp (e.symm.continuous.comp continuous_fst)).add
      ((continuous_integral_continuousMap ν).comp (e.symm.continuous.comp continuous_snd))).add
      (φ.continuous.comp (continuous_cSubB cMap)) |>.continuousOn
  have hconc_y : ∀ φ ∈ A, ConcaveOn ℝ B (fun p ↦ L φ p) := fun φ _ ↦
    ⟨hB_conv, fun p _ q _ a b _ _ hab ↦ by
      dsimp only [L]
      have hp1 : Integrable p.1 μ :=
        p.1.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hq1 : Integrable q.1 μ :=
        q.1.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hp2 : Integrable p.2 ν :=
        p.2.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hq2 : Integrable q.2 ν :=
        q.2.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hI1 : ∫ x, (a • p + b • q).1 x ∂μ = a * ∫ x, p.1 x ∂μ + b * ∫ x, q.1 x ∂μ := by
        change ∫ x, (a * p.1 x + b * q.1 x) ∂μ = _
        rw [integral_add (hp1.const_mul a) (hq1.const_mul b),
          integral_const_mul, integral_const_mul]
      have hI2 : ∫ y, (a • p + b • q).2 y ∂ν = a * ∫ y, p.2 y ∂ν + b * ∫ y, q.2 y ∂ν := by
        change ∫ y, (a * p.2 y + b * q.2 y) ∂ν = _
        rw [integral_add (hp2.const_mul a) (hq2.const_mul b),
          integral_const_mul, integral_const_mul]
      have hφ_lin : φ (cSubB cMap (a • p + b • q)) =
          a * φ (cSubB cMap p) + b * φ (cSubB cMap q) := by
        rw [cSubB_smul_add cMap p q hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hI1, hI2, hφ_lin]
      simp only [smul_eq_mul]
      linarith⟩
  obtain ⟨⟨pStarB, hpStarB, hpStarB_eq⟩, hminimax⟩ :=
    weakDual_sInf_sSup_eq A B L hB_ne hB_conv hB_comp hcont_x hconv_x hcont_y hconc_y
  have hcMap_eq : (cMap : X × X → ℝ) = c := rfl
  have hprimal : (⨅ φ ∈ A, ⨆ p ∈ B, (L φ p : EReal)) =
      ipmUnbalancedRealCost ((↑) '' G) c lam₁ lam₂ μ ν := by
    refine le_antisymm
      (le_ipmUnbalancedRealCost (DFunLike.coe '' G) c lam₁ lam₂ μ ν fun π hπ ↦ ?_)
      (le_iInf₂ fun φ hφ ↦ ?_)
    · rw [ite_eq_left (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
      refine iInf₂_le_of_le (measureToWeakDualB π) (fun h hh ↦ integral_nonneg hh) ?_
      have hsup := iSup_prod_ereal_eq hG_ne hG_conv hG_sym hG_comp cMap lam₁ lam₂ μ ν π
      rw [hcMap_eq] at hsup
      exact hsup.le
    · obtain ⟨π, hπ, hπφ⟩ := weakDualB_pos_exists_finite_measure φ hφ
      have hφ_eq : φ = measureToWeakDualB π := DFunLike.ext _ _ fun h ↦ (hπφ h).symm
      have hsup := iSup_prod_ereal_eq hG_ne hG_conv hG_sym hG_comp cMap lam₁ lam₂ μ ν π
      rw [hcMap_eq] at hsup
      rw [hφ_eq, hsup]
      have hle := ipmUnbalancedRealCost_le (DFunLike.coe '' G) c lam₁ lam₂ μ ν hπ
      rw [ite_eq_left (hc.integrable_of_hasCompactSupport (.of_compactSpace _))] at hle
      exact hle
  have hdual : (⨆ p ∈ B, ⨅ φ ∈ A, (L φ p : EReal)) =
      ipmUnbalancedDualValue G c lam₁ lam₂ μ ν := by
    dsimp only [L, A]
    simp_rw [iInf_weakDualB_eval_eq cMap μ ν]
    refine le_antisymm (iSup₂_le ?_) (ipmUnbalancedDualValue_le G c lam₁ lam₂ μ ν fun p hp ↦ ?_)
    · rintro ⟨f, g⟩ ⟨⟨f', hf', rfl⟩, ⟨g', hg', rfl⟩⟩
      split_ifs with hfeas
      · have hfeas' : ∀ x y : X, (f', g').1 x + (f', g').2 y ≤ c (x, y) := hfeas
        exact le_ipmUnbalancedDualValue
          ((mem_ipmUnbalancedDualSet_iff G c lam₁ lam₂ (f', g')).mpr ⟨hf', hg', hfeas'⟩) μ ν
      · exact bot_le
    · rw [mem_ipmUnbalancedDualSet_iff] at hp
      refine le_iSup₂_of_le (e p.1, e p.2) ⟨⟨p.1, hp.1, rfl⟩, ⟨p.2, hp.2.1, rfl⟩⟩ ?_
      have hfeas : ∀ x y : X, (e p.1) x + (e p.2) y ≤ cMap (x, y) := hp.2.2
      rw [ite_eq_left hfeas]
      rfl
  rcases hpStarB with ⟨⟨fStar, hfStar, hfStar_eq⟩, ⟨gStar, hgStar, hgStar_eq⟩⟩
  refine ⟨(fStar, gStar), ⟨hfStar, hgStar⟩, ?_, ?_⟩
  · have hpStar_eq' := hpStarB_eq.trans hprimal
    dsimp only [L, A] at hpStar_eq'
    rw [iInf_weakDualB_eval_eq cMap μ ν] at hpStar_eq'
    have hf1 : (pStarB.1 : X → ℝ) = fStar := by rw [← hfStar_eq]; rfl
    have hg1 : (pStarB.2 : X → ℝ) = gStar := by rw [← hgStar_eq]; rfl
    simpa only [hf1, hg1, hcMap_eq] using hpStar_eq'
  · rw [← hprimal, ← hminimax, hdual]

/-- **Strong Kantorovich–Sion minimax duality** for `MeasureTheory.ipmUnbalancedRealCost` on
compact Hausdorff spaces. -/
theorem ipmUnbalancedRealCost_eq_dualValue {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [BorelSpace (X × X)]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    {c : X × X → ℝ} (hc : Continuous c) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmUnbalancedRealCost ((↑) '' G) c lam₁ lam₂ μ ν =
      ipmUnbalancedDualValue G c lam₁ lam₂ μ ν :=
  (minimax_setup_eq hG_ne hG_conv hG_sym hG_comp hc lam₁ lam₂ μ ν).choose_spec.2.2

/-- **Strong Kantorovich–Sion minimax duality** for `MeasureTheory.ipmUnbalancedTransportCost`
when `c` is continuous and nonnegative on a compact Hausdorff space. -/
theorem ipmUnbalancedTransportCost_eq_dualValue {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [BorelSpace (X × X)]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    {c : X × X → ℝ} (hc : Continuous c) (hc_nonneg : ∀ z, 0 ≤ c z) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (ipmUnbalancedTransportCost ((↑) '' G) (fun z ↦ ENNReal.ofReal (c z))
      lam₁ lam₂ μ ν : EReal) =
      ipmUnbalancedDualValue G c lam₁ lam₂ μ ν := by
  rw [coe_ipmUnbalancedTransportCost_of_continuous_nonneg (DFunLike.coe '' G) hc hc_nonneg]
  exact ipmUnbalancedRealCost_eq_dualValue hG_ne hG_conv hG_sym hG_comp hc lam₁ lam₂ μ ν

/-- Finiteness of `MeasureTheory.ipmUnbalancedTransportCost` for norm-compact generating classes
`G : Set C(X, ℝ)` and arbitrary ground costs `c : X × X → ℝ≥0∞` on compact spaces (tested at the
zero coupling `π = 0`). -/
theorem ipmUnbalancedTransportCost_ne_top {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {G : Set C(X, ℝ)} (hG_comp : IsCompact G) (c : X × X → ℝ≥0∞) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmUnbalancedTransportCost ((↑) '' G) c lam₁ lam₂ μ ν ≠ ⊤ := by
  have h0 : IsFiniteMeasure (0 : Measure (X × X)) := inferInstance
  have hle := ipmUnbalancedTransportCost_le (DFunLike.coe '' G) c lam₁ lam₂ μ ν h0
  simp only [lintegral_zero_measure, Measure.map_zero, zero_add] at hle
  have hipm_fin : ∀ η : Measure X, IsFiniteMeasure η → ipmEDist ((↑) '' G) 0 η ≠ ⊤ := by
    intro η hη
    rcases isEmpty_or_nonempty G with hE | hNE
    · have hempty : ((↑) '' G : Set (X → ℝ)) = ∅ :=
        Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty G)
      rw [hempty, ipmEDist_empty]
      exact ENNReal.zero_ne_top
    · obtain ⟨M, hM⟩ := (hG_comp.image (continuous_integral_continuousMap η).abs).bddAbove
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top ?_
      rw [← ipmContinuousEDist_def]
      refine ipmContinuousEDist_le fun f hf ↦ ?_
      simp only [integral_zero_measure, zero_sub, abs_neg]
      exact ENNReal.ofReal_le_ofReal (hM ⟨f, hf, rfl⟩)
  have hfin : (lam₁ : ℝ≥0∞) * ipmEDist ((↑) '' G) 0 μ +
      (lam₂ : ℝ≥0∞) * ipmEDist ((↑) '' G) 0 ν ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (hipm_fin μ inferInstance),
       ENNReal.mul_ne_top ENNReal.coe_ne_top (hipm_fin ν inferInstance)⟩
  exact ne_top_of_le_ne_top hfin hle

/-- Real-cost specialization of `MeasureTheory.ipmUnbalancedTransportCost_ne_top`. -/
theorem ipmUnbalancedTransportCost_ne_top_of_continuous {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {G : Set C(X, ℝ)} (hG_comp : IsCompact G) (c : X × X → ℝ) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmUnbalancedTransportCost ((↑) '' G) (fun z ↦ ENNReal.ofReal (c z))
      lam₁ lam₂ μ ν ≠ ⊤ :=
  ipmUnbalancedTransportCost_ne_top hG_comp (fun z ↦ ENNReal.ofReal (c z)) lam₁ lam₂ μ ν

/-- **Dual attainment** for `MeasureTheory.ipmUnbalancedRealCost` whenever
`MeasureTheory.ipmUnbalancedDualSet` is nonempty. -/
theorem exists_dual_maximizer_ipmUnbalancedRealCost {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [BorelSpace (X × X)]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    {c : X × X → ℝ} (hc : Continuous c) (lam₁ lam₂ : ℝ≥0)
    (hdual_ne : (ipmUnbalancedDualSet G c lam₁ lam₂).Nonempty)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ p ∈ ipmUnbalancedDualSet G c lam₁ lam₂,
      ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal) =
        ipmUnbalancedRealCost ((↑) '' G) c lam₁ lam₂ μ ν := by
  classical
  obtain ⟨pStar, hpStar, hpStar_val, hduality⟩ :=
    minimax_setup_eq hG_ne hG_conv hG_sym hG_comp hc lam₁ lam₂ μ ν
  split_ifs at hpStar_val with hfeas
  · exact ⟨pStar, (mem_ipmUnbalancedDualSet_iff G c lam₁ lam₂ _).mpr
      ⟨hpStar.1, hpStar.2, hfeas⟩, hpStar_val⟩
  · obtain ⟨p₀, hp₀⟩ := hdual_ne
    have hbot : ((∫ x, p₀.1 x ∂μ + ∫ y, p₀.2 y ∂ν : ℝ) : EReal) ≤ ⊥ :=
      ((le_ipmUnbalancedDualValue hp₀ μ ν).trans_eq hduality.symm).trans_eq hpStar_val.symm
    exact absurd hbot (not_le_of_gt (EReal.bot_lt_coe _))

/-- **Dual attainment** for `MeasureTheory.ipmUnbalancedTransportCost` when `c` is continuous and
nonnegative (where `(0, 0)` is automatically dual feasible). -/
theorem exists_dual_maximizer_ipmUnbalancedTransportCost {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [BorelSpace (X × X)]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    {c : X × X → ℝ} (hc : Continuous c) (hc_nonneg : ∀ z, 0 ≤ c z) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ p ∈ ipmUnbalancedDualSet G c lam₁ lam₂,
      ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal) =
        (ipmUnbalancedTransportCost ((↑) '' G) (fun z ↦ ENNReal.ofReal (c z))
          lam₁ lam₂ μ ν : EReal) := by
  have h0 : (0 : C(X, ℝ)) ∈ G := zero_mem_of_convex_symmetric hG_ne hG_conv hG_sym
  have hdual_ne : (ipmUnbalancedDualSet G c lam₁ lam₂).Nonempty :=
    ⟨(0, 0), (mem_ipmUnbalancedDualSet_iff G c lam₁ lam₂ (0, 0)).mpr
      ⟨⟨0, h0, smul_zero _⟩, ⟨0, h0, smul_zero _⟩, fun x y ↦ by simpa using hc_nonneg (x, y)⟩⟩
  rw [coe_ipmUnbalancedTransportCost_of_continuous_nonneg (DFunLike.coe '' G) hc hc_nonneg]
  exact exists_dual_maximizer_ipmUnbalancedRealCost hG_ne hG_conv hG_sym hG_comp hc
    lam₁ lam₂ hdual_ne μ ν

/-- Compact metric space specialization of
`MeasureTheory.ipmUnbalancedTransportCost_eq_dualValue`. -/
theorem ipmUnbalancedTransportCost_eq_dualValue_of_metricSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    {c : X × X → ℝ} (hc : Continuous c) (hc_nonneg : ∀ z, 0 ≤ c z) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (ipmUnbalancedTransportCost ((↑) '' G) (fun z ↦ ENNReal.ofReal (c z))
      lam₁ lam₂ μ ν : EReal) =
      ipmUnbalancedDualValue G c lam₁ lam₂ μ ν :=
  ipmUnbalancedTransportCost_eq_dualValue hG_ne hG_conv hG_sym hG_comp hc hc_nonneg
    lam₁ lam₂ μ ν

/-- Compact metric space specialization of
`MeasureTheory.exists_dual_maximizer_ipmUnbalancedTransportCost`. -/
theorem exists_dual_maximizer_ipmUnbalancedTransportCost_of_metricSpace {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sym : ∀ f ∈ G, -f ∈ G) (hG_comp : IsCompact G)
    {c : X × X → ℝ} (hc : Continuous c) (hc_nonneg : ∀ z, 0 ≤ c z) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ p ∈ ipmUnbalancedDualSet G c lam₁ lam₂,
      ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal) =
        (ipmUnbalancedTransportCost ((↑) '' G) (fun z ↦ ENNReal.ofReal (c z))
          lam₁ lam₂ μ ν : EReal) :=
  exists_dual_maximizer_ipmUnbalancedTransportCost hG_ne hG_conv hG_sym hG_comp hc hc_nonneg
    lam₁ lam₂ μ ν

/-- Arzelà–Ascoli corollary for strong minimax duality: if `G : Set C(X, ℝ)` on a compact metric
space is nonempty, closed, pointwise bounded, convex, symmetric, and induces a sequentially
weakly continuous IPM `ipmContinuousDist G`, then strong duality holds for
`MeasureTheory.ipmUnbalancedRealCost`. -/
theorem ipmUnbalancedRealCost_eq_dualValue_of_weakContinuous {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_closed : IsClosed G)
    (hG_bdd : ∀ x, ∃ M : ℝ, ∀ f ∈ G, |f x| ≤ M)
    (hG_conv : Convex ℝ G) (hG_sym : ∀ f ∈ G, -f ∈ G)
    (hG_cont : ∀ {μs νs : ℕ → Measure X} {μ ν : Measure X},
      (∀ k, IsFiniteMeasure (μs k)) → (∀ k, IsFiniteMeasure (νs k)) →
      IsFiniteMeasure μ → IsFiniteMeasure ν →
      (∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂μs k) atTop (𝓝 (∫ x, φ x ∂μ))) →
      (∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂νs k) atTop (𝓝 (∫ x, φ x ∂ν))) →
      Tendsto (fun k ↦ ipmContinuousDist G (μs k) (νs k)) atTop
        (𝓝 (ipmContinuousDist G μ ν)))
    {c : X × X → ℝ} (hc : Continuous c) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ipmUnbalancedRealCost ((↑) '' G) c lam₁ lam₂ μ ν =
      ipmUnbalancedDualValue G c lam₁ lam₂ μ ν :=
  ipmUnbalancedRealCost_eq_dualValue hG_ne hG_conv hG_sym
    (isCompact_of_weakContinuous_ipmContinuousDist G hG_closed hG_bdd hG_cont)
    hc lam₁ lam₂ μ ν

/-- Arzelà–Ascoli corollary for dual attainment of `MeasureTheory.ipmUnbalancedTransportCost`
when `c` is continuous and nonnegative. -/
theorem exists_dual_maximizer_ipmUnbalancedTransportCost_of_weakContinuous {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set C(X, ℝ)} (hG_ne : G.Nonempty) (hG_closed : IsClosed G)
    (hG_bdd : ∀ x, ∃ M : ℝ, ∀ f ∈ G, |f x| ≤ M)
    (hG_conv : Convex ℝ G) (hG_sym : ∀ f ∈ G, -f ∈ G)
    (hG_cont : ∀ {μs νs : ℕ → Measure X} {μ ν : Measure X},
      (∀ k, IsFiniteMeasure (μs k)) → (∀ k, IsFiniteMeasure (νs k)) →
      IsFiniteMeasure μ → IsFiniteMeasure ν →
      (∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂μs k) atTop (𝓝 (∫ x, φ x ∂μ))) →
      (∀ φ : C(X, ℝ), Tendsto (fun k ↦ ∫ x, φ x ∂νs k) atTop (𝓝 (∫ x, φ x ∂ν))) →
      Tendsto (fun k ↦ ipmContinuousDist G (μs k) (νs k)) atTop
        (𝓝 (ipmContinuousDist G μ ν)))
    {c : X × X → ℝ} (hc : Continuous c) (hc_nonneg : ∀ z, 0 ≤ c z) (lam₁ lam₂ : ℝ≥0)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ p ∈ ipmUnbalancedDualSet G c lam₁ lam₂,
      ((∫ x, p.1 x ∂μ + ∫ y, p.2 y ∂ν : ℝ) : EReal) =
        (ipmUnbalancedTransportCost ((↑) '' G) (fun z ↦ ENNReal.ofReal (c z))
          lam₁ lam₂ μ ν : EReal) :=
  exists_dual_maximizer_ipmUnbalancedTransportCost hG_ne hG_conv hG_sym
    (isCompact_of_weakContinuous_ipmContinuousDist G hG_closed hG_bdd hG_cont)
    hc hc_nonneg lam₁ lam₂ μ ν

end SionDuality

end MeasureTheory
