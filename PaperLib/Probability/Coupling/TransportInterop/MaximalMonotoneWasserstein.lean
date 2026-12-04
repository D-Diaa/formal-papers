/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.CDF
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Maximal Couplings, Monotone Couplings, Doeblin Minorization, and Wasserstein Transport

This module builds a bidirectional interoperability layer connecting probabilistic coupling theory
(`ProbabilityTheory.IsMaximalCoupling`, `ProbabilityTheory.dobrushinCoupling`,
`ProbabilityTheory.IsMonotoneCoupling`, `ProbabilityTheory.IsStochasticallyDominated`, and
`ProbabilityTheory.IsDoeblinMinorized`) with extended Kantorovich optimal transport and Wasserstein
distances (`TauCeti.transportCost`, `TauCeti.IsOptimalCoupling`, `TauCeti.Coupling`, and
`TauCeti.wassersteinEDist`):

1. **Discrete-metric optimal transport, total variation, and maximal couplings**: defines the
   canonical `0`--`1` discrete transport cost `discreteTransportCost`, establishes the exact
   identity `2 * TauCeti.transportCost discreteTransportCost μ ν = etvDist μ ν`, proves the
   bidirectional equivalence between Kantorovich optimality for `discreteTransportCost` and
   `ProbabilityTheory.IsMaximalCoupling`, and derives discrete-metric `W_1` and `W_p` identities
   together with bounded-metric upper bounds and uniformly-separated lower bounds relating `W_1`
   and total variation.
2. **One-dimensional monotone couplings and `L^1` CDF transport**: lifts any monotone coupling
   `ProbabilityTheory.IsMonotoneCoupling` to a bundled `TauCeti.Coupling`, proves via layer-cake
   integration that every monotone coupling on `ℝ` achieves exact transport cost
   `∫⁻ s, ENNReal.ofReal (cdf μ s - cdf ν s) = ∫⁻ s, ‖cdf μ s - cdf ν s‖ₑ = W_1(μ, ν)` and is
   therefore Kantorovich-optimal for `edist`, and derives the exact mean-difference formula
   `W_1(μ, ν) = ENNReal.ofReal ((∫ y, y ∂ν) - (∫ x, x ∂μ))` under stochastic dominance and finite
   first moments.
3. **One-step and iterated Wasserstein contraction from Doeblin minorization**: transfers
   Dobrushin ergodic-coefficient and global Doeblin minorization bounds to one-step and `n`-step
   `W_1` contraction on bounded extended pseudometric spaces, pure `W_1`-to-`W_1` contraction on
   discrete metric spaces, and convergence to invariant measures in both `ℝ≥0∞` and `ℝ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

In namespace `PaperLib.ProbabilityTheory.Coupling.TransportInterop`:
* `PaperLib.ProbabilityTheory.Coupling.TransportInterop.discreteTransportCost`: canonical `0`--`1`
  discrete transport cost on `X × X`.
* `PaperLib.ProbabilityTheory.Coupling.TransportInterop.monotoneCouplingToCoupling`: bundled
  `TauCeti.Coupling` constructor from `ProbabilityTheory.IsMonotoneCoupling`.

## Main results

* `PaperLib.ProbabilityTheory.Coupling.TransportInterop.two_mul_transportCost_discrete_eq_etvDist`,
  `PaperLib.ProbabilityTheory.Coupling.TransportInterop.maximalCoupling_attains_tv_cost`,
  `PaperLib.ProbabilityTheory.Coupling.TransportInterop.dobrushinCoupling_isOptimal_discreteCost`,
  and `isOptimalCoupling_discreteCost_iff_isMaximalCoupling`: Kantorovich--Dobrushin equivalence
  between discrete optimal transport and maximal couplings.
* `two_mul_wassersteinEDist_one_eq_etvDist_of_discrete`,
  `two_mul_wassersteinEDist_rpow_eq_etvDist_of_discrete`,
  `two_mul_wassersteinEDist_one_le_mul_etvDist`, and
  `mul_etvDist_le_two_mul_wassersteinEDist_one`: metric-space Wasserstein--total-variation
  identities and two-sided bounds.
* `lintegral_edist_eq_lintegral_cdf_sub_of_isMonotoneCoupling`,
  `monotoneCoupling_wassersteinOne_cdf_eq`, and
  `wassersteinEDist_one_eq_ofReal_mean_sub_of_isStochasticallyDominated`: optimality of 1D monotone
  couplings and mean-difference `W_1` formula under stochastic dominance.
* `two_mul_wassersteinEDist_one_comp_le_dobrushinCoeff`,
  `doeblinMinorization_wasserstein_contraction`,
  `doeblinMinorization_wasserstein_pow_contraction`,
  `doeblinMinorization_wasserstein_pow_contraction_of_discrete`,
  `doeblinMinorization_tendsto_wasserstein_invariant`, and
  `doeblinMinorization_lipschitz_integral_pow_le`: Dobrushin and Doeblin `W_1` contraction,
  mixing, and Lipschitz-observable decay.

## References

* [S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*][meyntweedie1993] (1993),
  Springer London, Ch. 16, ISBN 978-1-4471-3269-1.
* C. Villani, *Optimal Transport: Old and New* (2009), Grundlehren der mathematischen Wissenschaften
  338, Ch. 1, Ch. 2, and Ch. 6, doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
* [O. Kallenberg, *Foundations of modern probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Ch. 4, Ch. 8, and Ch. 19, doi:10.1007/978-3-030-61871-1, ISBN
  978-3-030-61870-4.

## Tags

maximal coupling, monotone coupling, Doeblin minorization, Wasserstein distance, total variation
-/

public section

namespace PaperLib.ProbabilityTheory.Coupling.TransportInterop

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open _root_.ProbabilityTheory

/-! ### Section 1: Discrete Transport Cost, Total Variation, and Maximal Couplings -/

section DiscreteTransportCost

variable {X : Type*}

/-- The canonical discrete `0`--`1` transport cost on `X × X`: zero on the diagonal and one off
the diagonal. -/
noncomputable def discreteTransportCost (z : X × X) : ℝ≥0∞ :=
  (Set.diagonal X)ᶜ.indicator 1 z

/-- Definitional unfolding of `discreteTransportCost` as an indicator function on `X × X`. -/
theorem discreteTransportCost_def :
    (discreteTransportCost : X × X → ℝ≥0∞) = (Set.diagonal X)ᶜ.indicator 1 := by
  rfl

/-- Pointwise evaluation of `discreteTransportCost` as a conditional `0`--`1` cost. -/
theorem discreteTransportCost_apply [DecidableEq X] (z : X × X) :
    discreteTransportCost z = if z.1 = z.2 then 0 else 1 := by
  by_cases h : z.1 = z.2
  · simp [discreteTransportCost, h]
  · simp [discreteTransportCost, h]

/-- The discrete transport cost vanishes on the diagonal. -/
@[simp]
theorem discreteTransportCost_self (x : X) : discreteTransportCost (x, x) = 0 := by
  simp [discreteTransportCost]

/-- The discrete transport cost equals `1` on pairs of distinct points. -/
theorem discreteTransportCost_of_ne {x y : X} (h : x ≠ y) :
    discreteTransportCost (x, y) = 1 := by
  simp [discreteTransportCost, h]

/-- Symmetry of the discrete transport cost. -/
theorem discreteTransportCost_symm (x y : X) :
    discreteTransportCost (x, y) = discreteTransportCost (y, x) := by
  by_cases h : x = y
  · subst h; simp
  · rw [discreteTransportCost_of_ne h, discreteTransportCost_of_ne (Ne.symm h)]

/-- The discrete transport cost is bounded above by `1`. -/
theorem discreteTransportCost_le_one (z : X × X) : discreteTransportCost z ≤ 1 := by
  rcases z with ⟨x, y⟩
  by_cases h : x = y <;> simp [discreteTransportCost, h]

/-- Measurability of `discreteTransportCost` whenever the diagonal is measurable. -/
@[fun_prop]
theorem measurable_discreteTransportCost [MeasurableSpace X] [MeasurableEq X] :
    Measurable (discreteTransportCost : X × X → ℝ≥0∞) := by
  rw [discreteTransportCost_def]
  exact measurable_const.indicator measurableSet_diagonal.compl

/-- Integrating `discreteTransportCost` against any measure `π` on `X × X` yields the off-diagonal
mass `π (Set.diagonal X)ᶜ`. -/
theorem lintegral_discreteTransportCost_eq [MeasurableSpace X] [MeasurableEq X]
    (π : Measure (X × X)) :
    ∫⁻ z, discreteTransportCost z ∂π = π (Set.diagonal X)ᶜ := by
  rw [discreteTransportCost_def, lintegral_indicator_one measurableSet_diagonal.compl]

end DiscreteTransportCost

section MaximalCouplingTV

variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]

/-- **Kantorovich--Dobrushin discrete transport cost identity (`ℝ≥0∞`)**: for finite measures of
equal total mass on a space with measurable diagonal, twice the optimal discrete transport cost
equals the extended total variation distance `etvDist μ ν`. -/
theorem two_mul_transportCost_discrete_eq_etvDist {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    2 * TauCeti.transportCost discreteTransportCost μ ν = etvDist μ ν := by
  refine le_antisymm ?_ ?_
  · calc
      2 * TauCeti.transportCost discreteTransportCost μ ν
          ≤ 2 * ∫⁻ z, discreteTransportCost z ∂(dobrushinCoupling μ ν) := by
            gcongr
            exact TauCeti.transportCost_le_lintegral
              (isCoupling_dobrushinCoupling hmass) discreteTransportCost
      _ = 2 * dobrushinCoupling μ ν (diagonal X)ᶜ := by
            rw [lintegral_discreteTransportCost_eq]
      _ = etvDist μ ν := two_mul_dobrushinCoupling_compl_diagonal hmass
  · rw [← TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top]
    refine TauCeti.le_transportCost fun π hπ ↦ ?_
    rw [lintegral_const_mul 2 measurable_discreteTransportCost, lintegral_discreteTransportCost_eq]
    exact etvDist_le_two_mul_measure_compl_diagonal hπ

/-- **Kantorovich--Dobrushin discrete transport cost identity (`ℝ`)**: for finite measures of equal
total mass on a space with measurable diagonal, twice the real optimal discrete transport cost
equals `tvDist μ ν`. -/
theorem two_mul_toReal_transportCost_discrete_eq_tvDist {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    2 * (TauCeti.transportCost discreteTransportCost μ ν).toReal = tvDist μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  have hreal := congrArg ENNReal.toReal (two_mul_transportCost_discrete_eq_etvDist hmass)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ofReal_tvDist,
    ENNReal.toReal_ofReal tvDist_nonneg] at hreal
  exact hreal

/-- Every maximal coupling attains total variation cost `etvDist μ ν / 2` and is a Kantorovich
optimal coupling for `discreteTransportCost`. -/
theorem maximalCoupling_attains_tv_cost {π : Measure (X × X)} {μ ν : Measure X} [IsFiniteMeasure μ]
    (hπ : IsMaximalCoupling π μ ν) :
    2 * ∫⁻ z, discreteTransportCost z ∂π = etvDist μ ν ∧
      TauCeti.IsOptimalCoupling discreteTransportCost π μ ν := by
  have hcoup : TauCeti.IsCoupling π μ ν := hπ.isCoupling
  have hmass : μ univ = ν univ := by
    rw [← hcoup.measure_prod_univ MeasurableSet.univ, univ_prod_univ,
      ← univ_prod_univ, hcoup.measure_univ_prod MeasurableSet.univ]
  have hcost : 2 * ∫⁻ z, discreteTransportCost z ∂π = etvDist μ ν := by
    rw [lintegral_discreteTransportCost_eq]
    exact (isMaximalCoupling_iff_two_mul_compl_diagonal_eq_etvDist hcoup).1 hπ
  refine ⟨hcost, hcoup, ?_⟩
  have hmul :
      2 * ∫⁻ z, discreteTransportCost z ∂π =
        2 * TauCeti.transportCost discreteTransportCost μ ν := by
    rw [hcost, two_mul_transportCost_discrete_eq_etvDist hmass]
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hmul

/-- **Maximal couplings as discrete Kantorovich minimizers**: for finite measures of equal total
mass on a space with measurable diagonal, a measure `π` is a Kantorovich optimal coupling for
`discreteTransportCost` if and only if it is a maximal coupling in the sense of
`ProbabilityTheory.IsMaximalCoupling`. -/
theorem isOptimalCoupling_discreteCost_iff_isMaximalCoupling {π : Measure (X × X)}
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    TauCeti.IsOptimalCoupling discreteTransportCost π μ ν ↔
      IsMaximalCoupling π μ ν := by
  refine ⟨fun hopt ↦ ?_, fun hmax ↦ (maximalCoupling_attains_tv_cost hmax).2⟩
  rw [isMaximalCoupling_iff_two_mul_compl_diagonal_eq_etvDist hopt.toIsCoupling,
    ← lintegral_discreteTransportCost_eq, hopt.lintegral_eq,
    two_mul_transportCost_discrete_eq_etvDist hmass]

/-- Dobrushin's canonical maximal coupling plan is an optimal coupling for
`discreteTransportCost`. -/
theorem dobrushinCoupling_isOptimal_discreteCost {μ ν : Measure X} [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) :
    TauCeti.IsOptimalCoupling discreteTransportCost (dobrushinCoupling μ ν) μ ν :=
  (maximalCoupling_attains_tv_cost (isMaximalCoupling_dobrushinCoupling hmass)).2

end MaximalCouplingTV

section MetricBridges

/-- On a space whose extended pseudometric takes value `1` on distinct points, `edist` coincides
with `discreteTransportCost`. -/
theorem edist_eq_discreteTransportCost_of_discrete {X : Type*} [PseudoEMetricSpace X]
    (hdisc : ∀ x y : X, x ≠ y → edist x y = 1) :
    (fun z : X × X ↦ edist z.1 z.2) = discreteTransportCost := by
  ext ⟨x, y⟩
  by_cases h : x = y
  · subst h; simp
  · rw [hdisc x y h, discreteTransportCost_of_ne h]

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [MeasurableEq X]

/-- On a space with measurable diagonal and discrete `0`--`1` extended distance, `edist` is jointly
measurable. -/
theorem measurable_edist_of_discrete (hdisc : ∀ x y : X, x ≠ y → edist x y = 1) :
    Measurable fun z : X × X ↦ edist z.1 z.2 := by
  rw [edist_eq_discreteTransportCost_of_discrete hdisc]
  exact measurable_discreteTransportCost

/-- **Discrete-metric `W_1`--total-variation identity (`ℝ≥0∞`)**: when distinct points sit at
extended distance `1`, twice the `1`-Wasserstein distance equals `etvDist μ ν`. -/
theorem two_mul_wassersteinEDist_one_eq_etvDist_of_discrete
    (hdisc : ∀ x y : X, x ≠ y → edist x y = 1)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    2 * TauCeti.wassersteinEDist 1 μ ν = etvDist μ ν := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost (measurable_edist_of_discrete hdisc),
    edist_eq_discreteTransportCost_of_discrete hdisc]
  exact two_mul_transportCost_discrete_eq_etvDist hmass

/-- **Discrete-metric `W_1`--total-variation identity (`ℝ`)**: when distinct points sit at extended
distance `1`, twice the real `1`-Wasserstein distance equals `tvDist μ ν`. -/
theorem two_mul_toReal_wassersteinEDist_one_eq_tvDist_of_discrete
    (hdisc : ∀ x y : X, x ≠ y → edist x y = 1)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    2 * (TauCeti.wassersteinEDist 1 μ ν).toReal = tvDist μ ν := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost (measurable_edist_of_discrete hdisc),
    edist_eq_discreteTransportCost_of_discrete hdisc]
  exact two_mul_toReal_transportCost_discrete_eq_tvDist hmass

/-- On a discrete `0`--`1` metric space with measurable diagonal, Kantorovich optimality for `edist`
coincides with `ProbabilityTheory.IsMaximalCoupling`. -/
theorem isOptimalCoupling_edist_iff_isMaximalCoupling_of_discrete
    (hdisc : ∀ x y : X, x ≠ y → edist x y = 1)
    {π : Measure (X × X)} {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν ↔
      IsMaximalCoupling π μ ν := by
  rw [edist_eq_discreteTransportCost_of_discrete hdisc]
  exact isOptimalCoupling_discreteCost_iff_isMaximalCoupling hmass

/-- **Discrete-metric `W_p`--total-variation identity**: for every finite nonzero exponent
`0 < p < ∞`, twice `W_p(μ, ν) ^ p` equals `etvDist μ ν`. -/
theorem two_mul_wassersteinEDist_rpow_eq_etvDist_of_discrete
    (hdisc : ∀ x y : X, x ≠ y → edist x y = 1)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    2 * TauCeti.wassersteinEDist p μ ν ^ p.toReal = etvDist μ ν := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [TauCeti.wassersteinEDist_rpow_eq_transportCost (measurable_edist_of_discrete hdisc) hp0 hp]
  have hcost : (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) = discreteTransportCost := by
    ext ⟨x, y⟩
    by_cases h : x = y
    · subst h
      simp [ENNReal.zero_rpow_of_pos hr]
    · rw [hdisc x y h, ENNReal.one_rpow, discreteTransportCost_of_ne h]
  rw [hcost]
  exact two_mul_transportCost_discrete_eq_etvDist hmass

/-- **Bounded-metric `W_1` upper bound (`ℝ≥0∞`)**: if `edist x y ≤ D` for all `x, y : X` and
`edist` is jointly measurable, then `2 * W_1(μ, ν) ≤ D * etvDist μ ν` for finite equal-mass
measures. -/
theorem two_mul_wassersteinEDist_one_le_mul_etvDist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    2 * TauCeti.wassersteinEDist 1 μ ν ≤ D * etvDist μ ν := by
  have hpt : ∀ z : X × X, edist z.1 z.2 ≤ D * discreteTransportCost z := by
    intro ⟨x, y⟩
    by_cases h : x = y
    · subst h; simp
    · rw [discreteTransportCost_of_ne h, mul_one]
      exact hD x y
  calc
    2 * TauCeti.wassersteinEDist 1 μ ν
        = 2 * TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2) μ ν := by
          rw [TauCeti.wassersteinEDist_one_eq_transportCost hd]
    _ ≤ 2 * ∫⁻ z, edist z.1 z.2 ∂(dobrushinCoupling μ ν) := by
          gcongr
          exact TauCeti.transportCost_le_lintegral (isCoupling_dobrushinCoupling hmass) _
    _ ≤ 2 * ∫⁻ z, D * discreteTransportCost z ∂(dobrushinCoupling μ ν) := by
          gcongr with z
          exact hpt z
    _ = 2 * (D * ∫⁻ z, discreteTransportCost z ∂(dobrushinCoupling μ ν)) := by
          rw [lintegral_const_mul D measurable_discreteTransportCost]
    _ = D * (2 * ∫⁻ z, discreteTransportCost z ∂(dobrushinCoupling μ ν)) := by
          ring
    _ = D * etvDist μ ν := by
          rw [(maximalCoupling_attains_tv_cost (isMaximalCoupling_dobrushinCoupling hmass)).1]

/-- **Bounded-metric `W_1` upper bound (`ℝ`)**: if `edist x y ≤ ENNReal.ofReal D` with `0 ≤ D`,
then `(W_1(μ, ν)).toReal ≤ (D / 2) * tvDist μ ν` for finite equal-mass measures. -/
theorem toReal_wassersteinEDist_one_le_half_mul_tvDist
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x y : X, edist x y ≤ ENNReal.ofReal D)
    {μ ν : Measure X} [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ (D / 2) * tvDist μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  have hbound := two_mul_wassersteinEDist_one_le_mul_etvDist hd hD hmass
  have hrhs_ne_top : ENNReal.ofReal D * etvDist μ ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (etvDist_ne_top μ ν)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hD0, ← ofReal_tvDist, ENNReal.toReal_ofReal tvDist_nonneg] at hreal
  linarith

/-- **Uniformly-separated `W_1` lower bound (`ℝ≥0∞`)**: if distinct points satisfy
`r ≤ edist x y` and `edist` is jointly measurable, then `r * etvDist μ ν ≤ 2 * W_1(μ, ν)` for any
finite measure `μ` and measure `ν`. -/
theorem mul_etvDist_le_two_mul_wassersteinEDist_one
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {r : ℝ≥0∞} (hr : ∀ x y : X, x ≠ y → r ≤ edist x y)
    {μ ν : Measure X} [IsFiniteMeasure μ] :
    r * etvDist μ ν ≤ 2 * TauCeti.wassersteinEDist 1 μ ν := by
  have hpt : ∀ z : X × X, r * discreteTransportCost z ≤ edist z.1 z.2 := by
    intro ⟨x, y⟩
    by_cases h : x = y
    · subst h; simp
    · rw [discreteTransportCost_of_ne h, mul_one]
      exact hr x y h
  rw [TauCeti.wassersteinEDist_one_eq_transportCost hd,
    ← TauCeti.transportCost_const_mul two_ne_zero ENNReal.ofNat_ne_top]
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  calc
    r * etvDist μ ν
        ≤ r * (2 * π (diagonal X)ᶜ) := by
          gcongr
          exact etvDist_le_two_mul_measure_compl_diagonal hπ
    _ = 2 * (r * ∫⁻ z, discreteTransportCost z ∂π) := by
          rw [lintegral_discreteTransportCost_eq]
          ring
    _ = 2 * ∫⁻ z, r * discreteTransportCost z ∂π := by
          rw [lintegral_const_mul r measurable_discreteTransportCost]
    _ ≤ 2 * ∫⁻ z, edist z.1 z.2 ∂π := by
          gcongr with z
          exact hpt z
    _ = ∫⁻ z, 2 * edist z.1 z.2 ∂π :=
          (lintegral_const_mul 2 hd).symm

/-- **Uniformly-separated `W_1` lower bound (`ℝ`)**: if `0 < r` and distinct points satisfy
`ENNReal.ofReal r ≤ edist x y`, then whenever `W_1(μ, ν) ≠ ⊤`,
`tvDist μ ν ≤ (2 / r) * (W_1(μ, ν)).toReal`. -/
theorem tvDist_le_two_div_mul_toReal_wassersteinEDist_one
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {r : ℝ} (hr0 : 0 < r) (hr : ∀ x y : X, x ≠ y → ENNReal.ofReal r ≤ edist x y)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    tvDist μ ν ≤ (2 / r) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hbound := mul_etvDist_le_two_mul_wassersteinEDist_one hd hr (μ := μ) (ν := ν)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0.le, ← ofReal_tvDist,
    ENNReal.toReal_ofReal tvDist_nonneg, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
  linarith

end MetricBridges

/-! ### Section 2: One-Dimensional Monotone Couplings and `L^1` CDF Transport -/

section MonotoneCouplingWasserstein

/-- Lift a monotone coupling `ProbabilityTheory.IsMonotoneCoupling π μ.toMeasure ν.toMeasure` on
any preordered measurable space to a bundled `TauCeti.Coupling μ ν`. -/
noncomputable def monotoneCouplingToCoupling {E : Type*} [MeasurableSpace E] [Preorder E]
    {μ ν : ProbabilityMeasure E} {π : Measure (E × E)}
    (hπ : IsMonotoneCoupling π μ.toMeasure ν.toMeasure) :
    TauCeti.Coupling μ ν :=
  ⟨⟨π, hπ.isCoupling.isProbabilityMeasure⟩, hπ.isCoupling⟩

/-- The underlying raw measure of `monotoneCouplingToCoupling hπ` is `π`. -/
@[simp]
theorem monotoneCouplingToCoupling_toMeasure {E : Type*} [MeasurableSpace E] [Preorder E]
    {μ ν : ProbabilityMeasure E} {π : Measure (E × E)}
    (hπ : IsMonotoneCoupling π μ.toMeasure ν.toMeasure) :
    (monotoneCouplingToCoupling hπ).1.toMeasure = π := by
  rw [monotoneCouplingToCoupling]
  rfl

/-- The bundled coupling `monotoneCouplingToCoupling hπ` preserves almost-everywhere coordinate
monotonicity. -/
theorem monotoneCouplingToCoupling_ae_le {E : Type*} [MeasurableSpace E] [Preorder E]
    {μ ν : ProbabilityMeasure E} {π : Measure (E × E)}
    (hπ : IsMonotoneCoupling π μ.toMeasure ν.toMeasure) :
    ∀ᵐ z ∂(monotoneCouplingToCoupling hπ).1.toMeasure, z.1 ≤ z.2 := by
  rw [monotoneCouplingToCoupling_toMeasure]
  exact hπ.ae_le

/-- **Layer-cake CDF identity for 1D monotone couplings**: under any monotone coupling `π` of
probability measures `μ` and `ν` on `ℝ`, the expected displacement `∫⁻ z, edist z.1 z.2 ∂π` equals
the Lebesgue integral of `ENNReal.ofReal (cdf μ s - cdf ν s)`. -/
theorem lintegral_edist_eq_lintegral_cdf_sub_of_isMonotoneCoupling
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)} (hπ : IsMonotoneCoupling π μ ν) :
    ∫⁻ z, edist z.1 z.2 ∂π =
      ∫⁻ s : ℝ, ENNReal.ofReal (cdf μ s - cdf ν s) := by
  have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hed : ∫⁻ z, edist z.1 z.2 ∂π = ∫⁻ z, ENNReal.ofReal (z.2 - z.1) ∂π := by
    refine lintegral_congr_ae ?_
    filter_upwards [hπ.ae_le] with z hz
    rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz)]
  rw [hed, TauCeti.lintegral_ofReal_sub_eq_lintegral_measure π
    measurable_fst.aemeasurable measurable_snd.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  let A : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ≤ s}
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 ≤ s}
  have hA_eq : A = Iic s ×ˢ univ := by ext z; simp [A]
  have hB_eq : B = univ ×ˢ Iic s := by ext z; simp [B]
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact MeasurableSet.univ.prod measurableSet_Iic
  have hdiff_eq : {z : ℝ × ℝ | z.1 ≤ s ∧ s < z.2} = A \ B := by
    ext z
    simp [A, B, not_le]
  have hinter_ae : (A ∩ B : Set (ℝ × ℝ)) =ᵐ[π] B := by
    filter_upwards [hπ.ae_le] with z hz
    simp only [mem_inter_iff, A, B, mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz.trans h, h⟩⟩
  have hsum : π (A \ B) + π B = π A := by
    rw [add_comm, ← measure_congr hinter_ae]
    exact measure_inter_add_sdiff A hB_meas
  have hπA : π A = μ (Iic s) := by
    rw [hA_eq, hπ.isCoupling.measure_prod_univ measurableSet_Iic]
  have hπB : π B = ν (Iic s) := by
    rw [hB_eq, hπ.isCoupling.measure_univ_prod measurableSet_Iic]
  have hsub : π (A \ B) = μ (Iic s) - ν (Iic s) := by
    rw [← hπA, ← hπB]
    exact ENNReal.eq_sub_of_add_eq (measure_ne_top π B) hsum
  rw [hdiff_eq, hsub, ENNReal.ofReal_sub _ (cdf_nonneg ν s),
    cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top μ (Iic s)),
    ENNReal.ofReal_toReal (measure_ne_top ν (Iic s))]

/-- **Optimality of 1D monotone couplings for `W_1`**: every monotone coupling `π` of probability
measures `μ` and `ν` on `ℝ` achieves exact transport cost `W_1(μ, ν)`, which coincides with the
`L^1` distance between their cumulative distribution functions, and is therefore Kantorovich
optimal for `edist`. -/
theorem monotoneCoupling_wassersteinOne_cdf_eq
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (ℝ × ℝ)} (hπ : IsMonotoneCoupling π μ ν) :
    ∫⁻ z, edist z.1 z.2 ∂π = TauCeti.wassersteinEDist 1 μ ν ∧
      TauCeti.wassersteinEDist 1 μ ν =
        ∫⁻ s : ℝ, ‖cdf μ s - cdf ν s‖ₑ ∧
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2) π μ ν := by
  have hW : TauCeti.wassersteinEDist 1 μ ν = ∫⁻ s : ℝ, ‖cdf μ s - cdf ν s‖ₑ :=
    TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν
  have hcdf : ∀ s : ℝ, cdf ν s ≤ cdf μ s :=
    (isStochasticallyDominated_iff_cdf_le μ ν).1 hπ.isStochasticallyDominated
  have hlint : ∫⁻ z, edist z.1 z.2 ∂π = TauCeti.wassersteinEDist 1 μ ν := by
    rw [lintegral_edist_eq_lintegral_cdf_sub_of_isMonotoneCoupling hπ, hW]
    refine lintegral_congr fun s ↦ ?_
    rw [Real.eNorm_eq_ofReal (sub_nonneg.mpr (hcdf s))]
  refine ⟨hlint, hW, hπ.isCoupling, ?_⟩
  rw [hlint, TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]

/-- Under first-order stochastic dominance on `ℝ`, the `1`-Wasserstein distance equals the signed
area between the cumulative distribution functions `∫⁻ s, ENNReal.ofReal (cdf μ s - cdf ν s)`. -/
theorem isStochasticallyDominated_wassersteinEDist_one_eq_lintegral_ofReal_cdf_sub
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : IsStochasticallyDominated μ ν) :
    TauCeti.wassersteinEDist 1 μ ν =
      ∫⁻ s : ℝ, ENNReal.ofReal (cdf μ s - cdf ν s) := by
  obtain ⟨π, hπ⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μ ν).2 hdom
  rw [← (monotoneCoupling_wassersteinOne_cdf_eq hπ).1,
    lintegral_edist_eq_lintegral_cdf_sub_of_isMonotoneCoupling hπ]

/-- **Mean-difference formula for `W_1` under stochastic dominance (`ℝ≥0∞`)**: if `μ` is
stochastically dominated by `ν` on `ℝ` and both have finite first moments, then
`W_1(μ, ν) = ENNReal.ofReal ((∫ y, y ∂ν) - (∫ x, x ∂μ))`. -/
theorem wassersteinEDist_one_eq_ofReal_mean_sub_of_isStochasticallyDominated
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : IsStochasticallyDominated μ ν)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    TauCeti.wassersteinEDist 1 μ ν = ENNReal.ofReal ((∫ y, y ∂ν) - (∫ x, x ∂μ)) := by
  obtain ⟨π, hπ⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μ ν).2 hdom
  have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hint_μ : Integrable (fun x : ℝ ↦ x) μ := memLp_one_iff_integrable.1 hμ.memLp_id
  have hint_ν : Integrable (fun y : ℝ ↦ y) ν := memLp_one_iff_integrable.1 hν.memLp_id
  have hint_fst : Integrable (fun z : ℝ × ℝ ↦ z.1) π :=
    hπ.isCoupling.measurePreserving_fst.integrable_comp_of_integrable hint_μ
  have hint_snd : Integrable (fun z : ℝ × ℝ ↦ z.2) π :=
    hπ.isCoupling.measurePreserving_snd.integrable_comp_of_integrable hint_ν
  have hint_sub : Integrable (fun z : ℝ × ℝ ↦ z.2 - z.1) π := hint_snd.sub hint_fst
  have hnonneg : 0 ≤ᵐ[π] fun z : ℝ × ℝ ↦ z.2 - z.1 := by
    filter_upwards [hπ.ae_le] with z hz using sub_nonneg.mpr hz
  have hed : ∫⁻ z, edist z.1 z.2 ∂π = ∫⁻ z, ENNReal.ofReal (z.2 - z.1) ∂π := by
    refine lintegral_congr_ae ?_
    filter_upwards [hπ.ae_le] with z hz
    rw [edist_dist, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz)]
  have hfst_int : ∫ z : ℝ × ℝ, z.1 ∂π = ∫ x : ℝ, x ∂μ :=
    hπ.isCoupling.integral_comp_fst hint_μ.aestronglyMeasurable
  have hsnd_int : ∫ z : ℝ × ℝ, z.2 ∂π = ∫ y : ℝ, y ∂ν :=
    hπ.isCoupling.integral_comp_snd hint_ν.aestronglyMeasurable
  rw [← (monotoneCoupling_wassersteinOne_cdf_eq hπ).1, hed,
    ← ofReal_integral_eq_lintegral_ofReal hint_sub hnonneg,
    integral_sub hint_snd hint_fst, hsnd_int, hfst_int]

/-- **Mean-difference formula for `W_1` under stochastic dominance (`ℝ`)**: if `μ` is stochastically
dominated by `ν` on `ℝ` and both have finite first moments, then
`(W_1(μ, ν)).toReal = (∫ y, y ∂ν) - (∫ x, x ∂μ)`. -/
theorem toReal_wassersteinEDist_one_eq_mean_sub_of_isStochasticallyDominated
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : IsStochasticallyDominated μ ν)
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal = (∫ y, y ∂ν) - (∫ x, x ∂μ) := by
  have hint_μ : Integrable (fun x : ℝ ↦ x) μ := memLp_one_iff_integrable.1 hμ.memLp_id
  have hint_ν : Integrable (fun y : ℝ ↦ y) ν := memLp_one_iff_integrable.1 hν.memLp_id
  have hle : ∫ x, x ∂μ ≤ ∫ y, y ∂ν :=
    hdom.integral_le_of_monotone monotone_id measurable_id hint_μ hint_ν
  rw [wassersteinEDist_one_eq_ofReal_mean_sub_of_isStochasticallyDominated hdom hμ hν,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

end MonotoneCouplingWasserstein

/-! ### Section 3: One-Step and Iterated Wasserstein Contraction from Doeblin Minorization -/

section DoeblinWassersteinContraction

private lemma le_of_two_mul_le_mul_etvDist {Z : Type*} [MeasurableSpace Z]
    {a b : ℝ≥0∞} {μ μ' : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (h : 2 * a ≤ b * etvDist μ μ') : a ≤ b := by
  have hetv : etvDist μ μ' ≤ 2 := by
    calc
      etvDist μ μ' ≤ μ univ + μ' univ := etvDist_le_add
      _ = 2 := by simp [one_add_one_eq_two]
  have h2 : 2 * a ≤ 2 * b := by
    calc
      2 * a ≤ b * etvDist μ μ' := h
      _ ≤ b * 2 := by gcongr
      _ = 2 * b := mul_comm b 2
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

section OneStep

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [PseudoEMetricSpace Y] [MeasurableEq Y]

/-- **Dobrushin-coefficient `W_1` contraction bound**: for a Markov kernel `κ` into a bounded
extended pseudometric space with measurable `edist` bounded by `D`,
`2 * W_1(κ ∘ₘ μ, κ ∘ₘ μ') ≤ D * ennrealDobrushinCoeff κ * etvDist μ μ'`. -/
theorem two_mul_wassersteinEDist_one_comp_le_dobrushinCoeff
    (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D)
    (κ : Kernel X Y) [IsMarkovKernel κ]
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    2 * TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ μ') ≤
      D * ennrealDobrushinCoeff κ * etvDist μ μ' := by
  calc
    2 * TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ μ')
        ≤ D * etvDist (κ ∘ₘ μ) (κ ∘ₘ μ') :=
          two_mul_wassersteinEDist_one_le_mul_etvDist hd hD (by simp)
    _ ≤ D * (ennrealDobrushinCoeff κ * etvDist μ μ') := by
          gcongr
          exact etvDist_comp_le_mul_ennrealDobrushinCoeff κ (by simp)
    _ = D * ennrealDobrushinCoeff κ * etvDist μ μ' := by ring

/-- **One-step Doeblin--Wasserstein contraction**: if a Markov kernel `κ` satisfies global Doeblin
minorization `IsDoeblinMinorized κ ε ν` into a bounded space (`edist ≤ D`), then
`2 * W_1(κ ∘ₘ μ, κ ∘ₘ μ') ≤ D * ENNReal.ofReal (1 - ε) * etvDist μ μ'` and
`W_1(κ ∘ₘ μ, κ ∘ₘ μ') ≤ D * ENNReal.ofReal (1 - ε)`. -/
theorem doeblinMinorization_wasserstein_contraction
    (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : Y, edist x y ≤ D)
    {κ : Kernel X Y} [IsMarkovKernel κ]
    {ε : ℝ} {ν : Measure Y} (hκ : IsDoeblinMinorized κ ε ν)
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    2 * TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ μ') ≤
        D * ENNReal.ofReal (1 - ε) * etvDist μ μ' ∧
      TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ μ') ≤ D * ENNReal.ofReal (1 - ε) := by
  have h1 : 2 * TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ μ') ≤
      D * ENNReal.ofReal (1 - ε) * etvDist μ μ' := by
    calc
      2 * TauCeti.wassersteinEDist 1 (κ ∘ₘ μ) (κ ∘ₘ μ')
          ≤ D * ennrealDobrushinCoeff κ * etvDist μ μ' :=
            two_mul_wassersteinEDist_one_comp_le_dobrushinCoeff hd hD κ
      _ ≤ D * ENNReal.ofReal (1 - ε) * etvDist μ μ' := by
            gcongr
            exact hκ.ennrealDobrushinCoeff_le
  exact ⟨h1, le_of_two_mul_le_mul_etvDist h1⟩

end OneStep

section Iterated

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [MeasurableEq X]

/-- **Iterated `n`-step Doeblin--Wasserstein contraction**: under global Doeblin minorization
`IsDoeblinMinorized κ ε ν` on a bounded space (`edist ≤ D`), the `n`-step distributions contract
geometrically at rate `ENNReal.ofReal (1 - ε) ^ n` in `W_1`. -/
theorem doeblinMinorization_wasserstein_pow_contraction
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {ε : ℝ} {ν : Measure X} (hκ : IsDoeblinMinorized κ ε ν)
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) :
    2 * TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
        D * ENNReal.ofReal (1 - ε) ^ n * etvDist μ μ' ∧
      TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
        D * ENNReal.ofReal (1 - ε) ^ n := by
  have h1 : 2 * TauCeti.wassersteinEDist 1
      ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
      D * ENNReal.ofReal (1 - ε) ^ n * etvDist μ μ' := by
    calc
      2 * TauCeti.wassersteinEDist 1
          ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ')
          ≤ D * etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') :=
            two_mul_wassersteinEDist_one_le_mul_etvDist hd hD (by simp)
      _ ≤ D * (ENNReal.ofReal (1 - ε) ^ n * etvDist μ μ') := by
            gcongr
            exact hκ.etvDist_pow_comp_le_mul n
      _ = D * ENNReal.ofReal (1 - ε) ^ n * etvDist μ μ' := by ring
  exact ⟨h1, le_of_two_mul_le_mul_etvDist h1⟩

/-- **Pure `W_1`-to-`W_1` Doeblin contraction on discrete metric spaces**: when distinct points sit
at extended distance `1`, global Doeblin minorization yields exact geometric `W_1` contraction
`W_1((κ ^ n) ∘ₘ μ, (κ ^ n) ∘ₘ μ') ≤ ENNReal.ofReal (1 - ε) ^ n * W_1(μ, μ')`. -/
theorem doeblinMinorization_wasserstein_pow_contraction_of_discrete
    (hdisc : ∀ x y : X, x ≠ y → edist x y = 1)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {ε : ℝ} {ν : Measure X} (hκ : IsDoeblinMinorized κ ε ν)
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) :
    TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
      ENNReal.ofReal (1 - ε) ^ n * TauCeti.wassersteinEDist 1 μ μ' := by
  have hmul : 2 * TauCeti.wassersteinEDist 1
      ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
      2 * (ENNReal.ofReal (1 - ε) ^ n * TauCeti.wassersteinEDist 1 μ μ') := by
    calc
      2 * TauCeti.wassersteinEDist 1
          ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ')
          = etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') :=
            two_mul_wassersteinEDist_one_eq_etvDist_of_discrete hdisc (by simp)
      _ ≤ ENNReal.ofReal (1 - ε) ^ n * etvDist μ μ' := hκ.etvDist_pow_comp_le_mul n
      _ = ENNReal.ofReal (1 - ε) ^ n * (2 * TauCeti.wassersteinEDist 1 μ μ') := by
            rw [two_mul_wassersteinEDist_one_eq_etvDist_of_discrete hdisc (by simp)]
      _ = 2 * (ENNReal.ofReal (1 - ε) ^ n * TauCeti.wassersteinEDist 1 μ μ') := by ring
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 hmul

/-- **Geometric `W_1` mixing toward an invariant law**: if `π` is invariant for a globally
Doeblin-minorized Markov kernel `κ` on a bounded space (`edist ≤ D`), then
`2 * W_1((κ ^ n) ∘ₘ μ, π) ≤ D * ENNReal.ofReal (1 - ε) ^ n * etvDist μ π` and
`W_1((κ ^ n) ∘ₘ μ, π) ≤ D * ENNReal.ofReal (1 - ε) ^ n`. -/
theorem doeblinMinorization_wasserstein_pow_invariant_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {ε : ℝ} {ν : Measure X} (hκ : IsDoeblinMinorized κ ε ν)
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (n : ℕ) :
    2 * TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) π ≤
        D * ENNReal.ofReal (1 - ε) ^ n * etvDist μ π ∧
      TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) π ≤
        D * ENNReal.ofReal (1 - ε) ^ n := by
  have hpow_inv : (κ ^ n : Kernel X X) ∘ₘ π = π := hπ.pow_comp n
  simpa only [hpow_inv] using
    doeblinMinorization_wasserstein_pow_contraction hd hD hκ (μ := μ) (μ' := π) n

/-- **Convergence to the invariant law in `W_1` (`ℝ≥0∞`)**: if `κ` is globally Doeblin minorized
with `0 < ε`, `π` is invariant for `κ`, and `edist` is uniformly bounded by a finite `D ≠ ⊤`, then
`W_1((κ ^ n) ∘ₘ μ, π) → 0` as `n → ∞`. -/
theorem doeblinMinorization_tendsto_wasserstein_invariant
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D) (hD_top : D ≠ ⊤)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {ε : ℝ} {ν : Measure X} (hκ : IsDoeblinMinorized κ ε ν) (hε : 0 < ε)
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    Tendsto
      (fun n : ℕ ↦ TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) π)
      atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun n : ℕ ↦ D * etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) π)
      atTop (𝓝 0) := by
    have h0 := ENNReal.Tendsto.const_mul
      (hκ.tendsto_etvDist_pow_comp_invariant hε (μ := μ) hπ) (Or.inr hD_top)
    simpa only [mul_zero] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ zero_le) fun n ↦ ?_
  calc
    TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) π
        = 1 * TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) π :=
          (one_mul _).symm
    _ ≤ 2 * TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) π := by
          gcongr
          exact one_le_two
    _ ≤ D * etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) π :=
          two_mul_wassersteinEDist_one_le_mul_etvDist hd hD (by simp)

/-- **Convergence to the invariant law in real `W_1` (`ℝ`)**: under the hypotheses of
`doeblinMinorization_tendsto_wasserstein_invariant`,
`(W_1((κ ^ n) ∘ₘ μ, π)).toReal → 0` as `n → ∞`. -/
theorem doeblinMinorization_tendsto_toReal_wasserstein_invariant
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D) (hD_top : D ≠ ⊤)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {ε : ℝ} {ν : Measure X} (hκ : IsDoeblinMinorized κ ε ν) (hε : 0 < ε)
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    Tendsto
      (fun n : ℕ ↦ (TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ μ) π).toReal)
      atTop (𝓝 0) := by
  have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (doeblinMinorization_tendsto_wasserstein_invariant hd hD hD_top hκ hε (μ := μ) hπ)
  simpa only [Function.comp_def, ENNReal.toReal_zero] using h

/-- **Kantorovich--Rubinstein Lipschitz-observable contraction under Doeblin minorization**: for
any `1`-Lipschitz real observable `f` integrable under the `n`-step laws `(κ ^ n) ∘ₘ μ` and
`(κ ^ n) ∘ₘ μ'`, their expectation discrepancy decays geometrically at rate
`D * ENNReal.ofReal (1 - ε) ^ n`. -/
theorem doeblinMinorization_lipschitz_integral_pow_le
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D)
    {κ : Kernel X X} [IsMarkovKernel κ]
    {ε : ℝ} {ν : Measure X} (hκ : IsDoeblinMinorized κ ε ν)
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ)
    {f : X → ℝ} (hf : LipschitzWith 1 f)
    (hμ : Integrable f ((κ ^ n : Kernel X X) ∘ₘ μ))
    (hμ' : Integrable f ((κ ^ n : Kernel X X) ∘ₘ μ')) :
    ENNReal.ofReal
        |∫ x, f x ∂((κ ^ n : Kernel X X) ∘ₘ μ) -
          ∫ x, f x ∂((κ ^ n : Kernel X X) ∘ₘ μ')| ≤
      D * ENNReal.ofReal (1 - ε) ^ n := by
  rcases le_total
      (∫ x, f x ∂((κ ^ n : Kernel X X) ∘ₘ μ'))
      (∫ x, f x ∂((κ ^ n : Kernel X X) ∘ₘ μ)) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hμ hμ').trans
      (doeblinMinorization_wasserstein_pow_contraction hd hD hκ (μ := μ) (μ' := μ') n).2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hμ' hμ).trans
      (doeblinMinorization_wasserstein_pow_contraction hd hD hκ (μ := μ') (μ' := μ) n).2

end Iterated

end DoeblinWassersteinContraction

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem bool_maximalCoupling_doeblin_wasserstein_witness
    (m : PseudoEMetricSpace Bool)
    (hdisc : ∀ x y : Bool, x ≠ y → @edist Bool m.toEDist x y = 1) :
    let _ : PseudoEMetricSpace Bool := m
    let μ : Measure Bool :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    let ν : Measure Bool := Measure.dirac true
    let κ : Kernel Bool Bool := resetMixtureKernel (1 / 2 : ℝ) ν
    (2 * ∫⁻ z, discreteTransportCost z ∂(dobrushinCoupling μ ν) = etvDist μ ν ∧
      ∫⁻ z, discreteTransportCost z ∂(dobrushinCoupling μ ν) = 2⁻¹ ∧
      TauCeti.IsOptimalCoupling discreteTransportCost (dobrushinCoupling μ ν) μ ν) ∧
    (∀ n : ℕ,
      TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel Bool Bool) ∘ₘ μ) ν ≤
        (2⁻¹ : ℝ≥0∞) ^ n * TauCeti.wassersteinEDist 1 μ ν ∧
      TauCeti.wassersteinEDist 1
        ((κ ^ n : Kernel Bool Bool) ∘ₘ Measure.dirac false) ν = (2⁻¹ : ℝ≥0∞) ^ n) := by
  intro _ μ ν κ
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hκ_markov : IsMarkovKernel κ :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) ν
  have hκ_doeb : IsDoeblinMinorized κ (1 / 2 : ℝ) ν :=
    isDoeblinMinorized_resetMixtureKernel (by norm_num) ν
  have hκ_inv : κ.Invariant ν :=
    invariant_resetMixtureKernel (by norm_num) (by norm_num) ν
  have hhalf : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = (2⁻¹ : ℝ≥0∞) := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  have hinv2_ne_top : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  have hetv_μν : etvDist μ ν = 1 := by
    rw [etvDist_comm, etvDist_dirac_left]
    have hμt : μ {true} = 2⁻¹ := by simp [μ]
    rw [hμt]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add hinv2_ne_top ENNReal.inv_two_add_inv_two.symm
    rw [hsub, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hmass_μν : μ univ = ν univ := by rw [measure_univ, measure_univ]
  have hmax := maximalCoupling_attains_tv_cost (isMaximalCoupling_dobrushinCoupling hmass_μν)
  have hcost_half : ∫⁻ z, discreteTransportCost z ∂(dobrushinCoupling μ ν) = 2⁻¹ := by
    have hmul : 2 * ∫⁻ z, discreteTransportCost z ∂(dobrushinCoupling μ ν) = 2 * (2⁻¹ : ℝ≥0∞) := by
      rw [hmax.1, hetv_μν, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hmul
  refine ⟨⟨hmax.1, hcost_half, hmax.2⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · have hpow_inv : (κ ^ n : Kernel Bool Bool) ∘ₘ ν = ν := hκ_inv.pow_comp n
    have hcon :=
      doeblinMinorization_wasserstein_pow_contraction_of_discrete hdisc hκ_doeb
        (μ := μ) (μ' := ν) n
    simpa only [hpow_inv, hhalf] using hcon
  · have hfalse_mass : ∀ m : ℕ,
        ((κ ^ m : Kernel Bool Bool) ∘ₘ Measure.dirac false) {false} = (2⁻¹ : ℝ≥0∞) ^ m := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, Kernel.one_def, Measure.id_comp]
        simp
      | succ m ih =>
        rw [show m + 1 = 1 + m by omega, Kernel.pow_add, pow_one,
          ← Measure.comp_assoc, resetMixtureKernel_comp]
        have huniv : ((κ ^ m : Kernel Bool Bool) ∘ₘ Measure.dirac false) univ = 1 := measure_univ
        rw [huniv, mul_one, hhalf]
        simp [ν, ih, pow_add]
    have hetv_n :
        etvDist ((κ ^ n : Kernel Bool Bool) ∘ₘ Measure.dirac false) ν = 2 * (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [etvDist_comm, etvDist_dirac_left]
      have hcompl : ({true} : Set Bool)ᶜ = {false} := by
        ext b; cases b <;> simp
      have hsub :
          (1 : ℝ≥0∞) - ((κ ^ n : Kernel Bool Bool) ∘ₘ Measure.dirac false) {true} =
            ((κ ^ n : Kernel Bool Bool) ∘ₘ Measure.dirac false) {false} := by
        have hadd := measure_add_measure_compl
          (μ := (κ ^ n : Kernel Bool Bool) ∘ₘ Measure.dirac false)
          (measurableSet_singleton true)
        rw [measure_univ, hcompl] at hadd
        exact ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) (by rw [add_comm]; exact hadd.symm)
      rw [hsub, hfalse_mass n]
    have hmass_n : ((κ ^ n : Kernel Bool Bool) ∘ₘ Measure.dirac false) univ = ν univ := by
      rw [measure_univ, measure_univ]
    have hW := two_mul_wassersteinEDist_one_eq_etvDist_of_discrete hdisc hmass_n
    rw [hetv_n] at hW
    exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hW

-- Unconditional non-vacuity witness on an explicit discrete `PseudoEMetricSpace Bool`.
example :
    ∃ m : PseudoEMetricSpace Bool,
      (∀ x y : Bool, x ≠ y → @edist Bool m.toEDist x y = 1) ∧
      let _ : PseudoEMetricSpace Bool := m
      let μ : Measure Bool :=
        (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
      let ν : Measure Bool := Measure.dirac true
      let κ : Kernel Bool Bool := resetMixtureKernel (1 / 2 : ℝ) ν
      ∫⁻ z, discreteTransportCost z ∂(dobrushinCoupling μ ν) = 2⁻¹ ∧
        ∀ n : ℕ,
          TauCeti.wassersteinEDist 1
            ((κ ^ n : Kernel Bool Bool) ∘ₘ Measure.dirac false) ν = (2⁻¹ : ℝ≥0∞) ^ n := by
  let m : PseudoEMetricSpace Bool :=
    { edist := fun x y ↦ if x = y then 0 else 1
      edist_self := fun x ↦ by simp
      edist_comm := fun x y ↦ by
        by_cases h : x = y
        · subst h; simp
        · simp [h, Ne.symm h]
      edist_triangle := fun x y z ↦ by
        by_cases hxy : x = y
        · subst hxy; simp
        · by_cases hyz : y = z
          · subst hyz; simp [hxy]
          · by_cases hxz : x = z
            · subst hxz; simp
            · simp [hxy, hyz, hxz] }
  have hdisc : ∀ x y : Bool, x ≠ y → @edist Bool m.toEDist x y = 1 := fun x y h ↦ by
    change (if x = y then (0 : ℝ≥0∞) else 1) = 1
    simp [h]
  have hw := bool_maximalCoupling_doeblin_wasserstein_witness m hdisc
  exact ⟨m, hdisc, hw.1.2.1, fun n ↦ (hw.2 n).2⟩

-- Concrete `ℝ` Dirac witness for 1D monotone-coupling `W_1` optimality.
example :
    let μ : Measure ℝ := Measure.dirac 0
    let ν : Measure ℝ := Measure.dirac 1
    let π : Measure (ℝ × ℝ) := Measure.dirac (0, 1)
    IsMonotoneCoupling π μ ν ∧
      ∫⁻ z, edist z.1 z.2 ∂π = 1 ∧
      TauCeti.wassersteinEDist 1 μ ν = 1 ∧
      ∫⁻ s : ℝ, ‖cdf μ s - cdf ν s‖ₑ = 1 ∧
      TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2) π μ ν := by
  intro μ ν π
  have hmono : IsMonotoneCoupling π μ ν :=
    isMonotoneCoupling_dirac_of_le (by norm_num : (0 : ℝ) ≤ 1)
  have hmain := monotoneCoupling_wassersteinOne_cdf_eq hmono
  have hW1 : TauCeti.wassersteinEDist 1 μ ν = 1 := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero (0 : ℝ) 1, edist_dist]
    norm_num
  exact ⟨hmono, hmain.1.trans hW1, hW1, hmain.2.1.symm.trans hW1, hmain.2.2⟩

end Witnesses

end PaperLib.ProbabilityTheory.Coupling.TransportInterop

end
