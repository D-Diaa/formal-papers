module

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import PaperLib.Topology.Order.Nachbin
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Maximal Order Couplings and Strassen's Theorem on Polish Preordered Spaces

On a preordered measurable space `(E, ≤)`, maximizing the in-order mass `π {z : E × E | z.1 ≤ z.2}`
over all couplings `π` of `μ` and `ν` is dual to minimizing the off-graph Kantorovich indicator cost
`ProbabilityTheory.orderOffGraphCost E` equal to `0` when `z.1 ≤ z.2` and `1` otherwise. When `E`
carries an order-closed topology (`OrderClosedTopology E`), the off-graph set `{z | ¬ z.1 ≤ z.2}` is
open in `E × E`, making `orderOffGraphCost E` lower semicontinuous.

This module develops the general measure-theoretic API of `orderOffGraphCost`, the `ℝ≥0∞`- and
`ℝ`-valued order-coupling suprema (`ennrealOrderCouplingSup`, `orderCouplingSup`), and maximal order
couplings (`IsMaximalOrderCoupling`); proves primal attainment and weak compactness of maximal order
couplings on Polish Borel spaces via `TauCeti.exists_isOptimalCoupling` and
`TauCeti.isCompact_setOfPred_isOptimalCoupling`; proves **Strassen's monotone coupling theorem** on
Polish Borel preordered spaces with `OrderClosedTopology E` by combining lower-semicontinuous
Kantorovich duality over bounded continuous potentials
(`TauCeti.isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous`), Polish
tightness (`MeasureTheory.isTightMeasureSet_singleton`), and Nachbin's compact upper-hull closure
lemma (`IsCompact.isClosed_upperClosure`); specializes the order-coupling supremum under the
equality order (`x ≤ y ↔ x = y`) to lattice overlap `(μ ⊓ ν) Set.univ` and `1 - tvDist μ ν / 2`;
and provides general Dirac formulas and asymmetric coupling examples on `ℝ`.

## Main declarations

* `ProbabilityTheory.orderOffGraphCost`, `ProbabilityTheory.lowerSemicontinuous_orderOffGraphCost`:
  the `{0, 1}`-valued off-graph indicator cost on `E × E` and its lower semicontinuity under
  `OrderClosedTopology E`.
* `ProbabilityTheory.ennrealOrderCouplingSup`, `ProbabilityTheory.orderCouplingSup`,
  `ProbabilityTheory.IsMaximalOrderCoupling`: the `ℝ≥0∞`- and `ℝ`-valued suprema of
  `π {z | z.1 ≤ z.2}` over couplings `π` of `μ` and `ν` and the predicate cutting out plans that
  attain this supremum.
* `ProbabilityTheory.ennrealOrderCouplingSup_eq_one_sub_transportCost`,
  `ProbabilityTheory.isMaximalOrderCoupling_iff_isOptimalCoupling`,
  `ProbabilityTheory.ennrealOrderCouplingSup_eq_iSup_coupling`: primal-cost complement identity,
  equivalence with `TauCeti.IsOptimalCoupling`, and bundled `TauCeti.Coupling` characterization.
* `ProbabilityTheory.exists_isMaximalOrderCoupling`,
  `ProbabilityTheory.isCompact_setOfPred_isMaximalOrderCoupling`: existence and weak compactness of
  maximal order couplings on Polish Borel spaces with `OrderClosedTopology E`.
* `ProbabilityTheory.IsStochasticallyDominated.transportCost_orderOffGraphCost_eq_zero`,
  `ProbabilityTheory.ennrealOrderCouplingSup_eq_one_iff_isStochasticallyDominated`,
  `ProbabilityTheory.orderCouplingSup_eq_one_iff_isStochasticallyDominated`,
  `ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish`:
  Strassen's monotone coupling theorem on Polish Borel preordered spaces with closed order.
* `ProbabilityTheory.ennrealOrderCouplingSup_eq_inf_univ`,
  `ProbabilityTheory.orderCouplingSup_eq_one_sub_tvDist_div_two`: equality-order specialization to
  measure-lattice overlap and total variation distance.
* `ProbabilityTheory.ennrealOrderCouplingSup_dirac_dirac`,
  `ProbabilityTheory.orderCouplingSup_dirac_dirac`,
  `ProbabilityTheory.orderCouplingSup_dirac_zero_one_real`,
  `ProbabilityTheory.orderCouplingSup_dirac_one_zero_real`,
  `ProbabilityTheory.orderCouplingSup_two_point_zero_two_one_three`,
  `ProbabilityTheory.orderCouplingSup_two_point_one_three_zero_two`: general Dirac formulas and
  concrete asymmetric coupling examples on `ℝ`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal Topology

namespace ProbabilityTheory

/-! ### Off-Graph Order Cost -/

section OrderOffGraphCost

/-- The **off-graph order cost** on `E × E`: the indicator of `{p : E × E | p.1 ≤ p.2}ᶜ` taking
value `0` on ordered pairs `z.1 ≤ z.2` and `1` when `¬ z.1 ≤ z.2`. -/
def orderOffGraphCost (E : Type*) [Preorder E] (z : E × E) : ℝ≥0∞ :=
  ({p : E × E | p.1 ≤ p.2}ᶜ).indicator (1 : E × E → ℝ≥0∞) z

/-- Definitional unfolding of `ProbabilityTheory.orderOffGraphCost`. -/
theorem orderOffGraphCost_def (E : Type*) [Preorder E] (z : E × E) :
    orderOffGraphCost E z = ({p : E × E | p.1 ≤ p.2}ᶜ).indicator (1 : E × E → ℝ≥0∞) z := by
  rfl

/-- `orderOffGraphCost E z` vanishes whenever `z.1 ≤ z.2`. -/
@[simp]
theorem orderOffGraphCost_of_le {E : Type*} [Preorder E] {z : E × E} (hz : z.1 ≤ z.2) :
    orderOffGraphCost E z = 0 :=
  indicator_of_notMem (notMem_compl_iff.2 hz) _

/-- `orderOffGraphCost E z` equals `1` whenever `¬ z.1 ≤ z.2`. -/
@[simp]
theorem orderOffGraphCost_of_not_le {E : Type*} [Preorder E] {z : E × E} (hz : ¬ z.1 ≤ z.2) :
    orderOffGraphCost E z = 1 :=
  indicator_of_mem hz _

/-- `orderOffGraphCost E` vanishes along the diagonal `(x, x)`. -/
theorem orderOffGraphCost_self (E : Type*) [Preorder E] (x : E) :
    orderOffGraphCost E (x, x) = 0 :=
  orderOffGraphCost_of_le le_rfl

/-- `orderOffGraphCost E` is bounded above by `1` everywhere on `E × E`. -/
theorem orderOffGraphCost_le_one (E : Type*) [Preorder E] (z : E × E) :
    orderOffGraphCost E z ≤ 1 := by
  by_cases hz : z.1 ≤ z.2 <;> simp [hz]

/-- When the order graph `{p : E × E | p.1 ≤ p.2}` is measurable in `E × E`, `orderOffGraphCost E`
is measurable. -/
theorem measurable_orderOffGraphCost {E : Type*} [MeasurableSpace E] [Preorder E]
    (h_meas : MeasurableSet {p : E × E | p.1 ≤ p.2}) :
    Measurable (orderOffGraphCost E) :=
  measurable_one.indicator h_meas.compl

/-- When `{p : E × E | p.1 ≤ p.2}` is measurable, the lower integral of `orderOffGraphCost E`
against any measure `π` on `E × E` equals the off-graph measure `π {z : E × E | z.1 ≤ z.2}ᶜ`. -/
theorem lintegral_orderOffGraphCost {E : Type*} [MeasurableSpace E] [Preorder E]
    (π : Measure (E × E)) (h_meas : MeasurableSet {p : E × E | p.1 ≤ p.2}) :
    ∫⁻ z, orderOffGraphCost E z ∂π = π {z : E × E | z.1 ≤ z.2}ᶜ :=
  lintegral_indicator_one h_meas.compl

/-- When `E` carries an order-closed topology (`OrderClosedTopology E`), the off-graph set
`{p : E × E | p.1 ≤ p.2}ᶜ` is open and hence `orderOffGraphCost E` is lower semicontinuous. -/
theorem lowerSemicontinuous_orderOffGraphCost (E : Type*) [TopologicalSpace E] [Preorder E]
    [OrderClosedTopology E] :
    LowerSemicontinuous (orderOffGraphCost E) :=
  isClosed_le_prod.isOpen_compl.lowerSemicontinuous_indicator zero_le

end OrderOffGraphCost

/-! ### Order-Coupling Suprema and Maximal Order Couplings -/

section OrderCouplingSup

variable {E : Type*} [MeasurableSpace E] [Preorder E]

/-- Extended-nonnegative **order-coupling supremum** of two measures `μ` and `ν` on a preordered
measurable space `E`: the supremum of `π {z : E × E | z.1 ≤ z.2}` over all couplings `π` of `μ` and
`ν` (equal to `0` when no coupling exists). -/
def ennrealOrderCouplingSup (μ ν : Measure E) : ℝ≥0∞ :=
  ⨆ (π : Measure (E × E)) (_ : IsCoupling π μ ν), π {z : E × E | z.1 ≤ z.2}

/-- Definitional unfolding of `ProbabilityTheory.ennrealOrderCouplingSup`. -/
theorem ennrealOrderCouplingSup_def (μ ν : Measure E) :
    ennrealOrderCouplingSup μ ν =
      ⨆ (π : Measure (E × E)) (_ : IsCoupling π μ ν), π {z : E × E | z.1 ≤ z.2} := by
  rfl

/-- Real-valued **order-coupling supremum** of `μ` and `ν`, defined as
`(ennrealOrderCouplingSup μ ν).toReal`. -/
def orderCouplingSup (μ ν : Measure E) : ℝ :=
  (ennrealOrderCouplingSup μ ν).toReal

/-- Definitional unfolding of `ProbabilityTheory.orderCouplingSup`. -/
theorem orderCouplingSup_def (μ ν : Measure E) :
    orderCouplingSup μ ν = (ennrealOrderCouplingSup μ ν).toReal := by
  rfl

/-- A measure `π` on `E × E` is a **maximal order coupling** of `μ` and `ν` if `π` couples `μ` and
`ν` and attains `ennrealOrderCouplingSup μ ν` on `{z : E × E | z.1 ≤ z.2}`. -/
def IsMaximalOrderCoupling (π : Measure (E × E)) (μ ν : Measure E) : Prop :=
  IsCoupling π μ ν ∧ π {z : E × E | z.1 ≤ z.2} = ennrealOrderCouplingSup μ ν

/-- Definitional unfolding of `ProbabilityTheory.IsMaximalOrderCoupling`. -/
theorem isMaximalOrderCoupling_def (π : Measure (E × E)) (μ ν : Measure E) :
    IsMaximalOrderCoupling π μ ν =
      (IsCoupling π μ ν ∧ π {z : E × E | z.1 ≤ z.2} = ennrealOrderCouplingSup μ ν) := by
  rfl

/-- Defining characterization of `ProbabilityTheory.IsMaximalOrderCoupling`. -/
theorem isMaximalOrderCoupling_iff {π : Measure (E × E)} {μ ν : Measure E} :
    IsMaximalOrderCoupling π μ ν ↔
      IsCoupling π μ ν ∧ π {z : E × E | z.1 ≤ z.2} = ennrealOrderCouplingSup μ ν := by
  rfl

/-- Every maximal order coupling of `μ` and `ν` is a coupling of `μ` and `ν`. -/
theorem IsMaximalOrderCoupling.isCoupling {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMaximalOrderCoupling π μ ν) : IsCoupling π μ ν :=
  h.1

/-- A maximal order coupling attains `ennrealOrderCouplingSup μ ν` on `{z : E × E | z.1 ≤ z.2}`. -/
theorem IsMaximalOrderCoupling.measure_le_eq {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMaximalOrderCoupling π μ ν) :
    π {z : E × E | z.1 ≤ z.2} = ennrealOrderCouplingSup μ ν :=
  h.2

/-- A maximal order coupling attains `orderCouplingSup μ ν` in real measure on
`{z : E × E | z.1 ≤ z.2}`. -/
theorem IsMaximalOrderCoupling.measureReal_le_eq {π : Measure (E × E)} {μ ν : Measure E}
    (h : IsMaximalOrderCoupling π μ ν) :
    π.real {z : E × E | z.1 ≤ z.2} = orderCouplingSup μ ν := by
  rw [measureReal_def, h.measure_le_eq, orderCouplingSup_def]

/-- Every coupling `π` of `μ` and `ν` assigns `ℝ≥0∞`-mass at most `ennrealOrderCouplingSup μ ν` to
`{z : E × E | z.1 ≤ z.2}`. -/
theorem measure_le_ennrealOrderCouplingSup {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsCoupling π μ ν) :
    π {z : E × E | z.1 ≤ z.2} ≤ ennrealOrderCouplingSup μ ν := by
  rw [ennrealOrderCouplingSup_def]
  exact le_iSup₂ (f := fun σ (_ : IsCoupling σ μ ν) ↦ σ {z : E × E | z.1 ≤ z.2}) π hπ

/-- Any common upper bound on `π {z : E × E | z.1 ≤ z.2}` across couplings `π` of `μ` and `ν`
bounds `ennrealOrderCouplingSup μ ν`. -/
theorem ennrealOrderCouplingSup_le {μ ν : Measure E} {a : ℝ≥0∞}
    (h : ∀ π, IsCoupling π μ ν → π {z : E × E | z.1 ≤ z.2} ≤ a) :
    ennrealOrderCouplingSup μ ν ≤ a := by
  rw [ennrealOrderCouplingSup_def]
  exact iSup₂_le h

/-- A plan `π` is a maximal order coupling of `μ` and `ν` if and only if it couples `μ` and `ν` and
maximizes `σ {z : E × E | z.1 ≤ z.2}` over all couplings `σ` of `μ` and `ν`. -/
theorem isMaximalOrderCoupling_iff_forall_isCoupling_le {π : Measure (E × E)} {μ ν : Measure E} :
    IsMaximalOrderCoupling π μ ν ↔
      IsCoupling π μ ν ∧
        ∀ σ, IsCoupling σ μ ν → σ {z : E × E | z.1 ≤ z.2} ≤ π {z : E × E | z.1 ≤ z.2} := by
  refine ⟨fun h ↦ ⟨h.isCoupling, fun σ hσ ↦ ?_⟩, fun ⟨hπ, hmax⟩ ↦ ⟨hπ, ?_⟩⟩
  · exact (measure_le_ennrealOrderCouplingSup hσ).trans_eq h.measure_le_eq.symm
  · exact le_antisymm (measure_le_ennrealOrderCouplingSup hπ) (ennrealOrderCouplingSup_le hmax)

/-- When `μ` and `ν` admit no coupling, `ennrealOrderCouplingSup μ ν = 0`. -/
theorem ennrealOrderCouplingSup_eq_zero_of_not_exists_isCoupling {μ ν : Measure E}
    (h : ¬ ∃ π, IsCoupling π μ ν) :
    ennrealOrderCouplingSup μ ν = 0 :=
  nonpos_iff_eq_zero.1 <| ennrealOrderCouplingSup_le fun _ hπ ↦ absurd ⟨_, hπ⟩ h

/-- `ennrealOrderCouplingSup μ ν` is bounded above by the total mass `μ Set.univ`. -/
theorem ennrealOrderCouplingSup_le_measure_univ_left (μ ν : Measure E) :
    ennrealOrderCouplingSup μ ν ≤ μ Set.univ :=
  ennrealOrderCouplingSup_le fun _ hπ ↦
    (measure_mono (subset_univ _)).trans_eq hπ.measure_univ_left.symm

/-- When `μ` is a finite measure, `ennrealOrderCouplingSup μ ν` is finite. -/
theorem ennrealOrderCouplingSup_ne_top (μ ν : Measure E) [IsFiniteMeasure μ] :
    ennrealOrderCouplingSup μ ν ≠ ⊤ :=
  ((ennrealOrderCouplingSup_le_measure_univ_left μ ν).trans_lt (measure_lt_top μ univ)).ne

/-- When `μ` is a probability measure, `ennrealOrderCouplingSup μ ν ≤ 1`. -/
theorem ennrealOrderCouplingSup_le_one (μ ν : Measure E) [IsProbabilityMeasure μ] :
    ennrealOrderCouplingSup μ ν ≤ 1 :=
  (ennrealOrderCouplingSup_le_measure_univ_left μ ν).trans_eq measure_univ

/-- When `μ` is a finite measure, every coupling `π` of `μ` and `ν` satisfies
`π.real {z : E × E | z.1 ≤ z.2} ≤ orderCouplingSup μ ν`. -/
theorem measureReal_le_orderCouplingSup {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] (hπ : IsCoupling π μ ν) :
    π.real {z : E × E | z.1 ≤ z.2} ≤ orderCouplingSup μ ν := by
  rw [measureReal_def, orderCouplingSup_def]
  exact ENNReal.toReal_mono (ennrealOrderCouplingSup_ne_top μ ν)
    (measure_le_ennrealOrderCouplingSup hπ)

/-- `orderCouplingSup μ ν` is always nonnegative. -/
theorem orderCouplingSup_nonneg (μ ν : Measure E) :
    0 ≤ orderCouplingSup μ ν := by
  rw [orderCouplingSup_def]
  exact ENNReal.toReal_nonneg

/-- When `μ` is a probability measure, `orderCouplingSup μ ν ≤ 1`. -/
theorem orderCouplingSup_le_one (μ ν : Measure E) [IsProbabilityMeasure μ] :
    orderCouplingSup μ ν ≤ 1 := by
  rw [orderCouplingSup_def]
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (ennrealOrderCouplingSup_le_one μ ν)

/-- **Universal upper-set bound on in-order coupling mass.** For any coupling `π` of `μ` and `ν`
and any measurable upper set `U : Set E`, `π {z : E × E | z.1 ≤ z.2} ≤ μ Uᶜ + ν U`. -/
theorem measure_le_compl_add_upperSet {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsCoupling π μ ν) {U : Set E} (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) :
    π {z : E × E | z.1 ≤ z.2} ≤ μ Uᶜ + ν U := by
  calc
    π {z : E × E | z.1 ≤ z.2} ≤ π ((Uᶜ ×ˢ univ) ∪ (univ ×ˢ U)) := by
      refine measure_mono fun z hz ↦ ?_
      by_cases hz1 : z.1 ∈ U
      · exact Or.inr ⟨mem_univ z.1, hU_upper hz hz1⟩
      · exact Or.inl ⟨hz1, mem_univ z.2⟩
    _ ≤ π (Uᶜ ×ˢ univ) + π (univ ×ˢ U) := measure_union_le _ _
    _ = μ Uᶜ + ν U := by rw [hπ.measure_prod_univ hU_meas.compl, hπ.measure_univ_prod hU_meas]

/-- For any measurable upper set `U : Set E`, `ennrealOrderCouplingSup μ ν ≤ μ Uᶜ + ν U`. -/
theorem ennrealOrderCouplingSup_le_compl_add_upperSet (μ ν : Measure E) {U : Set E}
    (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) :
    ennrealOrderCouplingSup μ ν ≤ μ Uᶜ + ν U :=
  ennrealOrderCouplingSup_le fun _ hπ ↦ measure_le_compl_add_upperSet hπ hU_meas hU_upper

/-- For probability measures `μ` and `ν` and any measurable upper set `U`, the upper-set excess
`μ.real U - ν.real U` is bounded above by `1 - orderCouplingSup μ ν`. -/
theorem measureReal_upperSet_sub_le_one_sub_orderCouplingSup (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {U : Set E}
    (hU_meas : MeasurableSet U) (hU_upper : IsUpperSet U) :
    μ.real U - ν.real U ≤ 1 - orderCouplingSup μ ν := by
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top μ Uᶜ, measure_ne_top ν U⟩)
    (ennrealOrderCouplingSup_le_compl_add_upperSet μ ν hU_meas hU_upper)
  rw [ENNReal.toReal_add (measure_ne_top μ Uᶜ) (measure_ne_top ν U), ← orderCouplingSup_def,
    ← measureReal_def, ← measureReal_def, probReal_compl_eq_one_sub hU_meas] at hle
  linarith

/-- Every monotone coupling `π` of `μ` and `ν` is automatically a maximal order coupling of `μ` and
`ν`, attaining full mass `μ Set.univ` on `{z : E × E | z.1 ≤ z.2}`. -/
theorem IsMonotoneCoupling.isMaximalOrderCoupling {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) :
    IsMaximalOrderCoupling π μ ν := by
  have hnull : π {z : E × E | z.1 ≤ z.2}ᶜ = 0 := ae_iff.1 hπ.ae_le
  have huniv : π {z : E × E | z.1 ≤ z.2} = μ univ := by
    refine le_antisymm
      ((measure_mono (subset_univ _)).trans_eq hπ.isCoupling.measure_univ_left.symm) ?_
    calc
      μ univ = π univ := hπ.isCoupling.measure_univ_left
      _ = π ({z : E × E | z.1 ≤ z.2} ∪ {z : E × E | z.1 ≤ z.2}ᶜ) := by rw [union_compl_self]
      _ ≤ π {z : E × E | z.1 ≤ z.2} + π {z : E × E | z.1 ≤ z.2}ᶜ := measure_union_le _ _
      _ = π {z : E × E | z.1 ≤ z.2} := by rw [hnull, add_zero]
  refine ⟨hπ.isCoupling, le_antisymm (measure_le_ennrealOrderCouplingSup hπ.isCoupling) ?_⟩
  exact (ennrealOrderCouplingSup_le_measure_univ_left μ ν).trans_eq huniv.symm

/-- **Primal complement identity (`ℝ≥0∞`).** When `μ` is a probability measure and the order graph
`{z : E × E | z.1 ≤ z.2}` is measurable,
`ennrealOrderCouplingSup μ ν = 1 - transportCost (orderOffGraphCost E) μ ν`. -/
theorem ennrealOrderCouplingSup_eq_one_sub_transportCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    ennrealOrderCouplingSup μ ν = 1 - transportCost (orderOffGraphCost E) μ ν := by
  by_cases hex : ∃ π, IsCoupling π μ ν
  · refine le_antisymm ?_ ?_
    · refine ennrealOrderCouplingSup_le fun π hπ ↦ ?_
      let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have hle : transportCost (orderOffGraphCost E) μ ν ≤ 1 - π {z : E × E | z.1 ≤ z.2} := by
        simpa only [lintegral_orderOffGraphCost π h_meas, prob_compl_eq_one_sub h_meas] using
          transportCost_le_lintegral hπ (orderOffGraphCost E)
      calc
        π {z : E × E | z.1 ≤ z.2}
          = 1 - (1 - π {z : E × E | z.1 ≤ z.2}) :=
            (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
        _ ≤ 1 - transportCost (orderOffGraphCost E) μ ν := tsub_le_tsub_left hle 1
    · set s := ennrealOrderCouplingSup μ ν
      have hs_le : s ≤ 1 := ennrealOrderCouplingSup_le_one μ ν
      have hle_cost : 1 - s ≤ transportCost (orderOffGraphCost E) μ ν := by
        refine le_transportCost fun π hπ ↦ ?_
        let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
        rw [lintegral_orderOffGraphCost π h_meas, prob_compl_eq_one_sub h_meas]
        exact tsub_le_tsub_left (measure_le_ennrealOrderCouplingSup hπ) 1
      calc
        1 - transportCost (orderOffGraphCost E) μ ν ≤ 1 - (1 - s) :=
          tsub_le_tsub_left hle_cost 1
        _ = s := ENNReal.sub_sub_cancel ENNReal.one_ne_top hs_le
  · rw [ennrealOrderCouplingSup_eq_zero_of_not_exists_isCoupling hex,
      transportCost_eq_top_of_not_exists_isCoupling hex, ENNReal.sub_top]

/-- When `μ` and `ν` are probability measures and `{z : E × E | z.1 ≤ z.2}` is measurable,
`transportCost (orderOffGraphCost E) μ ν = 1 - ennrealOrderCouplingSup μ ν`. -/
theorem transportCost_orderOffGraphCost_eq_one_sub {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    transportCost (orderOffGraphCost E) μ ν = 1 - ennrealOrderCouplingSup μ ν := by
  have hcost_le : transportCost (orderOffGraphCost E) μ ν ≤ 1 := by
    refine (transportCost_le_lintegral (isCoupling_prod μ ν) _).trans ?_
    rw [lintegral_orderOffGraphCost _ h_meas]
    exact prob_le_one
  rw [ennrealOrderCouplingSup_eq_one_sub_transportCost h_meas,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hcost_le]

/-- Real-valued complement identity between `orderCouplingSup μ ν` and
`(transportCost (orderOffGraphCost E) μ ν).toReal` for probability measures. -/
theorem orderCouplingSup_eq_one_sub_toReal_transportCost {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    orderCouplingSup μ ν = 1 - (transportCost (orderOffGraphCost E) μ ν).toReal := by
  have hcost_le : transportCost (orderOffGraphCost E) μ ν ≤ 1 := by
    rw [transportCost_orderOffGraphCost_eq_one_sub h_meas]
    exact tsub_le_self
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_eq_one_sub_transportCost h_meas,
    ENNReal.toReal_sub_of_le hcost_le ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **Equivalence with optimal Kantorovich couplings.** When `μ` is finite and
`{z : E × E | z.1 ≤ z.2}` is measurable, `π` is a maximal order coupling of `μ` and `ν` if and only
if `π` is an optimal coupling for `orderOffGraphCost E`. -/
theorem isMaximalOrderCoupling_iff_isOptimalCoupling {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    IsMaximalOrderCoupling π μ ν ↔ IsOptimalCoupling (orderOffGraphCost E) π μ ν := by
  rw [isMaximalOrderCoupling_iff_forall_isCoupling_le, isOptimalCoupling_iff]
  refine and_congr_right fun hπ ↦ forall₂_congr fun σ hσ ↦ ?_
  let _ : IsFiniteMeasure π := hπ.isFiniteMeasure
  let _ : IsFiniteMeasure σ := hσ.isFiniteMeasure
  have hπ_le : π {z : E × E | z.1 ≤ z.2} ≤ μ univ :=
    (measure_mono (subset_univ _)).trans_eq hπ.measure_univ_left.symm
  have hσ_le : σ {z : E × E | z.1 ≤ z.2} ≤ μ univ :=
    (measure_mono (subset_univ _)).trans_eq hσ.measure_univ_left.symm
  rw [lintegral_orderOffGraphCost π h_meas, lintegral_orderOffGraphCost σ h_meas,
    measure_compl h_meas (measure_ne_top π _), measure_compl h_meas (measure_ne_top σ _),
    ← hπ.measure_univ_left, ← hσ.measure_univ_left]
  refine ⟨fun hle ↦ tsub_le_tsub_left hle (μ univ), fun hle ↦ ?_⟩
  calc
    σ {z : E × E | z.1 ≤ z.2}
      = μ univ - (μ univ - σ {z : E × E | z.1 ≤ z.2}) :=
        (ENNReal.sub_sub_cancel (measure_ne_top μ univ) hσ_le).symm
    _ ≤ μ univ - (μ univ - π {z : E × E | z.1 ≤ z.2}) := tsub_le_tsub_left hle (μ univ)
    _ = π {z : E × E | z.1 ≤ z.2} :=
        ENNReal.sub_sub_cancel (measure_ne_top μ univ) hπ_le

/-- For bundled probability measures `μ, ν : ProbabilityMeasure E`, `ennrealOrderCouplingSup` equals
the supremum over bundled probability couplings `π : TauCeti.Coupling μ ν`. -/
theorem ennrealOrderCouplingSup_eq_iSup_coupling (μ ν : ProbabilityMeasure E) :
    ennrealOrderCouplingSup μ.toMeasure ν.toMeasure =
      ⨆ π : Coupling μ ν, π.1.toMeasure {z : E × E | z.1 ≤ z.2} := by
  refine le_antisymm (ennrealOrderCouplingSup_le fun π hπ ↦ ?_)
    (iSup_le fun π ↦ measure_le_ennrealOrderCouplingSup π.2)
  exact le_iSup (fun σ : Coupling μ ν ↦ σ.1.toMeasure {z : E × E | z.1 ≤ z.2})
    ⟨⟨π, hπ.isProbabilityMeasure⟩, hπ⟩

/-- For bundled probability measures `μ, ν : ProbabilityMeasure E`, `orderCouplingSup` equals the
real supremum over `π : TauCeti.Coupling μ ν`. -/
theorem orderCouplingSup_eq_iSup_coupling (μ ν : ProbabilityMeasure E) :
    orderCouplingSup μ.toMeasure ν.toMeasure =
      ⨆ π : Coupling μ ν, π.1.toMeasure.real {z : E × E | z.1 ≤ z.2} := by
  have hbdd : BddAbove (range fun π : Coupling μ ν ↦
      π.1.toMeasure.real {z : E × E | z.1 ≤ z.2}) :=
    ⟨1, forall_mem_range.2 fun π ↦
      (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one⟩
  refine le_antisymm ?_
    (ciSup_le fun π ↦ measureReal_le_orderCouplingSup π.2)
  set b : ℝ := ⨆ π : Coupling μ ν, π.1.toMeasure.real {z : E × E | z.1 ≤ z.2}
  have hb0 : 0 ≤ b :=
    measureReal_nonneg.trans (le_ciSup hbdd (Coupling.prod μ ν))
  have hsup_le : ennrealOrderCouplingSup μ.toMeasure ν.toMeasure ≤ ENNReal.ofReal b := by
    rw [ennrealOrderCouplingSup_eq_iSup_coupling]
    refine iSup_le fun π ↦ ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd π)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le).trans_eq (ENNReal.toReal_ofReal hb0)

end OrderCouplingSup

/-! ### Attainment and Strassen's Theorem on Polish Borel Spaces -/

section PolishStrassen

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [Preorder E] [OrderClosedTopology E]

private lemma exists_monotone_envelope_of_isCompact {φ' : E → ℝ} {B : ℝ}
    (hφ'_cont : Continuous φ') (hB0 : 0 ≤ B) (hφ'_nn : ∀ x, 0 ≤ φ' x) (hφ'_ub : ∀ x, φ' x ≤ B)
    {K : Set E} (hK : IsCompact K) :
    ∃ g : E → ℝ, Monotone g ∧ Measurable g ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, g y ≤ B) ∧
      (∀ x ∈ K, φ' x ≤ g x) ∧
      (∀ y ∈ (upperClosure K : Set E), ∀ M : ℝ, (∀ x ∈ K, x ≤ y → φ' x ≤ M) → g y ≤ M) := by
  classical
  let g : E → ℝ := fun y ↦ if (K ∩ Iic y).Nonempty then sSup (φ' '' (K ∩ Iic y)) else 0
  have hbdd : ∀ s : Set E, BddAbove (φ' '' s) := fun s ↦
    ⟨B, forall_mem_image.2 fun x _ ↦ hφ'_ub x⟩
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp only [g]; split_ifs with hne
    · obtain ⟨x, hx⟩ := hne; exact (hφ'_nn x).trans (le_csSup (hbdd _) (mem_image_of_mem φ' hx))
    · exact le_rfl
  have hg_ub : ∀ y, g y ≤ B := fun y ↦ by
    dsimp only [g]; split_ifs with hne
    · exact csSup_le (hne.image φ') (forall_mem_image.2 fun x _ ↦ hφ'_ub x)
    · exact hB0
  have hg_mono : Monotone g := fun y₁ y₂ hy ↦ by
    by_cases hne₁ : (K ∩ Iic y₁).Nonempty
    · have hne₂ := hne₁.mono (inter_subset_inter_right K (Iic_subset_Iic.2 hy))
      simpa only [g, ite_eq_left hne₁, ite_eq_left hne₂] using csSup_le_csSup (hbdd _)
        (hne₁.image φ') (image_mono (inter_subset_inter_right K (Iic_subset_Iic.2 hy)))
    · simpa only [g, ite_eq_right hne₁] using hg_nn y₂
  have hg_closed_Ici : ∀ t : ℝ, IsClosed (g ⁻¹' Ici t) := fun t ↦ by
    rcases le_or_gt t 0 with ht0 | ht0
    · have huniv : g ⁻¹' Ici t = univ := eq_univ_of_forall fun y ↦ ht0.trans (hg_nn y)
      rw [huniv]; exact isClosed_univ
    · have heq : g ⁻¹' Ici t = (upperClosure (K ∩ {x : E | t ≤ φ' x}) : Set E) := by
        ext y
        simp only [mem_preimage, mem_Ici, SetLike.mem_coe, mem_upperClosure, mem_inter_iff,
          mem_ofPred_eq]
        refine ⟨fun hty ↦ ?_, fun ⟨x, ⟨hxK, htx⟩, hxy⟩ ↦ ?_⟩
        · have hne : (K ∩ Iic y).Nonempty := by
            by_contra hnot; have hg0 : g y = 0 := ite_eq_right hnot; linarith
          have htsup : t ≤ sSup (φ' '' (K ∩ Iic y)) := by simpa only [g, ite_eq_left hne] using hty
          obtain ⟨x, hx, hxmax⟩ :=
            (hK.inter_right isClosed_Iic).exists_isMaxOn hne hφ'_cont.continuousOn
          exact ⟨x, ⟨hx.1, htsup.trans
            (csSup_le (hne.image φ') (forall_mem_image.2 fun z hz ↦ hxmax hz))⟩, hx.2⟩
        · have hmem : x ∈ K ∩ Iic y := mem_inter hxK hxy
          have hne : (K ∩ Iic y).Nonempty := ⟨x, hmem⟩
          simpa only [g, ite_eq_left hne] using
            htx.trans (le_csSup (hbdd _) (mem_image_of_mem φ' hmem))
      rw [heq]
      exact (hK.inter_right (isClosed_Ici.preimage hφ'_cont)).isClosed_upperClosure
  refine ⟨g, hg_mono, measurable_of_Ici fun t ↦ (hg_closed_Ici t).measurableSet,
    hg_nn, hg_ub, fun x hxK ↦ ?_, fun y hyU M hM ↦ ?_⟩
  · have hmem : x ∈ K ∩ Iic x := mem_inter hxK le_rfl
    have hne : (K ∩ Iic x).Nonempty := ⟨x, hmem⟩
    simpa only [g, ite_eq_left hne] using le_csSup (hbdd _) (mem_image_of_mem φ' hmem)
  · obtain ⟨x₀, hx₀K, hx₀y⟩ := mem_upperClosure.1 hyU
    have hne : (K ∩ Iic y).Nonempty := ⟨x₀, mem_inter hx₀K hx₀y⟩
    simpa only [g, ite_eq_left hne] using
      csSup_le (hne.image φ') (forall_mem_image.2 fun x hx ↦ hM x hx.1 hx.2)

variable [PolishSpace E]

/-- **Attainment of maximal order couplings on Polish Borel spaces.** For any Borel probability
measures `μ` and `ν` on a Polish preordered space `E` with `OrderClosedTopology E`, there exists a
maximal order coupling `π` of `μ` and `ν`. -/
theorem exists_isMaximalOrderCoupling (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure (E × E), IsMaximalOrderCoupling π μ ν := by
  obtain ⟨π, hπ⟩ := exists_isOptimalCoupling μ ν (lowerSemicontinuous_orderOffGraphCost E)
  exact ⟨π, (isMaximalOrderCoupling_iff_isOptimalCoupling isClosed_le_prod.measurableSet).2 hπ⟩

/-- Bundled `TauCeti.Coupling` attainment of maximal order couplings on Polish Borel spaces. -/
theorem exists_coupling_isMaximalOrderCoupling (μ ν : ProbabilityMeasure E) :
    ∃ π : Coupling μ ν, IsMaximalOrderCoupling π.1.toMeasure μ.toMeasure ν.toMeasure := by
  obtain ⟨π, hπ⟩ := exists_isMaximalOrderCoupling μ.toMeasure ν.toMeasure
  exact ⟨⟨⟨π, hπ.isCoupling.isProbabilityMeasure⟩, hπ.isCoupling⟩, hπ⟩

/-- **Weak compactness of maximal order couplings on Polish Borel spaces.** For Borel probability
measures `μ` and `ν` on `E`, the set of probability plans attaining `ennrealOrderCouplingSup μ ν` is
compact in `ProbabilityMeasure (E × E)`. -/
theorem isCompact_setOfPred_isMaximalOrderCoupling (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCompact {π : ProbabilityMeasure (E × E) | IsMaximalOrderCoupling π.toMeasure μ ν} := by
  have hset : {π : ProbabilityMeasure (E × E) | IsMaximalOrderCoupling π.toMeasure μ ν} =
      {π : ProbabilityMeasure (E × E) |
        IsOptimalCoupling (orderOffGraphCost E) π.toMeasure μ ν} := by
    ext π; exact isMaximalOrderCoupling_iff_isOptimalCoupling isClosed_le_prod.measurableSet
  rw [hset]
  exact isCompact_setOfPred_isOptimalCoupling isTightMeasureSet_singleton
    isTightMeasureSet_singleton (lowerSemicontinuous_orderOffGraphCost E)

/-- **Zero off-graph transport cost under stochastic dominance on Polish spaces.** If `μ` is a
Borel probability measure on a Polish preordered space `E` with `OrderClosedTopology E` and
`IsStochasticallyDominated μ ν`, then `transportCost (orderOffGraphCost E) μ ν = 0`. -/
theorem IsStochasticallyDominated.transportCost_orderOffGraphCost_eq_zero {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hdom : IsStochasticallyDominated μ ν) :
    transportCost (orderOffGraphCost E) μ ν = 0 := by
  let _ : IsProbabilityMeasure ν := hdom.isProbabilityMeasure_right
  refine nonpos_iff_eq_zero.1 <|
    (isLUB_ofReal_kantorovichDualValue_boundedContinuous_of_lowerSemicontinuous
      (μ := μ) (ν := ν) (lowerSemicontinuous_orderOffGraphCost E)).2 ?_
  rintro r ⟨φ, ψ, hfeas, rfl⟩
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  let φ' : E → ℝ := fun x ↦ φ x + ‖φ‖
  let ψ' : E → ℝ := fun y ↦ ψ y - ‖φ‖
  let B : ℝ := 2 * ‖φ‖
  let Mψ : ℝ := ‖ψ‖ + ‖φ‖
  have hB0 : 0 ≤ B := by positivity
  have hBM0 : 0 ≤ B + Mψ := by positivity
  have hdenom : 0 < 2 * B + Mψ + 1 := by positivity
  have hφ'_nn : ∀ x, 0 ≤ φ' x := fun x ↦ by
    have := (abs_le.1 (φ.norm_coe_le_norm x)).1; dsimp only [φ']; linarith
  have hφ'_ub : ∀ x, φ' x ≤ B := fun x ↦ by
    have := (abs_le.1 (φ.norm_coe_le_norm x)).2; dsimp only [φ', B]; linarith
  have hψ'_ub : ∀ y, ψ' y ≤ Mψ := fun y ↦ by
    have := (abs_le.1 (ψ.norm_coe_le_norm y)).2
    have hnormφ : 0 ≤ ‖φ‖ := norm_nonneg φ
    dsimp only [ψ', Mψ]; linarith
  have hfeas_le : ∀ {x y : E}, x ≤ y → φ' x ≤ -ψ' y := fun {x y} hxy ↦ by
    have h0 : ENNReal.ofReal (φ x + ψ y) ≤ 0 :=
      (hfeas.ofReal_add_le x y).trans_eq (orderOffGraphCost_of_le (z := (x, y)) hxy)
    have hsum : φ x + ψ y ≤ 0 := ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 h0)
    dsimp only [φ', ψ']; linarith
  set ε : ℝ := δ / (2 * B + Mψ + 1)
  have hε : 0 < ε := div_pos hδ hdenom
  obtain ⟨K, hK, hK_compl⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := μ))) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  have hμK_compl : μ Kᶜ ≤ ENNReal.ofReal ε := hK_compl μ (mem_singleton μ)
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  set U : Set E := (upperClosure K : Set E)
  have hU_meas : MeasurableSet U := hK.isClosed_upperClosure.measurableSet
  have hνU_compl : ν Uᶜ ≤ ENNReal.ofReal ε := by
    have hKU : μ K ≤ ν U := (measure_mono subset_upperClosure).trans
      (hdom.measure_upperSet_le hU_meas (UpperSet.upper (upperClosure K)))
    rw [prob_compl_eq_one_sub hU_meas]
    exact (tsub_le_tsub_left hKU 1).trans ((prob_compl_eq_one_sub hK_meas).symm.trans_le hμK_compl)
  have hμK_real : μ.real Kᶜ ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμK_compl).trans_eq (ENNReal.toReal_ofReal hε.le)
  have hνU_real : ν.real Uᶜ ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hνU_compl).trans_eq (ENNReal.toReal_ofReal hε.le)
  have hφ'_cont : Continuous φ' := φ.continuous.add continuous_const
  obtain ⟨g, hg_mono, hg_meas, hg_nn, hg_ub, hφ'g, hgψ'⟩ :=
    exists_monotone_envelope_of_isCompact hφ'_cont hB0 hφ'_nn hφ'_ub hK
  have hg_norm : ∀ x, ‖g x‖ ≤ B := fun x ↦ (Real.norm_of_nonneg (hg_nn x)).trans_le (hg_ub x)
  have hg_int_μ : Integrable g μ := .of_bound hg_meas.aestronglyMeasurable B (.of_forall hg_norm)
  have hg_int_ν : Integrable g ν := .of_bound hg_meas.aestronglyMeasurable B (.of_forall hg_norm)
  have hφ'_int : Integrable φ' μ := (φ.integrable μ).add (integrable_const _)
  have hψ'_int : Integrable ψ' ν := (ψ.integrable ν).sub (integrable_const _)
  have hφ'_pt : ∀ x, φ' x ≤ g x + Kᶜ.indicator (fun _ ↦ B) x := fun x ↦ by
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (notMem_compl_iff.2 hx), add_zero]; exact hφ'g x hx
    · rw [indicator_of_mem (mem_compl hx)]; linarith [hφ'_ub x, hg_nn x]
  have hψ'_pt : ∀ y, ψ' y ≤ -g y + Uᶜ.indicator (fun _ ↦ B + Mψ) y := fun y ↦ by
    by_cases hy : y ∈ U
    · rw [indicator_of_notMem (notMem_compl_iff.2 hy), add_zero]
      linarith [hgψ' y hy (-ψ' y) fun _ _ hxy ↦ hfeas_le hxy]
    · rw [indicator_of_mem (mem_compl hy)]; linarith [hψ'_ub y, hg_ub y]
  have hint_φ' : ∫ x, φ' x ∂μ ≤ ∫ x, g x ∂μ + B * ε := by
    have hstep : ∫ x, φ' x ∂μ ≤ ∫ x, g x ∂μ + B * μ.real Kᶜ := by
      calc ∫ x, φ' x ∂μ ≤ ∫ x, (g x + Kᶜ.indicator (fun _ ↦ B) x) ∂μ :=
            integral_mono hφ'_int (hg_int_μ.add ((integrable_const B).indicator hK_meas.compl))
              hφ'_pt
        _ = ∫ x, g x ∂μ + B * μ.real Kᶜ := by
            rw [integral_add hg_int_μ ((integrable_const B).indicator hK_meas.compl),
              integral_indicator_const B hK_meas.compl, smul_eq_mul, mul_comm]
    linarith [mul_le_mul_of_nonneg_left hμK_real hB0]
  have hint_ψ' : ∫ y, ψ' y ∂ν ≤ -∫ y, g y ∂ν + (B + Mψ) * ε := by
    have hstep : ∫ y, ψ' y ∂ν ≤ -∫ y, g y ∂ν + (B + Mψ) * ν.real Uᶜ := by
      calc ∫ y, ψ' y ∂ν ≤ ∫ y, (-g y + Uᶜ.indicator (fun _ ↦ B + Mψ) y) ∂ν :=
            integral_mono hψ'_int
              (hg_int_ν.fun_neg.add ((integrable_const (B + Mψ)).indicator hU_meas.compl)) hψ'_pt
        _ = -∫ y, g y ∂ν + (B + Mψ) * ν.real Uᶜ := by
            rw [integral_add hg_int_ν.fun_neg ((integrable_const (B + Mψ)).indicator hU_meas.compl),
              integral_neg, integral_indicator_const (B + Mψ) hU_meas.compl, smul_eq_mul, mul_comm]
    linarith [mul_le_mul_of_nonneg_left hνU_real hBM0]
  have hint_g : ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν :=
    hdom.integral_le_of_monotone hg_mono hg_meas hg_int_μ hg_int_ν
  have hval_eq : kantorovichDualValue μ ν φ ψ = ∫ x, φ' x ∂μ + ∫ y, ψ' y ∂ν := by
    rw [← kantorovichDualValue_add_const_sub_const (φ.integrable μ) (ψ.integrable ν)
      hdom.measure_univ_eq ‖φ‖, kantorovichDualValue_def]
  have hmul_le : (2 * B + Mψ) * ε ≤ δ :=
    (mul_le_mul_of_nonneg_right (by linarith : 2 * B + Mψ ≤ 2 * B + Mψ + 1) hε.le).trans_eq
      (mul_div_cancel₀ δ hdenom.ne')
  linarith

/-- If `μ` is a Borel probability measure on a Polish preordered space with `OrderClosedTopology E`
and `IsStochasticallyDominated μ ν`, then `ennrealOrderCouplingSup μ ν = 1`. -/
theorem IsStochasticallyDominated.ennrealOrderCouplingSup_eq_one {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hdom : IsStochasticallyDominated μ ν) :
    ennrealOrderCouplingSup μ ν = 1 := by
  rw [ennrealOrderCouplingSup_eq_one_sub_transportCost isClosed_le_prod.measurableSet,
    hdom.transportCost_orderOffGraphCost_eq_zero, tsub_zero]

/-- If `μ` is a Borel probability measure on a Polish preordered space with `OrderClosedTopology E`
and `IsStochasticallyDominated μ ν`, then `orderCouplingSup μ ν = 1`. -/
theorem IsStochasticallyDominated.orderCouplingSup_eq_one {μ ν : Measure E}
    [IsProbabilityMeasure μ] (hdom : IsStochasticallyDominated μ ν) :
    orderCouplingSup μ ν = 1 := by
  rw [orderCouplingSup_def, hdom.ennrealOrderCouplingSup_eq_one, ENNReal.toReal_one]

/-- **Polish Strassen characterization via `ennrealOrderCouplingSup`.** For a Borel probability
measure `μ` and any Borel measure `ν` on a Polish preordered space `E` with `OrderClosedTopology E`,
`ennrealOrderCouplingSup μ ν = 1` holds if and only if `IsStochasticallyDominated μ ν`. -/
theorem ennrealOrderCouplingSup_eq_one_iff_isStochasticallyDominated {μ ν : Measure E}
    [IsProbabilityMeasure μ] :
    ennrealOrderCouplingSup μ ν = 1 ↔ IsStochasticallyDominated μ ν := by
  refine ⟨fun h1 ↦ ?_, fun hdom ↦ hdom.ennrealOrderCouplingSup_eq_one⟩
  have hex : ∃ π, IsCoupling π μ ν := by
    by_contra hnot
    have h0 := ennrealOrderCouplingSup_eq_zero_of_not_exists_isCoupling hnot
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨π₀, hπ₀⟩ := hex
  let _ : IsProbabilityMeasure ν := hπ₀.isProbabilityMeasure_right
  obtain ⟨π, hπ⟩ := exists_isMaximalOrderCoupling μ ν
  let _ : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
  have hmono : IsMonotoneCoupling π μ ν := by
    refine isMonotoneCoupling_iff.2 ⟨hπ.isCoupling, ae_iff.2 ?_⟩
    change π {z : E × E | z.1 ≤ z.2}ᶜ = 0
    rw [prob_compl_eq_one_sub isClosed_le_prod.measurableSet, hπ.measure_le_eq, h1, tsub_self]
  exact hmono.isStochasticallyDominated

/-- **Polish Strassen characterization via `orderCouplingSup`.** For a Borel probability measure `μ`
and any Borel measure `ν` on a Polish preordered space `E` with `OrderClosedTopology E`,
`orderCouplingSup μ ν = 1` holds if and only if `IsStochasticallyDominated μ ν`. -/
theorem orderCouplingSup_eq_one_iff_isStochasticallyDominated {μ ν : Measure E}
    [IsProbabilityMeasure μ] :
    orderCouplingSup μ ν = 1 ↔ IsStochasticallyDominated μ ν := by
  rw [← ennrealOrderCouplingSup_eq_one_iff_isStochasticallyDominated, orderCouplingSup_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.toReal_one]⟩
  exact (ENNReal.toReal_eq_one_iff (ennrealOrderCouplingSup μ ν)).1 h

/-- **Strassen's Monotone Coupling Theorem on Polish Borel Spaces.** On a Polish Borel preordered
space `E` with `OrderClosedTopology E`, a finite Borel measure `μ` and a Borel measure `ν` admit a
monotone coupling `π` on `E × E` if and only if `IsStochasticallyDominated μ ν`. -/
theorem exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish {μ ν : Measure E}
    [IsFiniteMeasure μ] :
    (∃ π : Measure (E × E), IsMonotoneCoupling π μ ν) ↔ IsStochasticallyDominated μ ν := by
  refine ⟨fun ⟨_, hπ⟩ ↦ hπ.isStochasticallyDominated, fun hdom ↦ ?_⟩
  set m : ℝ≥0∞ := μ univ
  have hm_top : m ≠ ⊤ := measure_ne_top μ univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [Measure.measure_univ_eq_zero.1 hm0,
      Measure.measure_univ_eq_zero.1 (hdom.measure_univ_eq.symm.trans hm0)]
    exact ⟨0, isMonotoneCoupling_zero⟩
  · let μ₀ : Measure E := m⁻¹ • μ
    let ν₀ : Measure E := m⁻¹ • ν
    have hinv : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hm_top
    let _ : IsProbabilityMeasure μ₀ := ⟨by simpa only [μ₀, smul_apply, smul_eq_mul] using hinv⟩
    let _ : IsProbabilityMeasure ν₀ :=
      ⟨by simpa only [ν₀, smul_apply, smul_eq_mul, ← hdom.measure_univ_eq] using hinv⟩
    obtain ⟨π₀, hπ₀⟩ := exists_isMaximalOrderCoupling μ₀ ν₀
    let _ : IsProbabilityMeasure π₀ := hπ₀.isCoupling.isProbabilityMeasure
    have hπ₀_mono : IsMonotoneCoupling π₀ μ₀ ν₀ := by
      refine isMonotoneCoupling_iff.2 ⟨hπ₀.isCoupling, ae_iff.2 ?_⟩
      change π₀ {z : E × E | z.1 ≤ z.2}ᶜ = 0
      rw [prob_compl_eq_one_sub isClosed_le_prod.measurableSet, hπ₀.measure_le_eq,
        (hdom.smul m⁻¹).ennrealOrderCouplingSup_eq_one, tsub_self]
    have hmul : m * m⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hm_top
    exact ⟨m • π₀,
      by simpa only [μ₀, ν₀, smul_smul, hmul, one_smul] using hπ₀_mono.smul m⟩

/-- Five-way equivalence (`List.TFAE`) for Polish Strassen duality on a Borel probability measure
`μ` and any Borel measure `ν`. -/
theorem tfae_isStochasticallyDominated_polish (μ ν : Measure E)
    [IsProbabilityMeasure μ] :
    [IsStochasticallyDominated μ ν,
      ∃ π : Measure (E × E), IsMonotoneCoupling π μ ν,
      ennrealOrderCouplingSup μ ν = 1,
      orderCouplingSup μ ν = 1,
      transportCost (orderOffGraphCost E) μ ν = 0].TFAE := by
  tfae_have 1 ↔ 2 := exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish.symm
  tfae_have 1 ↔ 3 := ennrealOrderCouplingSup_eq_one_iff_isStochasticallyDominated.symm
  tfae_have 1 ↔ 4 := orderCouplingSup_eq_one_iff_isStochasticallyDominated.symm
  tfae_have 1 → 5 := fun h1 ↦ h1.transportCost_orderOffGraphCost_eq_zero
  tfae_have 5 → 3 := fun h5 ↦ by
    rw [ennrealOrderCouplingSup_eq_one_sub_transportCost isClosed_le_prod.measurableSet, h5,
      tsub_zero]
  tfae_finish

end PolishStrassen

/-! ### Equality-Order Specialization -/

section EqualityOrder

variable {E : Type*} [Preorder E]

private lemma setOf_le_eq_diagonal (heq : ∀ x y : E, x ≤ y ↔ x = y) :
    {z : E × E | z.1 ≤ z.2} = diagonal E := by
  ext ⟨x, y⟩
  exact heq x y

/-- Under the equality preorder `∀ x y : E, x ≤ y ↔ x = y`, `orderOffGraphCost E` is the indicator
of the off-diagonal `(Set.diagonal E)ᶜ`. -/
theorem orderOffGraphCost_eq_indicator_compl_diagonal (heq : ∀ x y : E, x ≤ y ↔ x = y)
    (z : E × E) :
    orderOffGraphCost E z = (diagonal E)ᶜ.indicator (1 : E × E → ℝ≥0∞) z := by
  rw [orderOffGraphCost_def, setOf_le_eq_diagonal heq]

variable [MeasurableSpace E] [MeasurableEq E]

/-- Under the equality preorder `∀ x y : E, x ≤ y ↔ x = y` on a space with measurable diagonal, any
finite measure `μ` and measure `ν` of equal total mass satisfy
`ennrealOrderCouplingSup μ ν = (μ ⊓ ν) Set.univ`. -/
theorem ennrealOrderCouplingSup_eq_inf_univ_of_univ_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    (heq : ∀ x y : E, x ≤ y ↔ x = y) (hmass : μ Set.univ = ν Set.univ) :
    ennrealOrderCouplingSup μ ν = (μ ⊓ ν) Set.univ := by
  have hdiag := setOf_le_eq_diagonal heq
  refine le_antisymm (ennrealOrderCouplingSup_le fun π hπ ↦ ?_) ?_
  · rw [hdiag]
    exact measure_diagonal_le_inf_univ hπ
  · have hmax := isMaximalCoupling_dobrushinCoupling hmass
    exact hmax.measure_diagonal.symm.trans_le
      (hdiag ▸ measure_le_ennrealOrderCouplingSup hmax.isCoupling)

/-- **Equality-order overlap identity (`ℝ≥0∞`).** Under `∀ x y : E, x ≤ y ↔ x = y` and
`[MeasurableEq E]`, probability measures `μ` and `ν` satisfy
`ennrealOrderCouplingSup μ ν = (μ ⊓ ν) Set.univ`. -/
theorem ennrealOrderCouplingSup_eq_inf_univ {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (heq : ∀ x y : E, x ≤ y ↔ x = y) :
    ennrealOrderCouplingSup μ ν = (μ ⊓ ν) Set.univ :=
  ennrealOrderCouplingSup_eq_inf_univ_of_univ_eq heq (by simp)

/-- **Equality-order total-variation identity (`ℝ`).** Under `∀ x y : E, x ≤ y ↔ x = y` and
`[MeasurableEq E]`, probability measures `μ` and `ν` satisfy
`orderCouplingSup μ ν = 1 - tvDist μ ν / 2`. -/
theorem orderCouplingSup_eq_one_sub_tvDist_div_two {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (heq : ∀ x y : E, x ≤ y ↔ x = y) :
    orderCouplingSup μ ν = 1 - tvDist μ ν / 2 := by
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_eq_inf_univ heq, ← measureReal_def]
  have hcons := two_mul_inf_real_univ_add_tvDist (μ := μ) (ν := ν)
  simp only [probReal_univ] at hcons
  linarith

/-- Under `∀ x y : E, x ≤ y ↔ x = y` and `[MeasurableEq E]`, `IsMaximalOrderCoupling π μ ν` is
equivalent to Dobrushin's `IsMaximalCoupling π μ ν` for finite measures of equal total mass. -/
theorem isMaximalOrderCoupling_iff_isMaximalCoupling {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] (heq : ∀ x y : E, x ≤ y ↔ x = y) (hmass : μ Set.univ = ν Set.univ) :
    IsMaximalOrderCoupling π μ ν ↔ IsMaximalCoupling π μ ν := by
  rw [isMaximalOrderCoupling_iff, isMaximalCoupling_iff, setOf_le_eq_diagonal heq,
    ennrealOrderCouplingSup_eq_inf_univ_of_univ_eq heq hmass]

end EqualityOrder

/-! ### Dirac Formulas and Asymmetric Examples on `ℝ` -/

section DiracAndRealWitnesses

section GeneralDirac

variable {E : Type*} [MeasurableSpace E] [Preorder E]

/-- Whenever `a ≤ b`, `ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = 1`. -/
@[simp]
theorem ennrealOrderCouplingSup_dirac_of_le {a b : E} (hab : a ≤ b) :
    ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = 1 := by
  refine le_antisymm (ennrealOrderCouplingSup_le_one _ _) ?_
  have hmem : ((a, b) : E × E) ∈ {z : E × E | z.1 ≤ z.2} := hab
  simpa only [Measure.dirac_apply_of_mem hmem] using
    measure_le_ennrealOrderCouplingSup (isCoupling_dirac_dirac a b)

/-- Whenever `¬ a ≤ b` and `{z : E × E | z.1 ≤ z.2}` is measurable,
`ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = 0`. -/
theorem ennrealOrderCouplingSup_dirac_of_not_le {a b : E}
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) (hab : ¬ a ≤ b) :
    ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = 0 := by
  refine nonpos_iff_eq_zero.1 <| ennrealOrderCouplingSup_le fun π hπ ↦ ?_
  rw [hπ.eq_dirac, Measure.dirac_apply' (a, b) h_meas]
  simp [hab]

/-- Whenever `a ≤ b`, `orderCouplingSup (Measure.dirac a) (Measure.dirac b) = 1`. -/
@[simp]
theorem orderCouplingSup_dirac_of_le {a b : E} (hab : a ≤ b) :
    orderCouplingSup (Measure.dirac a) (Measure.dirac b) = 1 := by
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_dirac_of_le hab, ENNReal.toReal_one]

/-- Whenever `¬ a ≤ b` and `{z : E × E | z.1 ≤ z.2}` is measurable,
`orderCouplingSup (Measure.dirac a) (Measure.dirac b) = 0`. -/
theorem orderCouplingSup_dirac_of_not_le {a b : E}
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) (hab : ¬ a ≤ b) :
    orderCouplingSup (Measure.dirac a) (Measure.dirac b) = 0 := by
  rw [orderCouplingSup_def, ennrealOrderCouplingSup_dirac_of_not_le h_meas hab,
    ENNReal.toReal_zero]

/-- Formula for `ennrealOrderCouplingSup` of two Dirac measures on a preordered space with
measurable order graph. -/
theorem ennrealOrderCouplingSup_dirac_dirac {a b : E} [Decidable (a ≤ b)]
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    ennrealOrderCouplingSup (Measure.dirac a) (Measure.dirac b) = if a ≤ b then 1 else 0 := by
  split_ifs with hab
  · exact ennrealOrderCouplingSup_dirac_of_le hab
  · exact ennrealOrderCouplingSup_dirac_of_not_le h_meas hab

/-- Formula for `orderCouplingSup` of two Dirac measures on a preordered space with
measurable order graph. -/
theorem orderCouplingSup_dirac_dirac {a b : E} [Decidable (a ≤ b)]
    (h_meas : MeasurableSet {z : E × E | z.1 ≤ z.2}) :
    orderCouplingSup (Measure.dirac a) (Measure.dirac b) = if a ≤ b then 1 else 0 := by
  split_ifs with hab
  · exact orderCouplingSup_dirac_of_le hab
  · exact orderCouplingSup_dirac_of_not_le h_meas hab

end GeneralDirac

/-- Positive Dirac example on `ℝ`: `orderCouplingSup (Measure.dirac 0) (Measure.dirac 1) = 1`. -/
theorem orderCouplingSup_dirac_zero_one_real :
    orderCouplingSup (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = 1 :=
  orderCouplingSup_dirac_of_le (by norm_num)

/-- Reversed Dirac example on `ℝ`: `orderCouplingSup (Measure.dirac 1) (Measure.dirac 0) = 0`. -/
theorem orderCouplingSup_dirac_one_zero_real :
    orderCouplingSup (Measure.dirac (1 : ℝ)) (Measure.dirac 0) = 0 :=
  orderCouplingSup_dirac_of_not_le isClosed_le_prod.measurableSet (by norm_num)

private lemma isProbabilityMeasure_two_point_real (a b : ℝ) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- Non-Dirac positive example on `ℝ`: for `μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_2` and
`ν = 2⁻¹ • δ_1 + 2⁻¹ • δ_3`, `orderCouplingSup μ ν = 1`. -/
theorem orderCouplingSup_two_point_zero_two_one_three :
    orderCouplingSup
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3) = 1 := by
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  set ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_two_point_real 0 2
  set π : Measure (ℝ × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2, 3)
  have hπ : IsCoupling π μ ν :=
    ((isCoupling_dirac_dirac (0 : ℝ) 1).smul 2⁻¹).add ((isCoupling_dirac_dirac 2 3).smul 2⁻¹)
  have hπ_val : π {z : ℝ × ℝ | z.1 ≤ z.2} = 1 := by
    have h01 : ((0, 1) : ℝ × ℝ) ∈ {z : ℝ × ℝ | z.1 ≤ z.2} := by norm_num
    have h23 : ((2, 3) : ℝ × ℝ) ∈ {z : ℝ × ℝ | z.1 ≤ z.2} := by norm_num
    simp [π, Measure.dirac_apply_of_mem h01, Measure.dirac_apply_of_mem h23,
      ENNReal.inv_two_add_inv_two]
  have hsup : ennrealOrderCouplingSup μ ν = 1 :=
    le_antisymm (ennrealOrderCouplingSup_le_one μ ν)
      (hπ_val ▸ measure_le_ennrealOrderCouplingSup hπ)
  rw [orderCouplingSup_def, hsup, ENNReal.toReal_one]

/-- Non-Dirac intermediate example on `ℝ`: reversing `μ = 2⁻¹ • δ_0 + 2⁻¹ • δ_2` and
`ν = 2⁻¹ • δ_1 + 2⁻¹ • δ_3` gives `orderCouplingSup ν μ = 1 / 2` (pairing `1 ≤ 2` while `3` cannot
be paired below `0` or `2`). -/
theorem orderCouplingSup_two_point_one_three_zero_two :
    orderCouplingSup
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3)
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2) = 1 / 2 := by
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  set ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3
  set π : Measure (ℝ × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 2) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (3, 0)
  have hπ : IsCoupling π ν μ := by
    have hadd := ((isCoupling_dirac_dirac (1 : ℝ) (2 : ℝ)).smul 2⁻¹).add
      ((isCoupling_dirac_dirac (3 : ℝ) (0 : ℝ)).smul 2⁻¹)
    simpa only [π, ν, μ, add_comm ((2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ))] using hadd
  have hπ_val : π {z : ℝ × ℝ | z.1 ≤ z.2} = 2⁻¹ := by
    rw [show π {z : ℝ × ℝ | z.1 ≤ z.2} =
        2⁻¹ * Measure.dirac ((1 : ℝ), (2 : ℝ)) {z : ℝ × ℝ | z.1 ≤ z.2} +
          2⁻¹ * Measure.dirac ((3 : ℝ), (0 : ℝ)) {z : ℝ × ℝ | z.1 ≤ z.2} by simp [π],
      Measure.dirac_apply' _ isClosed_le_prod.measurableSet,
      Measure.dirac_apply' _ isClosed_le_prod.measurableSet]
    norm_num
  have hub : ennrealOrderCouplingSup ν μ ≤ 2⁻¹ := by
    refine (ennrealOrderCouplingSup_le_compl_add_upperSet ν μ measurableSet_Ici
      (IsUpperSet.Ici (3 : ℝ))).trans_eq ?_
    rw [compl_Ici]
    simp only [ν, μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Ici]
    norm_num
  have hsup : ennrealOrderCouplingSup ν μ = 2⁻¹ :=
    le_antisymm hub (hπ_val ▸ measure_le_ennrealOrderCouplingSup hπ)
  rw [orderCouplingSup_def, hsup, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- Asymmetry of `orderCouplingSup` on `ℝ`: there exist non-Dirac Borel probability measures `μ`
and `ν` on `ℝ` such that `orderCouplingSup μ ν = 1` whereas `orderCouplingSup ν μ = 1 / 2`. -/
theorem exists_nonDirac_orderCouplingSup_asymmetric_real :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x : ℝ, μ ≠ Measure.dirac x) ∧ (∀ y : ℝ, ν ≠ Measure.dirac y) ∧
      orderCouplingSup μ ν = 1 ∧ orderCouplingSup ν μ = 1 / 2 := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 3
  have hnot_dirac : ∀ {a b : ℝ}, a ≠ b → ∀ x : ℝ,
      (2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b ≠ Measure.dirac x := by
    intro a b hab x heq
    have h1 := congrArg (fun m : Measure ℝ ↦ m {a}) heq
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton a),
      indicator_of_mem (mem_singleton a),
      indicator_of_notMem (mem_singleton_iff.not.2 hab.symm),
      Pi.one_apply, mul_one, mul_zero, add_zero] at h1
    by_cases hxa : x = a
    · subst hxa
      rw [indicator_of_mem (mem_singleton x), Pi.one_apply] at h1
      have hmul := congrArg (2 * ·) h1
      rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one] at hmul
      exact (by norm_num : (1 : ℝ≥0∞) ≠ 2) hmul
    · rw [indicator_of_notMem (mem_singleton_iff.not.2 hxa)] at h1
      exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top h1
  exact ⟨μ, ν, isProbabilityMeasure_two_point_real 0 2, isProbabilityMeasure_two_point_real 1 3,
    hnot_dirac (by norm_num), hnot_dirac (by norm_num),
    orderCouplingSup_two_point_zero_two_one_three,
    orderCouplingSup_two_point_one_three_zero_two⟩

end DiracAndRealWitnesses

end ProbabilityTheory
