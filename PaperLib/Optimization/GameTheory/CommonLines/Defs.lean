/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.OrderClosed

/-!
# Single-OD Congested Common-Lines Transit Networks

This module defines the foundational mathematical objects for the single-origin single-destination
congested common-lines transit assignment model of Chriqui--Robillard, Spiess--Florian,
Cominetti--Correa, and Orlando--Degano--Lotito:

1. **Strategies and network carriers**:
   - `PaperLib.Optimization.CommonLines.Strategy`: nonempty finite subsets of transit lines.
   - `PaperLib.Optimization.CommonLines.TransitNetwork`: a family of lines indexed by `ι`,
     carrying constant in-vehicle travel times `travelTime i`, effective boarding frequency
     functions `freq i`, and saturation flows `satFlow i ∈ [0, ∞]` modeled faithfully in
     `WithTop ℝ` (so `⊤` represents uncapacitated or walking links).
2. **Domain regularity predicates**:
   - `PaperLib.Optimization.CommonLines.IsDomainVal`,
     `PaperLib.Optimization.CommonLines.IsOpenDomainVal`,
     `PaperLib.Optimization.CommonLines.TendstoZeroAtCap`,
     `PaperLib.Optimization.CommonLines.IsCongestedFreq`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.IsCongested`: positivity, continuity,
     strict antitonicity, and boundary vanishing to `0` at saturation flow `satFlow i`.
3. **Strategy probabilities, costs, induced line flows, equilibria, and social optima**:
   - `PaperLib.Optimization.CommonLines.TransitNetwork.strategyFreqSum`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.strategyRate`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.strategyCost`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.minStrategyCost`.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.IsInducedFlow`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.HasHallCapacity`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.inducedFlow`.
   - `PaperLib.Optimization.CommonLines.TransitNetwork.IsUserEquilibrium`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.IsSocialOptimumStrategy`,
     `PaperLib.Optimization.CommonLines.TransitNetwork.IsSocialOptimumLine`.

## Main definitions

* `PaperLib.Optimization.CommonLines.Strategy`,
  `PaperLib.Optimization.CommonLines.TransitNetwork`
* `PaperLib.Optimization.CommonLines.IsDomainVal`,
  `PaperLib.Optimization.CommonLines.IsOpenDomainVal`,
  `PaperLib.Optimization.CommonLines.TendstoZeroAtCap`,
  `PaperLib.Optimization.CommonLines.IsCongestedFreq`
* `PaperLib.Optimization.CommonLines.TransitNetwork.IsCongested`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.IsLineFlowInDomain`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.IsFeasibleLineFlow`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.strategyFreqSum`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.strategyRate`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.strategyCost`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.minStrategyCost`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.IsInducedFlow`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.HasHallCapacity`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.inducedFlow`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.IsFeasibleStrategyFlow`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.strategyTotalCost`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.lineSocialWaitingCost`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.lineTotalCost`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.IsUserEquilibrium`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.IsSocialOptimumStrategy`,
  `PaperLib.Optimization.CommonLines.TransitNetwork.IsSocialOptimumLine`

## References

* R. Cominetti and J. Correa, *Common-lines and passenger assignment in congested transit
  networks*, Transportation Science 35(3) (2001), 250–267, doi:10.1287/trsc.35.3.250.10154.
* T. Roughgarden and É. Tardos, *How bad is selfish routing?*, Journal of the ACM 49(2) (2002),
  236–259, doi:10.1145/506147.506153.
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace PaperLib.Optimization.CommonLines

/-! ### 1. Strategies and Domain Predicates -/

/-- A passenger strategy selects a nonempty finite subset of transit lines from `ι`. -/
abbrev Strategy (ι : Type*) : Type _ := { s : Finset ι // s.Nonempty }

/-- Construct a singleton strategy consisting of a single line `i`. -/
@[expose] def Strategy.singleton {ι : Type*} (i : ι) : Strategy ι :=
  ⟨{i}, Finset.singleton_nonempty i⟩

/-- The grand strategy consisting of all available transit lines. -/
@[expose] def Strategy.all (ι : Type*) [Fintype ι] [Nonempty ι] : Strategy ι :=
  ⟨Finset.univ, Finset.univ_nonempty⟩

@[simp, grind =]
theorem Strategy.singleton_val {ι : Type*} (i : ι) :
    (Strategy.singleton i).1 = ({i} : Finset ι) := rfl

@[simp, grind =]
theorem Strategy.all_val (ι : Type*) [Fintype ι] [Nonempty ι] :
    (Strategy.all ι).1 = (Finset.univ : Finset ι) := rfl

@[expose] instance Strategy.instNonempty {ι : Type*} [Nonempty ι] : Nonempty (Strategy ι) :=
  ⟨Strategy.singleton (Classical.arbitrary ι)⟩

/-- Half-open feasible flow domain `[0, vBar)` for a line with saturation flow
`vBar ∈ [0, ∞]`. -/
@[expose] def IsDomainVal (vBar : WithTop ℝ) (v : ℝ) : Prop :=
  0 ≤ v ∧ (v : WithTop ℝ) < vBar

/-- Definitional expansion of `IsDomainVal`. -/
theorem isDomainVal_def (vBar : WithTop ℝ) (v : ℝ) :
    IsDomainVal vBar v = (0 ≤ v ∧ (v : WithTop ℝ) < vBar) := rfl

@[simp, grind =]
theorem isDomainVal_iff (vBar : WithTop ℝ) (v : ℝ) :
    IsDomainVal vBar v ↔ 0 ≤ v ∧ (v : WithTop ℝ) < vBar := Iff.rfl

/-- Strict open feasible flow domain `(0, vBar)` for a line with saturation flow
`vBar ∈ [0, ∞]`. -/
@[expose] def IsOpenDomainVal (vBar : WithTop ℝ) (v : ℝ) : Prop :=
  0 < v ∧ (v : WithTop ℝ) < vBar

/-- Definitional expansion of `IsOpenDomainVal`. -/
theorem isOpenDomainVal_def (vBar : WithTop ℝ) (v : ℝ) :
    IsOpenDomainVal vBar v = (0 < v ∧ (v : WithTop ℝ) < vBar) := rfl

@[simp, grind =]
theorem isOpenDomainVal_iff (vBar : WithTop ℝ) (v : ℝ) :
    IsOpenDomainVal vBar v ↔ 0 < v ∧ (v : WithTop ℝ) < vBar := Iff.rfl

/-- Zero flow lies in `IsDomainVal vBar` whenever `0 < vBar`. -/
theorem isDomainVal_zero {vBar : WithTop ℝ} (hvBar : 0 < vBar) :
    IsDomainVal vBar 0 :=
  ⟨le_rfl, hvBar⟩

/-- Every open-domain value lies in the half-open flow domain. -/
theorem IsOpenDomainVal.isDomainVal {vBar : WithTop ℝ} {v : ℝ}
    (hv : IsOpenDomainVal vBar v) : IsDomainVal vBar v :=
  ⟨hv.1.le, hv.2⟩

/-- The set `{v : ℝ | IsDomainVal vBar v}` equals `[0, b)` for finite `vBar = b`, and
`[0, ∞)` for `vBar = ⊤`. -/
theorem setOf_isDomainVal_eq_Ico {b : ℝ} :
    {v : ℝ | IsDomainVal (b : WithTop ℝ) v} = Set.Ico 0 b := by
  ext v
  simp [WithTop.coe_lt_coe]

/-- For `vBar = ⊤`, `{v : ℝ | IsDomainVal ⊤ v}` equals `Set.Ici 0`. -/
theorem setOf_isDomainVal_top :
    {v : ℝ | IsDomainVal ⊤ v} = Set.Ici 0 := by
  ext v
  simp [WithTop.coe_lt_top]

/-- For finite `vBar = b`, `{v : ℝ | IsOpenDomainVal (b : WithTop ℝ) v}` equals `Set.Ioo 0 b`. -/
theorem setOf_isOpenDomainVal_eq_Ioo {b : ℝ} :
    {v : ℝ | IsOpenDomainVal (b : WithTop ℝ) v} = Set.Ioo 0 b := by
  ext v
  simp [WithTop.coe_lt_coe]

/-- For `vBar = ⊤`, `{v : ℝ | IsOpenDomainVal ⊤ v}` equals `Set.Ioi 0`. -/
theorem setOf_isOpenDomainVal_top :
    {v : ℝ | IsOpenDomainVal ⊤ v} = Set.Ioi 0 := by
  ext v
  simp [WithTop.coe_lt_top]

/-- Boundary decay `f(v) → 0` as `v` approaches the saturation capacity `vBar` from below
(or as `v → +∞` when `vBar = ⊤`). -/
@[expose] def TendstoZeroAtCap (f : ℝ → ℝ) (vBar : WithTop ℝ) : Prop :=
  match vBar with
  | ⊤ => Filter.Tendsto f Filter.atTop (nhds 0)
  | (b : ℝ) => Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds 0)

/-- Definitional expansion of `TendstoZeroAtCap`. -/
theorem tendstoZeroAtCap_def (f : ℝ → ℝ) (vBar : WithTop ℝ) :
    TendstoZeroAtCap f vBar =
      (match vBar with
      | ⊤ => Filter.Tendsto f Filter.atTop (nhds 0)
      | (b : ℝ) => Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds 0)) := rfl

@[simp, grind =]
theorem tendstoZeroAtCap_top (f : ℝ → ℝ) :
    TendstoZeroAtCap f ⊤ ↔ Filter.Tendsto f Filter.atTop (nhds 0) := Iff.rfl

@[simp, grind =]
theorem tendstoZeroAtCap_coe (f : ℝ → ℝ) (b : ℝ) :
    TendstoZeroAtCap f (b : WithTop ℝ) ↔
      Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds 0) := Iff.rfl

/-- Regularity predicate for a congested line effective frequency function `f` with saturation
flow `vBar ∈ (0, ∞]`: positive, continuous, strictly decreasing on `[0, vBar)`, and decaying to
`0` at `vBar`. -/
@[expose] def IsCongestedFreq (f : ℝ → ℝ) (vBar : WithTop ℝ) : Prop :=
  0 < vBar ∧
  (∀ v, IsDomainVal vBar v → 0 < f v) ∧
  ContinuousOn f {v | IsDomainVal vBar v} ∧
  StrictAntiOn f {v | IsDomainVal vBar v} ∧
  TendstoZeroAtCap f vBar

/-- Definitional expansion of `IsCongestedFreq`. -/
theorem isCongestedFreq_def (f : ℝ → ℝ) (vBar : WithTop ℝ) :
    IsCongestedFreq f vBar =
      (0 < vBar ∧
      (∀ v, IsDomainVal vBar v → 0 < f v) ∧
      ContinuousOn f {v | IsDomainVal vBar v} ∧
      StrictAntiOn f {v | IsDomainVal vBar v} ∧
      TendstoZeroAtCap f vBar) := rfl

@[grind =]
theorem isCongestedFreq_iff (f : ℝ → ℝ) (vBar : WithTop ℝ) :
    IsCongestedFreq f vBar ↔
      0 < vBar ∧
      (∀ v, IsDomainVal vBar v → 0 < f v) ∧
      ContinuousOn f {v | IsDomainVal vBar v} ∧
      StrictAntiOn f {v | IsDomainVal vBar v} ∧
      TendstoZeroAtCap f vBar := Iff.rfl

theorem IsCongestedFreq.satFlow_pos {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) : 0 < vBar := hf.1

theorem IsCongestedFreq.pos {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {v : ℝ} (hv : IsDomainVal vBar v) : 0 < f v := hf.2.1 v hv

theorem IsCongestedFreq.continuousOn {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) : ContinuousOn f {v | IsDomainVal vBar v} := hf.2.2.1

theorem IsCongestedFreq.strictAntiOn {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) : StrictAntiOn f {v | IsDomainVal vBar v} := hf.2.2.2.1

theorem IsCongestedFreq.tendstoZero {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) : TendstoZeroAtCap f vBar := hf.2.2.2.2

/-- Every point `v ∈ [0, vBar)` with `0 < vBar` satisfies `f v ≤ f 0`, with strict inequality
when `0 < v`. -/
theorem IsCongestedFreq.le_zero {f : ℝ → ℝ} {vBar : WithTop ℝ}
    (hf : IsCongestedFreq f vBar) {v : ℝ} (hv : IsDomainVal vBar v) : f v ≤ f 0 :=
  hf.strictAntiOn.antitoneOn (isDomainVal_zero hf.satFlow_pos) hv hv.1

/-! ### 2. Single-OD Transit Networks and Cost Functionals -/

/-- A single-OD common-lines transit network over a line index type `ι`, specifying constant
in-vehicle travel times `travelTime i`, effective boarding frequency functions `freq i`, and
line saturation flows `satFlow i ∈ [0, ∞]`. -/
@[ext]
structure TransitNetwork (ι : Type*) where
  /-- Constant in-vehicle travel time `t_i` on line `i`. -/
  travelTime : ι → ℝ
  /-- Effective boarding frequency function `f_i(v_i)` as a function of boarding flow `v_i`. -/
  freq : ι → ℝ → ℝ
  /-- Saturation flow `\bar{v}_i ∈ [0, ∞]` (`⊤` represents an uncapacitated link). -/
  satFlow : ι → WithTop ℝ

namespace TransitNetwork

section General
variable {ι : Type*} (net : TransitNetwork ι)

/-- Line-by-line congested frequency regularity for a `TransitNetwork`: every line frequency
satisfies `IsCongestedFreq (net.freq i) (net.satFlow i)`. -/
@[expose] def IsCongested : Prop :=
  ∀ i, IsCongestedFreq (net.freq i) (net.satFlow i)

/-- Definitional expansion of `TransitNetwork.IsCongested`. -/
theorem isCongested_def :
    net.IsCongested = (∀ i, IsCongestedFreq (net.freq i) (net.satFlow i)) := rfl

@[grind =]
theorem isCongested_iff :
    net.IsCongested ↔ ∀ i, IsCongestedFreq (net.freq i) (net.satFlow i) := Iff.rfl

/-- Nonnegativity of in-vehicle travel times `t_i ≥ 0` across all lines. -/
@[expose] def HasNonnegTravelTime : Prop :=
  ∀ i, 0 ≤ net.travelTime i

/-- Definitional expansion of `TransitNetwork.HasNonnegTravelTime`. -/
theorem hasNonnegTravelTime_def :
    net.HasNonnegTravelTime = (∀ i, 0 ≤ net.travelTime i) := rfl

@[grind =]
theorem hasNonnegTravelTime_iff :
    net.HasNonnegTravelTime ↔ ∀ i, 0 ≤ net.travelTime i := Iff.rfl

/-- Domain membership of a line-flow vector `v : ι → ℝ`: `0 ≤ v i` and `v i < satFlow i`
for every line `i`. -/
@[expose] def IsLineFlowInDomain (v : ι → ℝ) : Prop :=
  ∀ i, IsDomainVal (net.satFlow i) (v i)

/-- Definitional expansion of `TransitNetwork.IsLineFlowInDomain`. -/
theorem isLineFlowInDomain_def (v : ι → ℝ) :
    net.IsLineFlowInDomain v = (∀ i, IsDomainVal (net.satFlow i) (v i)) := rfl

@[grind =]
theorem isLineFlowInDomain_iff (v : ι → ℝ) :
    net.IsLineFlowInDomain v ↔ ∀ i, 0 ≤ v i ∧ (v i : WithTop ℝ) < net.satFlow i := Iff.rfl

/-- Zero line flow lies in the domain of every congested network. -/
theorem isLineFlowInDomain_zero (hnet : net.IsCongested) :
    net.IsLineFlowInDomain 0 :=
  fun i ↦ isDomainVal_zero (hnet i).satFlow_pos

/-- Combined frequency `\sum_{i \in s} f_i(v_i)` of a strategy `s` under line flow `v`. -/
@[expose] def strategyFreqSum (v : ι → ℝ) (s : Strategy ι) : ℝ :=
  ∑ i ∈ s.1, net.freq i (v i)

/-- Definitional expansion of `strategyFreqSum`. -/
theorem strategyFreqSum_def (v : ι → ℝ) (s : Strategy ι) :
    net.strategyFreqSum v s = ∑ i ∈ s.1, net.freq i (v i) := rfl

/-- Mean waiting time `\tau_s(v) = (\sum_{i \in s} f_i(v_i))⁻¹` of strategy `s`. -/
@[expose] noncomputable def strategyRate (v : ι → ℝ) (s : Strategy ι) : ℝ :=
  (net.strategyFreqSum v s)⁻¹

/-- Definitional expansion of `strategyRate`. -/
theorem strategyRate_def (v : ι → ℝ) (s : Strategy ι) :
    net.strategyRate v s = (net.strategyFreqSum v s)⁻¹ := rfl

/-- Positivity of the combined strategy frequency `\sum_{i \in s} f_i(v_i) > 0` for any
domain-feasible line flow `v`. -/
theorem strategyFreqSum_pos (hnet : net.IsCongested) {v : ι → ℝ} (hv : net.IsLineFlowInDomain v)
    (s : Strategy ι) : 0 < net.strategyFreqSum v s :=
  Finset.sum_pos (fun i _ ↦ (hnet i).pos (hv i)) s.2

/-- Positivity of the strategy waiting time `\tau_s(v) > 0` for any domain-feasible `v`. -/
theorem strategyRate_pos (hnet : net.IsCongested) {v : ι → ℝ} (hv : net.IsLineFlowInDomain v)
    (s : Strategy ι) : 0 < net.strategyRate v s :=
  inv_pos.mpr (net.strategyFreqSum_pos hnet hv s)

/-- Expected transit time `T_s(v) = (1 + \sum_{i \in s} t_i f_i(v_i)) / \sum_{i \in s} f_i(v_i)`
of strategy `s` at line flow `v`. -/
@[expose] noncomputable def strategyCost (v : ι → ℝ) (s : Strategy ι) : ℝ :=
  (1 + ∑ i ∈ s.1, net.travelTime i * net.freq i (v i)) / net.strategyFreqSum v s

/-- Definitional expansion of `strategyCost`. -/
theorem strategyCost_def (v : ι → ℝ) (s : Strategy ι) :
    net.strategyCost v s =
      (1 + ∑ i ∈ s.1, net.travelTime i * net.freq i (v i)) / net.strategyFreqSum v s := rfl

/-- Equivalent sum-of-waiting-plus-in-vehicle form of `strategyCost`. -/
theorem strategyCost_eq_rate_add (v : ι → ℝ) (s : Strategy ι) :
    net.strategyCost v s =
      net.strategyRate v s +
        (∑ i ∈ s.1, net.travelTime i * net.freq i (v i)) * net.strategyRate v s := by
  simp only [strategyCost_def, strategyRate_def, div_eq_mul_inv, add_mul, one_mul]

end General

section FiniteNetwork
variable {ι : Type*} [Fintype ι] (net : TransitNetwork ι)

/-- Feasibility of a line-flow vector `v` for total demand `x`: domain membership plus flow
conservation `\sum_i v_i = x`. -/
@[expose] def IsFeasibleLineFlow (x : ℝ) (v : ι → ℝ) : Prop :=
  net.IsLineFlowInDomain v ∧ ∑ i, v i = x

/-- Definitional expansion of `IsFeasibleLineFlow`. -/
theorem isFeasibleLineFlow_def (x : ℝ) (v : ι → ℝ) :
    net.IsFeasibleLineFlow x v = (net.IsLineFlowInDomain v ∧ ∑ i, v i = x) := rfl

@[grind =]
theorem isFeasibleLineFlow_iff (x : ℝ) (v : ι → ℝ) :
    net.IsFeasibleLineFlow x v ↔ net.IsLineFlowInDomain v ∧ ∑ i, v i = x := Iff.rfl

/-- Total network saturation capacity `\sum_i \bar{v}_i ∈ [0, ∞]`. -/
@[expose] def totalSatFlow : WithTop ℝ :=
  ∑ i, net.satFlow i

/-- Definitional expansion of `totalSatFlow`. -/
theorem totalSatFlow_def : net.totalSatFlow = ∑ i, net.satFlow i := rfl

/-- Positivity of `totalSatFlow` when `ι` is nonempty and the network is congested. -/
theorem totalSatFlow_pos [Nonempty ι] (hnet : net.IsCongested) :
    0 < net.totalSatFlow := by
  classical
  let i0 := Classical.arbitrary ι
  have hle : net.satFlow i0 ≤ net.totalSatFlow := by
    rw [totalSatFlow_def]
    exact Finset.single_le_sum (f := net.satFlow) (fun j _ ↦ (hnet j).satFlow_pos.le)
      (Finset.mem_univ i0)
  exact lt_of_lt_of_le (hnet i0).satFlow_pos hle

/-- Minimum expected strategy cost `\widehat{T}(v) = \min_{s \in \mathcal{S}} T_s(v)`. -/
@[expose] noncomputable def minStrategyCost [Nonempty ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : Strategy ι ↦ net.strategyCost v s)

/-- Definitional expansion of `minStrategyCost`. -/
theorem minStrategyCost_def [Nonempty ι] (v : ι → ℝ) :
    net.minStrategyCost v =
      Finset.univ.inf' Finset.univ_nonempty (fun s : Strategy ι ↦ net.strategyCost v s) := rfl

/-- Every strategy's cost bounds `minStrategyCost` from above. -/
theorem minStrategyCost_le [Nonempty ι] (v : ι → ℝ) (s : Strategy ι) :
    net.minStrategyCost v ≤ net.strategyCost v s :=
  Finset.inf'_le (fun s : Strategy ι ↦ net.strategyCost v s) (Finset.mem_univ s)

/-- Existence of a strategy attaining `minStrategyCost`. -/
theorem exists_strategyCost_eq_min [Nonempty ι] (v : ι → ℝ) :
    ∃ s : Strategy ι, net.strategyCost v s = net.minStrategyCost v := by
  obtain ⟨s, _, hs⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s : Strategy ι ↦ net.strategyCost v s)
  exact ⟨s, hs.symm⟩

/-- Total line-level social waiting cost `\max_i (v_i / f_i(v_i))`. -/
@[expose] noncomputable def lineSocialWaitingCost [Nonempty ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i / net.freq i (v i))

/-- Definitional expansion of `lineSocialWaitingCost`. -/
theorem lineSocialWaitingCost_def [Nonempty ι] (v : ι → ℝ) :
    net.lineSocialWaitingCost v =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v i / net.freq i (v i)) := rfl

/-- Line-level upper bound `v i / f_i(v_i) ≤ lineSocialWaitingCost net v`. -/
theorem div_le_lineSocialWaitingCost [Nonempty ι] (v : ι → ℝ) (i : ι) :
    v i / net.freq i (v i) ≤ net.lineSocialWaitingCost v :=
  Finset.le_sup' (fun j ↦ v j / net.freq j (v j)) (Finset.mem_univ i)

/-- Nonnegativity of `lineSocialWaitingCost` on any domain-feasible line flow. -/
theorem lineSocialWaitingCost_nonneg [Nonempty ι] (hnet : net.IsCongested) {v : ι → ℝ}
    (hv : net.IsLineFlowInDomain v) : 0 ≤ net.lineSocialWaitingCost v := by
  let i0 := Classical.arbitrary ι
  have h0 : 0 ≤ v i0 / net.freq i0 (v i0) :=
    div_nonneg (hv i0).1 ((hnet i0).pos (hv i0)).le
  exact h0.trans (net.div_le_lineSocialWaitingCost v i0)

/-- Line-level total social cost `\sum_i t_i v_i + \max_i (v_i / f_i(v_i))`. -/
@[expose] noncomputable def lineTotalCost [Nonempty ι] (v : ι → ℝ) : ℝ :=
  ∑ i, net.travelTime i * v i + net.lineSocialWaitingCost v

/-- Definitional expansion of `lineTotalCost`. -/
theorem lineTotalCost_def [Nonempty ι] (v : ι → ℝ) :
    net.lineTotalCost v = ∑ i, net.travelTime i * v i + net.lineSocialWaitingCost v := rfl

/-- Social optimum predicate in line flows: a feasible line flow `v` for demand `x` minimizing
`lineTotalCost` among all feasible line flows for demand `x`. -/
@[expose] def IsSocialOptimumLine [Nonempty ι] (x : ℝ) (v : ι → ℝ) : Prop :=
  net.IsFeasibleLineFlow x v ∧
    ∀ v', net.IsFeasibleLineFlow x v' → net.lineTotalCost v ≤ net.lineTotalCost v'

/-- Definitional expansion of `IsSocialOptimumLine`. -/
theorem isSocialOptimumLine_def [Nonempty ι] (x : ℝ) (v : ι → ℝ) :
    net.IsSocialOptimumLine x v =
      (net.IsFeasibleLineFlow x v ∧
        ∀ v', net.IsFeasibleLineFlow x v' → net.lineTotalCost v ≤ net.lineTotalCost v') := rfl

@[grind =]
theorem isSocialOptimumLine_iff [Nonempty ι] (x : ℝ) (v : ι → ℝ) :
    net.IsSocialOptimumLine x v ↔
      net.IsFeasibleLineFlow x v ∧
        ∀ v', net.IsFeasibleLineFlow x v' → net.lineTotalCost v ≤ net.lineTotalCost v' := Iff.rfl

end FiniteNetwork

section InducedFlow
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (net : TransitNetwork ι)

/-- Induced-flow fixed-point equation relating strategy flows `h : Strategy ι → ℝ` and
domain-feasible line flows `v : ι → ℝ`. -/
@[expose] def IsInducedFlow (h : Strategy ι → ℝ) (v : ι → ℝ) : Prop :=
  net.IsLineFlowInDomain v ∧
    ∀ i, v i = ∑ s : Strategy ι,
      if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0

/-- Definitional expansion of `IsInducedFlow`. -/
theorem isInducedFlow_def (h : Strategy ι → ℝ) (v : ι → ℝ) :
    net.IsInducedFlow h v =
      (net.IsLineFlowInDomain v ∧
        ∀ i, v i = ∑ s : Strategy ι,
          if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0) := rfl

@[grind =]
theorem isInducedFlow_iff (h : Strategy ι → ℝ) (v : ι → ℝ) :
    net.IsInducedFlow h v ↔
      net.IsLineFlowInDomain v ∧
      ∀ i, v i = ∑ s : Strategy ι,
        if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0 := Iff.rfl

/-- Hall-type capacity condition on a nonnegative strategy flow `h`: for every nonempty subset
`U` of lines, the flow assigned to strategies contained in `U` is strictly below the combined
saturation flow of `U`. -/
@[expose] def HasHallCapacity (h : Strategy ι → ℝ) : Prop :=
  ∀ U : Finset ι, U.Nonempty →
    ((∑ s : Strategy ι, if s.1 ⊆ U then h s else 0 : ℝ) : WithTop ℝ) <
      ∑ i ∈ U, net.satFlow i

/-- Definitional expansion of `HasHallCapacity`. -/
theorem hasHallCapacity_def (h : Strategy ι → ℝ) :
    net.HasHallCapacity h =
      (∀ U : Finset ι, U.Nonempty →
        ((∑ s : Strategy ι, if s.1 ⊆ U then h s else 0 : ℝ) : WithTop ℝ) <
          ∑ i ∈ U, net.satFlow i) := rfl

@[grind =]
theorem hasHallCapacity_iff (h : Strategy ι → ℝ) :
    net.HasHallCapacity h ↔
      ∀ U : Finset ι, U.Nonempty →
        ((∑ s : Strategy ι, if s.1 ⊆ U then h s else 0 : ℝ) : WithTop ℝ) <
          ∑ i ∈ U, net.satFlow i := Iff.rfl

/-- Flow conservation for any induced line flow: `\sum_i v_i = \sum_s h_s`. -/
theorem IsInducedFlow.sum_eq (hnet : net.IsCongested) {h : Strategy ι → ℝ} {v : ι → ℝ}
    (hind : net.IsInducedFlow h v) :
    ∑ i, v i = ∑ s : Strategy ι, h s := by
  calc
    ∑ i, v i = ∑ i, ∑ s : Strategy ι,
        if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ hind.2 i
    _ = ∑ s : Strategy ι, ∑ i,
        if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0 :=
          Finset.sum_comm
    _ = ∑ s : Strategy ι, h s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [← Finset.mul_sum]
          have hpos := ne_of_gt (net.strategyFreqSum_pos hnet hind.1 s)
          rw [← Finset.sum_mul, strategyRate_def, ← strategyFreqSum_def]
          rw [mul_inv_cancel₀ hpos, mul_one]

/-- Every nonnegative strategy flow with an induced line flow satisfies `HasHallCapacity`. -/
theorem IsInducedFlow.hasHallCapacity {h : Strategy ι → ℝ} {v : ι → ℝ}
    (hh : ∀ s, 0 ≤ h s) (hnet : net.IsCongested) (hind : net.IsInducedFlow h v) :
    net.HasHallCapacity h := by
  classical
  intro U hUne
  have hle : ∑ s : Strategy ι, (if s.1 ⊆ U then h s else 0) ≤ ∑ i ∈ U, v i := by
    have hs1 :
        ∑ s : Strategy ι, (if s.1 ⊆ U then h s else 0) =
          ∑ s : Strategy ι,
            if s.1 ⊆ U then
              ∑ i ∈ s.1, h s * (net.freq i (v i) * net.strategyRate v s)
            else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs with hsU
      · rw [← Finset.mul_sum, ← Finset.sum_mul, strategyRate_def, ← strategyFreqSum_def]
        rw [mul_inv_cancel₀ (ne_of_gt (net.strategyFreqSum_pos hnet hind.1 s)), mul_one]
      · rfl
    rw [hs1]
    have hs2 :
        ∀ s : Strategy ι,
          (if s.1 ⊆ U then
              ∑ i ∈ s.1, h s * (net.freq i (v i) * net.strategyRate v s)
            else 0) ≤
            ∑ i ∈ U,
              if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0 := by
      intro s
      have hterm : ∀ i, 0 ≤ h s * (net.freq i (v i) * net.strategyRate v s) := fun i ↦
        mul_nonneg (hh s)
          (mul_nonneg ((hnet i).pos (hind.1 i)).le (net.strategyRate_pos hnet hind.1 s).le)
      split_ifs with hsU
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsU]
      · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hterm i; exact le_rfl]
    calc
      ∑ s : Strategy ι,
          (if s.1 ⊆ U then ∑ i ∈ s.1, h s * (net.freq i (v i) * net.strategyRate v s) else 0) ≤
        ∑ s : Strategy ι, ∑ i ∈ U,
          (if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0) :=
            Finset.sum_le_sum fun s _ ↦ hs2 s
      _ = ∑ i ∈ U, ∑ s : Strategy ι,
          (if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0) :=
            Finset.sum_comm
      _ = ∑ i ∈ U, v i := Finset.sum_congr rfl fun i _ ↦ (hind.2 i).symm
  have hlt : ((∑ i ∈ U, v i : ℝ) : WithTop ℝ) < ∑ i ∈ U, net.satFlow i := by
    have hsum_lt : ∀ S : Finset ι, S.Nonempty → (∀ i ∈ S, (v i : WithTop ℝ) < net.satFlow i) →
        ((∑ i ∈ S, v i : ℝ) : WithTop ℝ) < ∑ i ∈ S, net.satFlow i := by
      intro S hSne hS
      induction S using Finset.induction_on with
      | empty => simp at hSne
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add]
        have ha_lt := hS a (Finset.mem_insert_self a S)
        rcases S.eq_empty_or_nonempty with rfl | hS_ne
        · simpa using ha_lt
        · have hS_lt := ih hS_ne (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj))
          cases hb : net.satFlow a with
          | top => simp [WithTop.coe_lt_top]
          | coe b =>
            rw [hb] at ha_lt
            have hab : v a < b := WithTop.coe_lt_coe.mp ha_lt
            cases hs : ∑ i ∈ S, net.satFlow i with
            | top => simp [WithTop.coe_lt_top]
            | coe s =>
              rw [hs] at hS_lt
              have hvs : ∑ i ∈ S, v i < s := WithTop.coe_lt_coe.mp hS_lt
              rw [← WithTop.coe_add, ← WithTop.coe_add]
              exact WithTop.coe_lt_coe.mpr (add_lt_add hab hvs)
    exact hsum_lt U hUne (fun i _ ↦ (hind.1 i).2)
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) hlt

/-- Canonical induced line-flow map `v(h)` associated with a strategy flow `h`, returning `0` when
no induced line flow exists in domain. -/
noncomputable def inducedFlow (h : Strategy ι → ℝ) : ι → ℝ := by
  classical
  exact if hEx : ∃ v, net.IsInducedFlow h v then Classical.choose hEx else 0

/-- Fallback specification: when no domain-feasible line flow is induced by `h`,
`net.inducedFlow h = 0`. -/
theorem inducedFlow_eq_zero_of_not_exists {h : Strategy ι → ℝ}
    (hEx : ¬ ∃ v, net.IsInducedFlow h v) :
    net.inducedFlow h = 0 := by
  classical
  simp only [inducedFlow, hEx, ↓reduceDIte]

/-- Definitional specification: whenever an induced line flow exists, `net.inducedFlow h`
satisfies `net.IsInducedFlow h`. -/
theorem isInducedFlow_inducedFlow {h : Strategy ι → ℝ} (hEx : ∃ v, net.IsInducedFlow h v) :
    net.IsInducedFlow h (net.inducedFlow h) := by
  classical
  simp only [inducedFlow, hEx, ↓reduceDIte]
  exact Classical.choose_spec hEx

/-- Feasibility predicate for a strategy flow `h : Strategy ι → ℝ` serving total demand `x`:
nonnegativity, total flow conservation `\sum_s h_s = x`, and existence of an induced line flow in
domain. -/
@[expose] def IsFeasibleStrategyFlow (x : ℝ) (h : Strategy ι → ℝ) : Prop :=
  (∀ s, 0 ≤ h s) ∧ ∑ s : Strategy ι, h s = x ∧ ∃ v, net.IsInducedFlow h v

/-- Definitional expansion of `IsFeasibleStrategyFlow`. -/
theorem isFeasibleStrategyFlow_def (x : ℝ) (h : Strategy ι → ℝ) :
    net.IsFeasibleStrategyFlow x h =
      ((∀ s, 0 ≤ h s) ∧ ∑ s : Strategy ι, h s = x ∧ ∃ v, net.IsInducedFlow h v) := rfl

@[grind =]
theorem isFeasibleStrategyFlow_iff (x : ℝ) (h : Strategy ι → ℝ) :
    net.IsFeasibleStrategyFlow x h ↔
      (∀ s, 0 ≤ h s) ∧ ∑ s : Strategy ι, h s = x ∧ ∃ v, net.IsInducedFlow h v := Iff.rfl

/-- Total social cost `SC(h) = \sum_{s \in \mathcal{S}} h_s T_s(v(h))` of a strategy flow `h`. -/
@[expose] noncomputable def strategyTotalCost (h : Strategy ι → ℝ) : ℝ :=
  ∑ s : Strategy ι, h s * net.strategyCost (net.inducedFlow h) s

/-- Definitional expansion of `strategyTotalCost`. -/
theorem strategyTotalCost_def (h : Strategy ι → ℝ) :
    net.strategyTotalCost h = ∑ s : Strategy ι, h s * net.strategyCost (net.inducedFlow h) s := rfl

/-- User equilibrium (Wardrop equilibrium) predicate: a feasible strategy flow `h` for demand `x`
assigning positive flow only to strategies of minimal expected transit time `\widehat{T}(v(h))`. -/
@[expose] def IsUserEquilibrium [Nonempty ι] (x : ℝ) (h : Strategy ι → ℝ) : Prop :=
  net.IsFeasibleStrategyFlow x h ∧
    ∀ s, 0 < h s → net.strategyCost (net.inducedFlow h) s = net.minStrategyCost (net.inducedFlow h)

/-- Definitional expansion of `IsUserEquilibrium`. -/
theorem isUserEquilibrium_def [Nonempty ι] (x : ℝ) (h : Strategy ι → ℝ) :
    net.IsUserEquilibrium x h =
      (net.IsFeasibleStrategyFlow x h ∧
        ∀ s, 0 < h s →
          net.strategyCost (net.inducedFlow h) s = net.minStrategyCost (net.inducedFlow h)) := rfl

@[grind =]
theorem isUserEquilibrium_iff [Nonempty ι] (x : ℝ) (h : Strategy ι → ℝ) :
    net.IsUserEquilibrium x h ↔
      net.IsFeasibleStrategyFlow x h ∧
        ∀ s, 0 < h s →
          net.strategyCost (net.inducedFlow h) s = net.minStrategyCost (net.inducedFlow h) :=
  Iff.rfl

/-- Social optimum predicate in strategy flows: a feasible strategy flow `h` for demand `x`
minimizing `strategyTotalCost` among all feasible strategy flows for demand `x`. -/
@[expose] def IsSocialOptimumStrategy (x : ℝ) (h : Strategy ι → ℝ) : Prop :=
  net.IsFeasibleStrategyFlow x h ∧
    ∀ h', net.IsFeasibleStrategyFlow x h' → net.strategyTotalCost h ≤ net.strategyTotalCost h'

/-- Definitional expansion of `IsSocialOptimumStrategy`. -/
theorem isSocialOptimumStrategy_def (x : ℝ) (h : Strategy ι → ℝ) :
    net.IsSocialOptimumStrategy x h =
      (net.IsFeasibleStrategyFlow x h ∧
        ∀ h', net.IsFeasibleStrategyFlow x h' →
          net.strategyTotalCost h ≤ net.strategyTotalCost h') := rfl

@[grind =]
theorem isSocialOptimumStrategy_iff (x : ℝ) (h : Strategy ι → ℝ) :
    net.IsSocialOptimumStrategy x h ↔
      net.IsFeasibleStrategyFlow x h ∧
        ∀ h', net.IsFeasibleStrategyFlow x h' →
          net.strategyTotalCost h ≤ net.strategyTotalCost h' := Iff.rfl

/-- Total expected strategy cost decomposed into in-vehicle travel time plus total strategy
waiting times `\sum_s h_s \tau_s(v)`. -/
theorem strategyTotalCost_eq_sum_rate_add_travel {h : Strategy ι → ℝ}
    {v : ι → ℝ} (hind : net.IsInducedFlow h v) (heq : net.inducedFlow h = v) :
    net.strategyTotalCost h =
      (∑ s : Strategy ι, h s * net.strategyRate v s) + ∑ i, net.travelTime i * v i := by
  classical
  have h1 :
      net.strategyTotalCost h =
        ∑ s : Strategy ι, h s *
          (net.strategyRate v s + (∑ i ∈ s.1, net.travelTime i * net.freq i (v i)) *
            net.strategyRate v s) := by
    rw [strategyTotalCost_def, heq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [net.strategyCost_eq_rate_add v s]
  rw [h1]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  have hswap :
      ∑ s : Strategy ι, h s * ((∑ i ∈ s.1, net.travelTime i * net.freq i (v i)) *
          net.strategyRate v s) =
        ∑ s : Strategy ι, ∑ i ∈ s.1,
          net.travelTime i * (h s * (net.freq i (v i) * net.strategyRate v s)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hswap]
  calc
    ∑ s : Strategy ι, ∑ i ∈ s.1,
        net.travelTime i * (h s * (net.freq i (v i) * net.strategyRate v s)) =
      ∑ s : Strategy ι, ∑ i : ι,
        if i ∈ s.1 then net.travelTime i * (h s * (net.freq i (v i) * net.strategyRate v s))
        else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ i : ι, ∑ s : Strategy ι,
        if i ∈ s.1 then net.travelTime i * (h s * (net.freq i (v i) * net.strategyRate v s))
        else 0 := Finset.sum_comm
    _ = ∑ i : ι, net.travelTime i *
        ∑ s : Strategy ι,
          if i ∈ s.1 then h s * (net.freq i (v i) * net.strategyRate v s) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    _ = ∑ i : ι, net.travelTime i * v i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [← hind.2 i]

end InducedFlow

end TransitNetwork

end PaperLib.Optimization.CommonLines
