module

public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Topology.MetricSpace.Snowflaking
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Cauchy

/-!
# Sub-Unit and General $L^p$-Wasserstein Metric Geometry via Snowflaking

Extends `MeasureTheory.generalWassersteinEDist` across the full exponent range $p \in (0, \infty)$
into a complete metric geometry on anchored finite-distance components, unifying the sub-unit
regime $0 < p \le 1$ (via `Metric.Snowflaking` reduction to $W_1$) with the super-unit regime
$1 \le p$ (via `TauCeti.WassersteinComponent`).

## Main declarations

- `MeasureTheory.generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking`: snowflaking bridge
  identifying `generalWassersteinEDist p` ($0 < p \le 1$) with `TauCeti.wassersteinEDist 1` on
  `Metric.Snowflaking X p`.
- `MeasureTheory.generalWassersteinEDist_triangle`,
  `MeasureTheory.generalWassersteinEDist_ne_top_trans`,
  `MeasureTheory.generalWassersteinEDist_eq_zero_iff`,
  `MeasureTheory.generalWassersteinEDist_dirac_left_rpow_max_one`,
  `MeasureTheory.generalWassersteinEDist_dirac_right_rpow_max_one`,
  `MeasureTheory.generalWassersteinEDist_mono_of_one_le`,
  `MeasureTheory.generalWassersteinEDist_le_of_le_mul_lintegral`,
  `MeasureTheory.generalWassersteinEDist_le_of_le_mul_lintegral_of_ne_zero`:
  metric axioms, Dirac moment identities, exponent monotonicity, and coupling contraction bounds
  for `generalWassersteinEDist` across all $p > 0$.
- `MeasureTheory.GeneralWassersteinComponent`: subtype of probability measures at finite
  `generalWassersteinEDist p` distance from an anchor `μ₀`, with full constructor/coercion API
  (`mk`, `toProbabilityMeasure`, `toProbabilityMeasure_injective`, `ext`, `coe_mk`,
  `generalWassersteinEDist_anchor_ne_top`, `mk_coe`, `anchor`, `instNonempty`),
  `instPseudoEMetricSpace`, `instPseudoMetricSpace`, `isometryEquivOfMem`, `instMetricSpace`,
  `isometryEquivWassersteinComponent`, `isometryEquivWassersteinComponentSnowflaking`, and
  `instCompleteSpace` for all $p > 0$ (via `IsometryEquiv` to `TauCeti.WassersteinComponent`).
- Witnesses on `ℝ`: `MeasureTheory.exists_ne_generalWassersteinComponent_half`,
  `MeasureTheory.exists_ne_generalWassersteinComponent_two`,
  `MeasureTheory.generalWassersteinEDist_one_dirac_zero_cauchy_eq_top`,
  `MeasureTheory.generalWassersteinEDist_one_cauchy_zero_one_ne_top`.
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Snowflaking bridge for `0 < p ≤ 1` -/

section SnowflakingBridge

private lemma standardBorelSpace_snowflaking {X : Type*} [t₀ : TopologicalSpace X]
    [mX : MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) [mY : MeasurableSpace (Metric.Snowflaking X p hp hp1)]
    [hBY : BorelSpace (Metric.Snowflaking X p hp hp1)] :
    StandardBorelSpace (Metric.Snowflaking X p hp hp1) := by
  let Y := Metric.Snowflaking X p hp hp1
  let e : Y ≃ᵐ X :=
    (Metric.Snowflaking.homeomorph (X := X) (α := p)
      (hα₀ := hp) (hα₁ := hp1)).toMeasurableEquiv
  have hmY_comap : mY = mX.comap Metric.Snowflaking.ofSnowflaking := by
    ext s
    refine ⟨fun hs ↦ ?_, fun ⟨t, ht, hts⟩ ↦ ?_⟩
    · refine ⟨e.symm ⁻¹' s, e.symm.measurable hs, ?_⟩
      ext y
      change e.symm (e y) ∈ s ↔ y ∈ s
      simp
    · rw [← hts]
      exact e.measurable ht
  let τX := upgradeStandardBorel X
  let tPol : TopologicalSpace Y :=
    τX.toTopologicalSpace.induced
      (Metric.Snowflaking.ofSnowflaking (X := X) (α := p) (hα₀ := hp) (hα₁ := hp1))
  have hPolY : @PolishSpace Y tPol :=
    @Equiv.polishSpace_induced Y X τX.toTopologicalSpace τX.toPolishSpace
      Metric.Snowflaking.ofSnowflaking
  have hmY_eq : mY = @borel Y tPol := by
    calc mY
        = mX.comap Metric.Snowflaking.ofSnowflaking := hmY_comap
      _ = (@borel X τX.toTopologicalSpace).comap Metric.Snowflaking.ofSnowflaking := by
          rw [eq_borel_upgradeStandardBorel X]
      _ = @borel Y tPol := borel_comap.symm
  exact @standardBorel_of_polish Y mY tPol ⟨hmY_eq⟩ hPolY

/-- **Snowflaking bridge for sub-unit Wasserstein distance**: for `0 < p ≤ 1`,
`generalWassersteinEDist p μ ν` equals `TauCeti.wassersteinEDist 1` of the pushforwards to
`Metric.Snowflaking X p hp hp1`. -/
theorem generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    [MeasurableSpace (Metric.Snowflaking X p hp hp1)]
    [BorelSpace (Metric.Snowflaking X p hp hp1)]
    (μ ν : Measure X) :
    generalWassersteinEDist p μ ν =
      TauCeti.wassersteinEDist 1
        (μ.map (Metric.Snowflaking.homeomorph (X := X) (α := p)
          (hα₀ := hp) (hα₁ := hp1)).symm.toMeasurableEquiv)
        (ν.map (Metric.Snowflaking.homeomorph (X := X) (α := p)
          (hα₀ := hp) (hα₁ := hp1)).symm.toMeasurableEquiv) := by
  let e : X ≃ᵐ Metric.Snowflaking X p hp hp1 :=
    (Metric.Snowflaking.homeomorph (X := X) (α := p)
      (hα₀ := hp) (hα₁ := hp1)).symm.toMeasurableEquiv
  rw [generalWassersteinEDist_eq_transportCost_of_le_one hp1,
    TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    ← TauCeti.transportCost_comp_prodMap e e μ ν]
  refine congrArg (fun c ↦ TauCeti.transportCost c μ ν) (funext fun z ↦ ?_)
  exact (Metric.Snowflaking.edist_toSnowflaking_toSnowflaking (X := X) (α := p)
    (hα₀ := hp) (hα₁ := hp1) z.1 z.2).symm

end SnowflakingBridge

/-! ### 2. Metric axioms, moments, and coupling contraction bounds for all `0 < p` -/

section MetricAxioms

/-- **Triangle inequality** for `generalWassersteinEDist p` for every `0 < p` on a second-countable
standard Borel extended pseudometric space (with finite intermediate measure `ν`). -/
theorem generalWassersteinEDist_triangle
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ} (hp : 0 < p)
    (μ ν : Measure X) [IsFiniteMeasure ν] (ρ : Measure X) :
    generalWassersteinEDist p μ ρ ≤
      generalWassersteinEDist p μ ν + generalWassersteinEDist p ν ρ := by
  rcases le_or_gt 1 p with hp1 | hp1
  · rw [generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp1,
      generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp1,
      generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp1]
    exact TauCeti.wassersteinEDist_triangle measurable_edist (ENNReal.one_le_ofReal.2 hp1) μ ν ρ
  · let Y := Metric.Snowflaking X p hp hp1.le
    let _ : MeasurableSpace Y := borel Y
    let _ : BorelSpace Y := ⟨rfl⟩
    let _ : StandardBorelSpace Y := standardBorelSpace_snowflaking hp hp1.le
    let e : X ≃ᵐ Y :=
      (Metric.Snowflaking.homeomorph (X := X) (α := p) (hα₀ := hp)
        (hα₁ := hp1.le)).symm.toMeasurableEquiv
    rw [generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking hp hp1.le μ ρ,
      generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking hp hp1.le μ ν,
      generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking hp hp1.le ν ρ]
    exact TauCeti.wassersteinEDist_triangle measurable_edist le_rfl (μ.map e) (ν.map e) (ρ.map e)

/-- Transitivity of finite `generalWassersteinEDist p` distance for all `0 < p`. -/
theorem generalWassersteinEDist_ne_top_trans
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ} (hp : 0 < p)
    {μ ν ρ : Measure X} [IsFiniteMeasure ν]
    (hμν : generalWassersteinEDist p μ ν ≠ ⊤)
    (hνρ : generalWassersteinEDist p ν ρ ≠ ⊤) :
    generalWassersteinEDist p μ ρ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hμν, hνρ⟩)
    (generalWassersteinEDist_triangle hp μ ν ρ)

/-- **Measure separation**: on a Polish extended pseudometric space and for every `0 < p`,
`generalWassersteinEDist p μ ν = 0` iff `μ = ν` whenever `μ` is finite. -/
theorem generalWassersteinEDist_eq_zero_iff
    {X : Type*} [PseudoEMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ} (hp : 0 < p) (μ ν : Measure X) [IsFiniteMeasure μ] :
    generalWassersteinEDist p μ ν = 0 ↔ μ = ν := by
  rcases le_or_gt 1 p with hp1 | hp1
  · rw [generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp1]
    exact TauCeti.wassersteinEDist_eq_zero_iff (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top μ ν
  · let Y := Metric.Snowflaking X p hp hp1.le
    let _ : MeasurableSpace Y := borel Y
    let _ : BorelSpace Y := ⟨rfl⟩
    let _ : PolishSpace Y :=
      Equiv.polishSpace_induced (Metric.Snowflaking.ofSnowflaking (X := X) (α := p)
        (hα₀ := hp) (hα₁ := hp1.le))
    let e : X ≃ᵐ Y :=
      (Metric.Snowflaking.homeomorph (X := X) (α := p) (hα₀ := hp)
        (hα₁ := hp1.le)).symm.toMeasurableEquiv
    rw [generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking hp hp1.le μ ν,
      TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top (μ.map e) (ν.map e)]
    exact e.measurableEmbedding.map_injective.eq_iff

/-- **Dirac moment identity (left)** for all `p : ℝ`:
`generalWassersteinEDist p (Measure.dirac x₀) ν ^ max p 1 = ∫⁻ y, edist x₀ y ^ p ∂ν`. -/
theorem generalWassersteinEDist_dirac_left_rpow_max_one
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (p : ℝ) (x₀ : X) (ν : Measure X) [IsProbabilityMeasure ν] :
    generalWassersteinEDist p (Measure.dirac x₀) ν ^ max p 1 =
      ∫⁻ y, edist x₀ y ^ p ∂ν := by
  rw [generalWassersteinEDist_rpow_max_one]
  exact TauCeti.transportCost_dirac_left (measurable_edist.pow_const p) x₀

/-- **Dirac moment identity (right)** for all `p : ℝ`:
`generalWassersteinEDist p μ (Measure.dirac x₀) ^ max p 1 = ∫⁻ x, edist x x₀ ^ p ∂μ`. -/
theorem generalWassersteinEDist_dirac_right_rpow_max_one
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] (p : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] (x₀ : X) :
    generalWassersteinEDist p μ (Measure.dirac x₀) ^ max p 1 =
      ∫⁻ x, edist x x₀ ^ p ∂μ := by
  rw [generalWassersteinEDist_comm, generalWassersteinEDist_dirac_left_rpow_max_one]
  exact lintegral_congr fun x ↦ by rw [edist_comm]

/-- **Exponent monotonicity** for `1 ≤ p ≤ q` when the first marginal is a probability
measure. -/
theorem generalWassersteinEDist_mono_of_one_le
    {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (μ ν : Measure X) [IsProbabilityMeasure μ] :
    generalWassersteinEDist p μ ν ≤ generalWassersteinEDist q μ ν := by
  rw [generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp,
    generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist (hp.trans hpq)]
  exact TauCeti.wassersteinEDist_mono_exponent (ENNReal.ofReal_le_ofReal hpq) μ ν

/-- **Coupling contraction bound** (feasible-coupling form, valid for all finite `c : ℝ≥0∞`
including `c = 0`): if `μ₁, μ₂` admit at least one coupling and every coupling `π` of
`μ₁, μ₂` yields a coupling `π'` of `ν₁, ν₂` with
`∫⁻ z, edist z.1 z.2 ^ p ∂π' ≤ c * ∫⁻ z, edist z.1 z.2 ^ p ∂π`, then
`generalWassersteinEDist p ν₁ ν₂ ≤`
`c ^ (1 / max p 1) * generalWassersteinEDist p μ₁ μ₂`. -/
theorem generalWassersteinEDist_le_of_le_mul_lintegral
    {X Y : Type*} [MeasurableSpace X] [EDist X] [MeasurableSpace Y] [EDist Y]
    {p : ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤) {μ₁ μ₂ : Measure X} {ν₁ ν₂ : Measure Y}
    (hfeas : ∃ π, TauCeti.IsCoupling π μ₁ μ₂)
    (h : ∀ π, TauCeti.IsCoupling π μ₁ μ₂ →
      ∃ π', TauCeti.IsCoupling π' ν₁ ν₂ ∧
        ∫⁻ z, edist z.1 z.2 ^ p ∂π' ≤ c * ∫⁻ z, edist z.1 z.2 ^ p ∂π) :
    generalWassersteinEDist p ν₁ ν₂ ≤
      c ^ (1 / max p 1) * generalWassersteinEDist p μ₁ μ₂ := by
  have hq : 0 ≤ 1 / max p 1 := by positivity
  have hcost : TauCeti.transportCost (fun z : Y × Y ↦ edist z.1 z.2 ^ p) ν₁ ν₂ ≤
      c * TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ₁ μ₂ := by
    by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨π₀, hπ₀⟩ := hfeas
      obtain ⟨π', hπ', hle⟩ := h π₀ hπ₀
      rw [zero_mul] at hle ⊢
      exact (TauCeti.transportCost_le_lintegral hπ' _).trans hle
    · rw [mul_comm c _, ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc)]
      refine TauCeti.le_transportCost fun π hπ ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hc), mul_comm _ c]
      obtain ⟨π', hπ', hle⟩ := h π hπ
      exact (TauCeti.transportCost_le_lintegral hπ' _).trans hle
  calc generalWassersteinEDist p ν₁ ν₂
      = TauCeti.transportCost (fun z : Y × Y ↦ edist z.1 z.2 ^ p) ν₁ ν₂ ^ (1 / max p 1) :=
        generalWassersteinEDist_def p ν₁ ν₂
    _ ≤ (c * TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p) μ₁ μ₂) ^
          (1 / max p 1) := ENNReal.rpow_le_rpow hcost hq
    _ = c ^ (1 / max p 1) * generalWassersteinEDist p μ₁ μ₂ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← generalWassersteinEDist_def]

/-- **Coupling contraction bound** (nonzero finite factor form, requiring no coupling-existence
assumption on `μ₁, μ₂`). -/
theorem generalWassersteinEDist_le_of_le_mul_lintegral_of_ne_zero
    {X Y : Type*} [MeasurableSpace X] [EDist X] [MeasurableSpace Y] [EDist Y]
    {p : ℝ} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    {μ₁ μ₂ : Measure X} {ν₁ ν₂ : Measure Y}
    (h : ∀ π, TauCeti.IsCoupling π μ₁ μ₂ →
      ∃ π', TauCeti.IsCoupling π' ν₁ ν₂ ∧
        ∫⁻ z, edist z.1 z.2 ^ p ∂π' ≤ c * ∫⁻ z, edist z.1 z.2 ^ p ∂π) :
    generalWassersteinEDist p ν₁ ν₂ ≤
      c ^ (1 / max p 1) * generalWassersteinEDist p μ₁ μ₂ := by
  by_cases hfeas : ∃ π, TauCeti.IsCoupling π μ₁ μ₂
  · exact generalWassersteinEDist_le_of_le_mul_lintegral hc hfeas h
  · have htop : generalWassersteinEDist p μ₁ μ₂ = ⊤ := by
      rw [generalWassersteinEDist_def, TauCeti.transportCost_eq_top_of_not_exists_isCoupling hfeas,
        ENNReal.top_rpow_of_pos (by positivity)]
    have hc_rpow : c ^ (1 / max p 1) ≠ 0 := by
      intro hz
      rcases ENNReal.rpow_eq_zero_iff.1 hz with ⟨hzero, _⟩ | ⟨_, hneg⟩
      · exact hc0 hzero
      · exact not_lt_of_ge (by positivity : (0 : ℝ) ≤ 1 / max p 1) hneg
    rw [htop, ENNReal.mul_top hc_rpow]
    exact le_top

end MetricAxioms

/-! ### 3. Anchored finite-distance components for all `0 < p` -/

/-- Probability measures at finite `generalWassersteinEDist p` distance from an anchor `μ₀`,
defined uniformly across all exponents `p > 0` (including the sub-unit regime `0 < p < 1`). -/
def GeneralWassersteinComponent {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (p : ℝ) (μ₀ : ProbabilityMeasure X) : Type _ :=
  {μ : ProbabilityMeasure X //
    generalWassersteinEDist p (μ₀ : Measure X) (μ : Measure X) ≠ ⊤}

namespace GeneralWassersteinComponent

section Basic

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] {p : ℝ}
  {μ₀ : ProbabilityMeasure X}

/-- The element of the component anchored at `μ₀` given by a probability measure at finite
general `p`-Wasserstein distance from `μ₀`. -/
def mk (μ : ProbabilityMeasure X)
    (hμ : generalWassersteinEDist p (μ₀ : Measure X) (μ : Measure X) ≠ ⊤) :
    GeneralWassersteinComponent p μ₀ :=
  ⟨μ, hμ⟩

/-- The probability measure underlying an element of a general Wasserstein component. -/
@[coe]
def toProbabilityMeasure (μ : GeneralWassersteinComponent p μ₀) : ProbabilityMeasure X := μ.1

/-- Canonical coercion from a general Wasserstein component to `ProbabilityMeasure X`. -/
instance : CoeOut (GeneralWassersteinComponent p μ₀) (ProbabilityMeasure X) :=
  ⟨toProbabilityMeasure⟩

/-- The inclusion of a general Wasserstein component into probability measures is injective. -/
theorem toProbabilityMeasure_injective :
    Function.Injective
      (toProbabilityMeasure : GeneralWassersteinComponent p μ₀ → ProbabilityMeasure X) :=
  fun _ _ h ↦ Subtype.ext h

/-- Two elements of a general Wasserstein component are equal iff their probability measures
agree. -/
@[ext]
theorem ext {μ ν : GeneralWassersteinComponent p μ₀}
    (h : (μ : ProbabilityMeasure X) = (ν : ProbabilityMeasure X)) : μ = ν :=
  toProbabilityMeasure_injective h

/-- A general Wasserstein component inherits the Giry measurable structure from
`ProbabilityMeasure`. -/
instance instMeasurableSpace : MeasurableSpace (GeneralWassersteinComponent p μ₀) :=
  inferInstanceAs (MeasurableSpace
    {μ : ProbabilityMeasure X //
      generalWassersteinEDist p (μ₀ : Measure X) (μ : Measure X) ≠ ⊤})

/-- The inclusion of a general Wasserstein component into `ProbabilityMeasure` is measurable. -/
theorem measurable_toProbabilityMeasure :
    Measurable
      (toProbabilityMeasure : GeneralWassersteinComponent p μ₀ → ProbabilityMeasure X) :=
  measurable_subtype_coe

@[simp]
theorem coe_mk (μ : ProbabilityMeasure X) (hμ) :
    toProbabilityMeasure (mk (p := p) (μ₀ := μ₀) μ hμ) = μ :=
  rfl

/-- A measurably varying family of probability measures in an anchored component yields a
measurable map into that component. -/
theorem measurable_mk {Y : Type*} [MeasurableSpace Y] {f : Y → ProbabilityMeasure X}
    (hf : Measurable f)
    (hmem : ∀ y, generalWassersteinEDist p (μ₀ : Measure X) (f y : Measure X) ≠ ⊤) :
    Measurable fun y ↦ mk (f y) (hmem y) :=
  hf.subtype_mk

/-- Every element of `GeneralWassersteinComponent p μ₀` lies at finite
`generalWassersteinEDist p` distance from `μ₀`. -/
theorem generalWassersteinEDist_anchor_ne_top (μ : GeneralWassersteinComponent p μ₀) :
    generalWassersteinEDist p
      (μ₀ : Measure X) ((μ : ProbabilityMeasure X) : Measure X) ≠ ⊤ :=
  μ.2

@[simp]
theorem mk_coe (μ : GeneralWassersteinComponent p μ₀) :
    mk (μ : ProbabilityMeasure X) (generalWassersteinEDist_anchor_ne_top μ) = μ :=
  rfl

/-- The anchor `μ₀` itself as an element of `GeneralWassersteinComponent p μ₀` for `0 < p`. -/
def anchor (hp : 0 < p) : GeneralWassersteinComponent p μ₀ :=
  mk μ₀ (by simp [generalWassersteinEDist_self hp])

@[simp]
theorem coe_anchor (hp : 0 < p) :
    ((anchor (μ₀ := μ₀) hp :
      GeneralWassersteinComponent p μ₀) : ProbabilityMeasure X) = μ₀ :=
  rfl

/-- Every anchored finite-distance Wasserstein component is nonempty, witnessed by its anchor
measure. -/
instance instNonempty [Fact (0 < p)] : Nonempty (GeneralWassersteinComponent p μ₀) :=
  ⟨anchor Fact.out⟩

end Basic

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] {p : ℝ} [Fact (0 < p)]
  {μ₀ : ProbabilityMeasure X}

/-- The canonical extended general $L^p$-Wasserstein pseudoemetric on an anchored component for
every `0 < p`. -/
noncomputable instance instPseudoEMetricSpace :
    PseudoEMetricSpace (GeneralWassersteinComponent p μ₀) :=
  PseudoEMetricSpace.ofEDist
    (fun μ ν ↦ generalWassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X))
    (fun μ ↦ generalWassersteinEDist_self Fact.out ((μ : ProbabilityMeasure X) : Measure X))
    (fun μ ν ↦ generalWassersteinEDist_comm p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X))
    (fun μ ν ρ ↦ generalWassersteinEDist_triangle Fact.out
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X)
      ((ρ : ProbabilityMeasure X) : Measure X))

/-- The extended distance on a general Wasserstein component is `generalWassersteinEDist p` of the
underlying probability measures. -/
@[simp]
theorem edist_def (μ ν : GeneralWassersteinComponent p μ₀) :
    edist μ ν = generalWassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) :=
  rfl

/-- Any two laws in the same anchored component lie at finite `generalWassersteinEDist p`
distance. -/
theorem edist_ne_top (μ ν : GeneralWassersteinComponent p μ₀) : edist μ ν ≠ ⊤ := by
  rw [edist_def]
  have hμ : generalWassersteinEDist p
      ((μ : ProbabilityMeasure X) : Measure X) (μ₀ : Measure X) ≠ ⊤ := by
    rw [generalWassersteinEDist_comm]
    exact generalWassersteinEDist_anchor_ne_top μ
  exact generalWassersteinEDist_ne_top_trans Fact.out hμ
    (generalWassersteinEDist_anchor_ne_top ν)

/-- Every anchored general Wasserstein component carries a real-valued pseudometric for every
`0 < p`. -/
noncomputable instance instPseudoMetricSpace :
    PseudoMetricSpace (GeneralWassersteinComponent p μ₀) :=
  PseudoEMetricSpace.toPseudoMetricSpace edist_ne_top

/-- The real distance on a general Wasserstein component is `generalWassersteinDist p` of the
underlying probability measures. -/
@[simp]
theorem dist_def (μ ν : GeneralWassersteinComponent p μ₀) :
    dist μ ν = generalWassersteinDist p
      ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X) :=
  rfl

/-- Any probability measure `μ₁` at finite `generalWassersteinEDist p` distance from `μ₀`
anchors an isometrically equivalent general Wasserstein component with the same underlying
probability measures. -/
def isometryEquivOfMem {μ₁ : ProbabilityMeasure X}
    (hμ₁ : generalWassersteinEDist p (μ₀ : Measure X) (μ₁ : Measure X) ≠ ⊤) :
    GeneralWassersteinComponent p μ₀ ≃ᵢ GeneralWassersteinComponent p μ₁ where
  toFun μ := mk (μ : ProbabilityMeasure X) (by
    have h10 : generalWassersteinEDist p (μ₁ : Measure X) (μ₀ : Measure X) ≠ ⊤ := by
      rw [generalWassersteinEDist_comm]
      exact hμ₁
    exact generalWassersteinEDist_ne_top_trans Fact.out h10
      (generalWassersteinEDist_anchor_ne_top μ))
  invFun μ := mk (μ : ProbabilityMeasure X)
    (generalWassersteinEDist_ne_top_trans Fact.out hμ₁
      (generalWassersteinEDist_anchor_ne_top μ))
  left_inv _ := ext rfl
  right_inv _ := ext rfl
  isometry_toFun _ _ := rfl

@[simp]
theorem coe_isometryEquivOfMem {μ₁ : ProbabilityMeasure X}
    (hμ₁ : generalWassersteinEDist p (μ₀ : Measure X) (μ₁ : Measure X) ≠ ⊤)
    (μ : GeneralWassersteinComponent p μ₀) :
    (isometryEquivOfMem hμ₁ μ : ProbabilityMeasure X) = (μ : ProbabilityMeasure X) :=
  rfl

end PseudoEMetric

section Metric

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {p : ℝ} [Fact (0 < p)] {μ₀ : ProbabilityMeasure X}

/-- On a Polish metric ground space, `generalWassersteinEDist p` separates probability measures
for every `0 < p`, making `GeneralWassersteinComponent p μ₀` a metric space. -/
noncomputable instance instMetricSpace : MetricSpace (GeneralWassersteinComponent p μ₀) where
  toPseudoMetricSpace := instPseudoMetricSpace
  eq_of_dist_eq_zero {μ ν} h := by
    let _ : PolishSpace X :=
      @instPolishSpaceOfSeparableSpaceOfIsCompletelyMetrizableSpace X _
        TopologicalSpace.SecondCountableTopology.to_separableSpace
        MetricSpace.toIsCompletelyMetrizableSpace
    apply ext
    apply ProbabilityMeasure.toMeasure_injective
    refine (generalWassersteinEDist_eq_zero_iff (Fact.out : 0 < p) _ _).1 ?_
    rw [← edist_def, edist_dist, h]
    simp

end Metric

section Complete

variable {X : Type*} [PseudoMetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] {p : ℝ} [Fact (0 < p)]
  {μ₀ : ProbabilityMeasure X}

/-- For `1 ≤ p`, `GeneralWassersteinComponent p μ₀` is isometrically equivalent to
`TauCeti.WassersteinComponent (ENNReal.ofReal p) μ₀`. -/
def isometryEquivWassersteinComponent (hp1 : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
    GeneralWassersteinComponent p μ₀ ≃ᵢ
      TauCeti.WassersteinComponent (ENNReal.ofReal p) μ₀ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  refine
    { toFun := fun μ ↦ TauCeti.WassersteinComponent.mk (μ : ProbabilityMeasure X) (by
        rw [← generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp1]
        exact μ.generalWassersteinEDist_anchor_ne_top)
      invFun := fun μ ↦ GeneralWassersteinComponent.mk (μ : ProbabilityMeasure X) (by
        rw [generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp1]
        exact μ.wassersteinEDist_anchor_ne_top)
      left_inv := fun μ ↦ ext (by simp)
      right_inv := fun μ ↦ TauCeti.WassersteinComponent.ext (by simp)
      isometry_toFun := fun μ ν ↦ by
        simp [TauCeti.WassersteinComponent.edist_def, edist_def,
          generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist hp1] }

/-- For `0 < p ≤ 1`, `GeneralWassersteinComponent p μ₀` is isometrically equivalent to
`TauCeti.WassersteinComponent 1` over `Metric.Snowflaking X p`. -/
def isometryEquivWassersteinComponentSnowflaking (hp : 0 < p) (hp1 : p ≤ 1)
    [MeasurableSpace (Metric.Snowflaking X p hp hp1)]
    [BorelSpace (Metric.Snowflaking X p hp hp1)]
    [StandardBorelSpace (Metric.Snowflaking X p hp hp1)] :
    GeneralWassersteinComponent p μ₀ ≃ᵢ
      TauCeti.WassersteinComponent 1
        (μ₀.map (Metric.Snowflaking.homeomorph (X := X) (α := p)
          (hα₀ := hp) (hα₁ := hp1)).symm.toMeasurableEquiv) := by
  let Y := Metric.Snowflaking X p hp hp1
  let e : X ≃ᵐ Y :=
    (Metric.Snowflaking.homeomorph (X := X) (α := p)
      (hα₀ := hp) (hα₁ := hp1)).symm.toMeasurableEquiv
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  refine
    { toFun := fun μ ↦ TauCeti.WassersteinComponent.mk ((μ : ProbabilityMeasure X).map e) (by
        change TauCeti.wassersteinEDist 1
          (((μ₀ : ProbabilityMeasure X).map e : ProbabilityMeasure Y) : Measure Y)
          ((((μ : ProbabilityMeasure X).map e : ProbabilityMeasure Y) : Measure Y)) ≠ ⊤
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
          ← generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking hp hp1]
        exact μ.generalWassersteinEDist_anchor_ne_top)
      invFun := fun ν ↦
        GeneralWassersteinComponent.mk ((ν : ProbabilityMeasure Y).map e.symm) (by
          have hmap : (((ν : ProbabilityMeasure Y).map e.symm : ProbabilityMeasure X) :
              Measure X).map e = ((ν : ProbabilityMeasure Y) : Measure Y) := by
            simp [ProbabilityMeasure.toMeasure_map, e.map_map_symm]
          rw [generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking hp hp1]
          have h0 : (((μ₀.map e : ProbabilityMeasure Y) : Measure Y)) =
              (μ₀ : Measure X).map e := rfl
          change TauCeti.wassersteinEDist 1 (((μ₀ : ProbabilityMeasure X) : Measure X).map e)
            ((((ν : ProbabilityMeasure Y).map e.symm : ProbabilityMeasure X) :
              Measure X).map e) ≠ ⊤
          rw [hmap, ← h0]
          exact ν.wassersteinEDist_anchor_ne_top)
      left_inv := fun μ ↦ ext (by
        apply ProbabilityMeasure.toMeasure_injective
        rw [coe_mk, ProbabilityMeasure.toMeasure_map, TauCeti.WassersteinComponent.coe_mk,
          ProbabilityMeasure.toMeasure_map]
        exact e.map_symm_map)
      right_inv := fun ν ↦ TauCeti.WassersteinComponent.ext (by
        apply ProbabilityMeasure.toMeasure_injective
        rw [TauCeti.WassersteinComponent.coe_mk, coe_mk,
          ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
        exact e.map_map_symm)
      isometry_toFun := fun μ ν ↦ by
        rw [TauCeti.WassersteinComponent.edist_def, edist_def,
          generalWassersteinEDist_eq_wassersteinEDist_one_snowflaking hp hp1]
        simp only [TauCeti.WassersteinComponent.coe_mk, ProbabilityMeasure.toMeasure_map]
        rfl }

/-- **Completeness of `GeneralWassersteinComponent p μ₀` for all `0 < p`**: over a complete
second-countable standard Borel pseudometric space, every anchored finite-distance component is
complete, in both the sub-unit (`0 < p < 1`) and super-unit (`1 ≤ p`) regimes. -/
noncomputable instance instCompleteSpace : CompleteSpace (GeneralWassersteinComponent p μ₀) := by
  have hp : 0 < p := Fact.out
  rcases le_or_gt 1 p with hp1 | hp1
  · let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
    exact (isometryEquivWassersteinComponent hp1).completeSpace_iff.2 inferInstance
  · let Y := Metric.Snowflaking X p hp hp1.le
    let _ : MeasurableSpace Y := borel Y
    let _ : BorelSpace Y := ⟨rfl⟩
    let _ : StandardBorelSpace Y := standardBorelSpace_snowflaking hp hp1.le
    let _ : CompleteSpace Y :=
      (Metric.Snowflaking.uniformEquiv (X := X) (α := p)
        (hα₀ := hp) (hα₁ := hp1.le)).completeSpace_iff.2 inferInstance
    let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    exact (isometryEquivWassersteinComponentSnowflaking (X := X) hp hp1.le).completeSpace_iff.2
      inferInstance

end Complete

end GeneralWassersteinComponent

/-! ### 4. Non-vacuity and separation witnesses on `ℝ` -/

section Witnesses

/-- Sub-unit witness (`p = 1/2`): `δ₀` and `δ₄` are distinct elements of
`GeneralWassersteinComponent (1/2) (diracProba 0)` on `ℝ` at `W_{1/2}`-distance `2`. -/
theorem exists_ne_generalWassersteinComponent_half :
    ∃ μ ν : GeneralWassersteinComponent (1 / 2 : ℝ) (diracProba (0 : ℝ)),
      μ ≠ ν ∧
        generalWassersteinDist (1 / 2 : ℝ)
          ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ) = 2 := by
  have hfin : generalWassersteinEDist (1 / 2 : ℝ)
      ((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ)
      ((diracProba (4 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ := by
    simp [diracProba]
  refine ⟨GeneralWassersteinComponent.anchor (p := 1 / 2) (by norm_num),
    GeneralWassersteinComponent.mk (diracProba (4 : ℝ)) hfin, ?_, ?_⟩
  · intro h
    have h04 : (diracProba (0 : ℝ) : ProbabilityMeasure ℝ) = diracProba (4 : ℝ) :=
      congrArg GeneralWassersteinComponent.toProbabilityMeasure h
    have hmem := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {0}) h04
    simp [diracProba, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))] at hmem
  · rw [GeneralWassersteinComponent.coe_anchor, GeneralWassersteinComponent.coe_mk]
    simpa [diracProba] using generalWassersteinDist_half_dirac_zero_four

/-- Super-unit witness (`p = 2`): `δ₀` and `δ₃` are distinct elements of
`GeneralWassersteinComponent 2 (diracProba 0)` on `ℝ` at `W_2`-distance `3`. -/
theorem exists_ne_generalWassersteinComponent_two :
    ∃ μ ν : GeneralWassersteinComponent (2 : ℝ) (diracProba (0 : ℝ)),
      μ ≠ ν ∧
        generalWassersteinDist (2 : ℝ)
          ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
          ((ν : ProbabilityMeasure ℝ) : Measure ℝ) = 3 := by
  have hfin : generalWassersteinEDist (2 : ℝ)
      ((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ)
      ((diracProba (3 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ := by
    simp [diracProba]
  refine ⟨GeneralWassersteinComponent.anchor (p := 2) (by norm_num),
    GeneralWassersteinComponent.mk (diracProba (3 : ℝ)) hfin, ?_, ?_⟩
  · intro h
    have h03 : (diracProba (0 : ℝ) : ProbabilityMeasure ℝ) = diracProba (3 : ℝ) :=
      congrArg GeneralWassersteinComponent.toProbabilityMeasure h
    have hmem := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {0}) h03
    simp [diracProba, Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ))] at hmem
  · rw [GeneralWassersteinComponent.coe_anchor, GeneralWassersteinComponent.coe_mk]
    simp [diracProba]

/-- Cauchy-law separation witness: `cauchyMeasure 0 1` is at infinite `W_1` distance from
`Measure.dirac 0`, so it does not belong to `GeneralWassersteinComponent 1 (diracProba 0)`. -/
theorem generalWassersteinEDist_one_dirac_zero_cauchy_eq_top :
    generalWassersteinEDist (1 : ℝ) (Measure.dirac (0 : ℝ)) (cauchyMeasure 0 1) = ⊤ := by
  rw [generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist le_rfl,
    ENNReal.ofReal_one, ← cauchyMeasure_zero_scale 0]
  exact TauCeti.wassersteinEDist_cauchyMeasure_eq_top_of_scale_ne le_rfl 0 0
    (zero_ne_one : (0 : ℝ≥0) ≠ 1)

/-- Cauchy-law component witness: `cauchyMeasure 1 1` lies at finite `W_1` distance (`= 1`) from
`cauchyMeasure 0 1`, hence defines a distinct element of the component anchored at
`cauchyMeasure 0 1`. -/
theorem generalWassersteinEDist_one_cauchy_zero_one_ne_top :
    ∃ μ : GeneralWassersteinComponent (1 : ℝ)
        (⟨cauchyMeasure 0 1, inferInstance⟩ : ProbabilityMeasure ℝ),
      GeneralWassersteinComponent.toProbabilityMeasure μ =
          (⟨cauchyMeasure 1 1, inferInstance⟩ : ProbabilityMeasure ℝ) ∧
        μ ≠ GeneralWassersteinComponent.anchor zero_lt_one ∧
        generalWassersteinDist (1 : ℝ) (cauchyMeasure 0 1)
          ((GeneralWassersteinComponent.toProbabilityMeasure μ : ProbabilityMeasure ℝ) :
            Measure ℝ) = 1 := by
  let c₀ : ProbabilityMeasure ℝ := ⟨cauchyMeasure 0 1, inferInstance⟩
  let c₁ : ProbabilityMeasure ℝ := ⟨cauchyMeasure 1 1, inferInstance⟩
  have hed : generalWassersteinEDist (1 : ℝ) (c₀ : Measure ℝ) (c₁ : Measure ℝ) = 1 := by
    rw [generalWassersteinEDist_eq_wassersteinEDist_of_one_le measurable_edist le_rfl,
      ENNReal.ofReal_one]
    simp [c₀, c₁, TauCeti.wassersteinEDist_cauchyMeasure_same_scale le_rfl 0 1 1, edist_dist,
      Real.dist_eq]
  have hfin :
      generalWassersteinEDist (1 : ℝ) (c₀ : Measure ℝ) (c₁ : Measure ℝ) ≠ ⊤ := by
    rw [hed]; exact ENNReal.one_ne_top
  refine ⟨GeneralWassersteinComponent.mk c₁ hfin, rfl, ?_, ?_⟩
  · intro h
    have heq : (c₁ : Measure ℝ) = (c₀ : Measure ℝ) := by
      have h' := congrArg GeneralWassersteinComponent.toProbabilityMeasure h
      change c₁ = c₀ at h'
      exact congrArg ProbabilityMeasure.toMeasure h'
    have h0 : generalWassersteinEDist (1 : ℝ) (c₀ : Measure ℝ) (c₁ : Measure ℝ) = 0 := by
      rw [heq, generalWassersteinEDist_self zero_lt_one]
    rw [hed] at h0
    exact one_ne_zero h0
  · change generalWassersteinDist 1 (c₀ : Measure ℝ) (c₁ : Measure ℝ) = 1
    rw [generalWassersteinDist_def, hed, ENNReal.toReal_one]

end Witnesses

end MeasureTheory
