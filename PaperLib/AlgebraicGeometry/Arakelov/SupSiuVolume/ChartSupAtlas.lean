module

public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.BernsteinMarkov
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.FubiniStudySup
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.PolydiscCauchy

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Hermitian Polydisc Chart Atlases and Global Gromov $L^2$-to-Supremum Bounds

This module introduces global Hermitian polydisc chart atlases (`HermitianChartAtlas`) and global
holomorphic tensor-power sections (`HolomorphicChartSection`) on measured topological spaces
`(X, μ)`, establishes the local-oscillation-to-global-$L^2(\mu)$ bridge across compact half-radius
polydisc covering cores, proves Gromov's global polynomial $(m + 1)^n$ $L^2$-to-supremum comparison
theorem and two-sided $L^2$-vs-supremum sandwich for Lipschitz metric potentials, and constructs
both the zero-dimensional point Bergman atlas and the canonical two-chart Fubini–Study atlas on
$\mathbb{P}^1(\mathbb{C}) \simeq \mathbb{C} \oplus \mathrm{Unit}$ (Zhang 1995; Yuan 2008).

## Main declarations

- `HermitianChartAtlas`, `HasLipschitzPotentials`, `HasContinuousPotentials`,
  `uniformPolydisc_subset_of_mem_closedPolydisc_half`, `HolomorphicChartSection`,
  `HolomorphicChartSection.sectionL2Sq`, `HolomorphicChartSection.sectionSupSq`,
  `atlasDistortionRatioSet`, `atlasSupDistortion`,
  `HolomorphicChartSection.normSq_le_of_local_oscillation`.
- `gromovAtlasConstSq`, `gromovAtlasConst`, `gromovPolyDistortion`, `normSq_le_gromov_lipschitz`,
  `sectionSupSq_le_gromov_lipschitz`, `hasPolySupDistortion_atlasSupDistortion`,
  `two_sided_gromov_sandwich`, `continuous_norm_two_sided_gromov_prob`.
- `pointBergmanAtlas`, `pointConstSection`, `fubiniStudyProjMeasure`, `projLineChart`,
  `fubiniStudyProjLineAtlas`, `fubiniStudyChartSection`, `fubiniStudyOneSection`,
  `fubiniStudyMonomialSection`, `fubiniStudyChartSection_sectionL2Sq`,
  `fubiniStudyChartSection_sectionSupSq`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace AlgebraicGeometry.Arakelov.ChartSupAtlas

/-! ### Part 1: Hermitian Polydisc Chart Atlases and Half-Radius Core Geometry -/

section AtlasAndSectionDefs

/-- A **Hermitian polydisc chart atlas** of complex dimension `n` on a measured topological space
`(X, μ)` consists of `ι`-indexed coordinate charts `chart i : (Fin n → ℂ) → X` of common outer
radius `r₀ > 0`, local Hermitian metric potentials `potential i : (Fin n → ℂ) → ℝ`, and a positive
volume comparison constant `cVol > 0` such that:
1. the compact half-radius polydisc cores `closedPolydisc 0 (fun _ ↦ r₀ / 2)` cover all of `X`; and
2. for every non-negative `μ`-integrable `g : X → ℝ` integrable along `chart i` on
   `uniformPolydisc 0 r₀`, `cVol` times the Lebesgue polydisc integral is bounded by `∫_X g ∂μ`. -/
structure HermitianChartAtlas (ι : Type*) (X : Type*) [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) (n : ℕ) where
  /-- Common outer uniform polydisc radius `r₀ > 0` of the coordinate charts. -/
  r₀ : ℝ
  /-- Strict positivity `0 < r₀` of the outer chart radius. -/
  hr₀ : 0 < r₀
  /-- Coordinate chart map `chart i : (Fin n → ℂ) → X` for chart index `i : ι`. -/
  chart : ι → (Fin n → ℂ) → X
  /-- Local Hermitian metric weight potential `ψ_i : (Fin n → ℂ) → ℝ` in chart `i : ι`. -/
  potential : ι → (Fin n → ℂ) → ℝ
  /-- Positive lower density/Jacobian comparison constant between chart Lebesgue measure and `μ`. -/
  cVol : ℝ
  /-- Strict positivity `0 < cVol` of the chart volume comparison constant. -/
  hcVol : 0 < cVol
  /-- Compact half-radius core covering: `chart i '' closedPolydisc 0 (r₀/2)` covers `X`. -/
  cover_half : ∀ x : X, ∃ i : ι,
    ∃ z ∈ PolydiscCauchy.closedPolydisc (0 : Fin n → ℂ) (fun _ ↦ r₀ / 2), chart i z = x
  /-- Chart pullback integral comparison against the global measure `μ` on `X`. -/
  integral_chart_le : ∀ (i : ι) (g : X → ℝ),
    (∀ x, 0 ≤ g x) → Integrable g μ →
    IntegrableOn (fun z ↦ g (chart i z)) (PolydiscCauchy.uniformPolydisc 0 r₀) volume →
    cVol * (∫ z in PolydiscCauchy.uniformPolydisc 0 r₀, g (chart i z)) ≤ ∫ x, g x ∂μ

/-- Non-negativity `0 ≤ A.r₀` of the outer chart radius. -/
theorem HermitianChartAtlas.r₀_nonneg {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) : 0 ≤ A.r₀ := A.hr₀.le

/-- Strict positivity `0 < A.r₀ / 2` of the half-radius covering core. -/
theorem HermitianChartAtlas.half_r₀_pos {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) : 0 < A.r₀ / 2 := half_pos A.hr₀

/-- Non-negativity `0 ≤ A.cVol` of the chart volume constant. -/
theorem HermitianChartAtlas.cVol_nonneg {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) : 0 ≤ A.cVol := A.hcVol.le

/-- Strict positivity `0 < A.cVol⁻¹` of the inverse chart volume constant. -/
theorem HermitianChartAtlas.inv_cVol_pos {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) : 0 < A.cVol⁻¹ := inv_pos.mpr A.hcVol

/-- Divided form `∫_{Δ(0, r₀)} g (A.chart i z) ≤ A.cVol⁻¹ * ∫_X g ∂μ` of `integral_chart_le`. -/
theorem HermitianChartAtlas.integral_chart_le_inv_mul {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (i : ι)
    {g : X → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    (hg_chart : IntegrableOn (fun z ↦ g (A.chart i z))
      (PolydiscCauchy.uniformPolydisc 0 A.r₀) volume) :
    (∫ z in PolydiscCauchy.uniformPolydisc 0 A.r₀, g (A.chart i z)) ≤
      A.cVol⁻¹ * ∫ x, g x ∂μ := by
  have hle := A.integral_chart_le i g hg_nn hg_int hg_chart
  calc
    (∫ z in PolydiscCauchy.uniformPolydisc 0 A.r₀, g (A.chart i z))
      = A.cVol⁻¹ * (A.cVol * ∫ z in PolydiscCauchy.uniformPolydisc 0 A.r₀, g (A.chart i z)) := by
        rw [inv_mul_cancel_left₀ A.hcVol.ne']
    _ ≤ A.cVol⁻¹ * ∫ x, g x ∂μ :=
        mul_le_mul_of_nonneg_left hle A.inv_cVol_pos.le

/-- Uniform `K`-Lipschitz regularity of the local metric potentials `A.potential i` on the open
chart polydisc `uniformPolydisc 0 A.r₀`. -/
def HasLipschitzPotentials {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (K : ℝ) : Prop :=
  ∀ (i : ι), ∀ z ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀,
    ∀ w ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀,
      |A.potential i z - A.potential i w| ≤ K * dist z w

/-- `@[simp]` unfolding equivalence for `HasLipschitzPotentials`. -/
@[simp] theorem hasLipschitzPotentials_iff {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    HasLipschitzPotentials A K ↔
      ∀ (i : ι), ∀ z ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀,
        ∀ w ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀,
          |A.potential i z - A.potential i w| ≤ K * dist z w := Iff.rfl

/-- Continuity of every local metric potential `A.potential i` on the compact closed polydisc
`closedPolydisc 0 (fun _ ↦ A.r₀)` (requiring neither smoothness nor Lipschitz bounds). -/
def HasContinuousPotentials {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) : Prop :=
  ∀ i : ι, ContinuousOn (A.potential i) (PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀))

/-- `@[simp]` unfolding equivalence for `HasContinuousPotentials`. -/
@[simp] theorem hasContinuousPotentials_iff {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) :
    HasContinuousPotentials A ↔
      ∀ i : ι, ContinuousOn (A.potential i) (PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀)) :=
  Iff.rfl

/-- Every point `z₀` in `closedPolydisc 0 (fun _ ↦ r₀ / 2)` (`0 < r₀`) lies strictly inside the
outer open polydisc `uniformPolydisc 0 r₀`. -/
theorem mem_uniformPolydisc_of_mem_closedPolydisc_half {n : ℕ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ r₀ / 2)) :
    z₀ ∈ PolydiscCauchy.uniformPolydisc 0 r₀ := by
  rw [PolydiscCauchy.mem_uniformPolydisc_iff]
  rw [PolydiscCauchy.mem_closedPolydisc_iff] at hz₀
  intro j
  exact (hz₀ j).trans_lt (half_lt_self hr₀)

/-- **Shifted Polydisc Core Inclusion (Open Form).** For `z₀ ∈ closedPolydisc 0 (fun _ ↦ r₀ / 2)`
and `r ≤ r₀ / 2`, the open polydisc `uniformPolydisc z₀ r` lies in `uniformPolydisc 0 r₀`. -/
theorem uniformPolydisc_subset_of_mem_closedPolydisc_half {n : ℕ} {r₀ r : ℝ}
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ r₀ / 2))
    (hr : r ≤ r₀ / 2) :
    PolydiscCauchy.uniformPolydisc z₀ r ⊆ PolydiscCauchy.uniformPolydisc 0 r₀ := by
  intro z hz
  rw [PolydiscCauchy.mem_uniformPolydisc_iff] at hz ⊢
  rw [PolydiscCauchy.mem_closedPolydisc_iff] at hz₀
  intro j
  have h1 : dist (z j) (z₀ j) < r := hz j
  have h2 : dist (z₀ j) 0 ≤ r₀ / 2 := by simpa only [Pi.zero_apply] using hz₀ j
  have htri : dist (z j) 0 ≤ dist (z j) (z₀ j) + dist (z₀ j) 0 := dist_triangle (z j) (z₀ j) 0
  simp only [Pi.zero_apply]
  linarith

/-- **Shifted Polydisc Core Inclusion (Closed Form).** For `z₀ ∈ closedPolydisc 0 (fun _ ↦ r₀ / 2)`
and `r ≤ r₀ / 2`, `closedPolydisc z₀ (fun _ ↦ r) ⊆ closedPolydisc 0 (fun _ ↦ r₀)`. -/
theorem closedPolydisc_subset_of_mem_closedPolydisc_half {n : ℕ} {r₀ r : ℝ}
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ r₀ / 2))
    (hr : r ≤ r₀ / 2) :
    PolydiscCauchy.closedPolydisc z₀ (fun _ ↦ r) ⊆
      PolydiscCauchy.closedPolydisc 0 (fun _ ↦ r₀) := by
  intro z hz
  rw [PolydiscCauchy.mem_closedPolydisc_iff] at hz hz₀ ⊢
  intro j
  have h1 : dist (z j) (z₀ j) ≤ r := hz j
  have h2 : dist (z₀ j) 0 ≤ r₀ / 2 := by simpa only [Pi.zero_apply] using hz₀ j
  have htri : dist (z j) 0 ≤ dist (z j) (z₀ j) + dist (z₀ j) 0 := dist_triangle (z j) (z₀ j) 0
  simp only [Pi.zero_apply]
  linarith

/-- Specialization of `uniformPolydisc_subset_of_mem_closedPolydisc_half` at `r = r₀ / 2`:
`uniformPolydisc z₀ (r₀ / 2) ⊆ uniformPolydisc 0 r₀`. -/
theorem uniformPolydisc_half_subset {n : ℕ} {r₀ : ℝ} {z₀ : Fin n → ℂ}
    (hz₀ : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ r₀ / 2)) :
    PolydiscCauchy.uniformPolydisc z₀ (r₀ / 2) ⊆ PolydiscCauchy.uniformPolydisc 0 r₀ :=
  uniformPolydisc_subset_of_mem_closedPolydisc_half hz₀ le_rfl

/-- A **global holomorphic section** at tensor power `m : ℕ` over a `HermitianChartAtlas A` carries
a global non-negative `μ`-integrable pointwise squared Hermitian norm `normSq : X → ℝ` together with
holomorphic chart trivializations `triv i : (Fin n → ℂ) → ℂ` on `uniformPolydisc 0 A.r₀` satisfying
`normSq (A.chart i z) = ‖triv i z‖ ^ 2 * exp (-2 m (A.potential i z))`. -/
structure HolomorphicChartSection {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (m : ℕ) where
  /-- Global pointwise squared Hermitian norm `‖s(x)‖²` on `X`. -/
  normSq : X → ℝ
  /-- Non-negativity `0 ≤ normSq x` at every point of `X`. -/
  normSq_nonneg : ∀ x : X, 0 ≤ normSq x
  /-- Global Bochner integrability of `normSq` with respect to `μ`. -/
  integrable_normSq : Integrable normSq μ
  /-- Local holomorphic chart trivialization `f_i : (Fin n → ℂ) → ℂ` of `s` in chart `i : ι`. -/
  triv : ι → (Fin n → ℂ) → ℂ
  /-- Complex differentiability of `triv i` on `uniformPolydisc 0 A.r₀`. -/
  holomorphic_triv : ∀ i : ι,
    DifferentiableOn ℂ (triv i) (PolydiscCauchy.uniformPolydisc 0 A.r₀)
  /-- Lebesgue integrability of the chart pullback `z ↦ normSq (A.chart i z)` on
  `uniformPolydisc 0 A.r₀`. -/
  integrableOn_chart : ∀ i : ι,
    IntegrableOn (fun z ↦ normSq (A.chart i z)) (PolydiscCauchy.uniformPolydisc 0 A.r₀) volume
  /-- Local Hermitian norm identity `‖s(chart_i(z))‖² = ‖f_i(z)‖² exp(-2 m ψ_i(z))` on
  `uniformPolydisc 0 A.r₀`. -/
  normSq_chart_eq : ∀ (i : ι), ∀ z ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀,
    normSq (A.chart i z) = ‖triv i z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * A.potential i z)

/-- Global squared $L^2(\mu)$-norm `∫ x, s.normSq x ∂μ` of a `HolomorphicChartSection`. -/
noncomputable def HolomorphicChartSection.sectionL2Sq {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {n m : ℕ} {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) : ℝ :=
  ∫ x, s.normSq x ∂μ

/-- `@[simp]` unfolding of `HolomorphicChartSection.sectionL2Sq`. -/
@[simp] theorem HolomorphicChartSection.sectionL2Sq_apply {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {n m : ℕ} {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) : s.sectionL2Sq = ∫ x, s.normSq x ∂μ := rfl

/-- Non-negativity `0 ≤ s.sectionL2Sq` of the global squared $L^2(\mu)$-norm. -/
theorem HolomorphicChartSection.sectionL2Sq_nonneg {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {n m : ℕ} {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) : 0 ≤ s.sectionL2Sq :=
  integral_nonneg s.normSq_nonneg

/-- Global squared supremum norm `sSup (Set.range s.normSq)` of a `HolomorphicChartSection`. -/
noncomputable def HolomorphicChartSection.sectionSupSq {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {n m : ℕ} {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) : ℝ :=
  sSup (Set.range s.normSq)

/-- `@[simp]` unfolding of `HolomorphicChartSection.sectionSupSq`. -/
@[simp] theorem HolomorphicChartSection.sectionSupSq_apply {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {n m : ℕ} {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) : s.sectionSupSq = sSup (Set.range s.normSq) := rfl

/-- Convenience constructor building `HolomorphicChartSection` when `normSq` is continuous on `X`
and each `A.chart i` is continuous on `closedPolydisc 0 (fun _ ↦ A.r₀)`. -/
def HolomorphicChartSection.ofContinuous {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (m : ℕ)
    (normSq : X → ℝ) (hnn : ∀ x, 0 ≤ normSq x) (hint : Integrable normSq μ)
    (hcont_norm : Continuous normSq)
    (hcont_chart : ∀ i, ContinuousOn (A.chart i) (PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀)))
    (triv : ι → (Fin n → ℂ) → ℂ)
    (hholo : ∀ i, DifferentiableOn ℂ (triv i) (PolydiscCauchy.uniformPolydisc 0 A.r₀))
    (heq : ∀ i, ∀ z ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀,
      normSq (A.chart i z) = ‖triv i z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * A.potential i z)) :
    HolomorphicChartSection A m where
  normSq := normSq
  normSq_nonneg := hnn
  integrable_normSq := hint
  triv := triv
  holomorphic_triv := hholo
  integrableOn_chart := fun i ↦ by
    have hc : ContinuousOn (fun z ↦ normSq (A.chart i z))
        (PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀)) :=
      hcont_norm.comp_continuousOn (hcont_chart i)
    rw [PolydiscCauchy.uniformPolydisc_def]
    exact (hc.integrableOn_compact (PolydiscCauchy.isCompact_closedPolydisc 0 _)).mono_set
      (PolydiscCauchy.openPolydisc_subset_closedPolydisc 0 _)
  normSq_chart_eq := heq

/-- `@[simp]` `normSq` projection of `HolomorphicChartSection.ofContinuous`. -/
@[simp]
theorem HolomorphicChartSection.ofContinuous_normSq {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (m : ℕ)
    (normSq : X → ℝ) (hnn : ∀ x, 0 ≤ normSq x) (hint : Integrable normSq μ)
    (hcont_norm : Continuous normSq)
    (hcont_chart : ∀ i, ContinuousOn (A.chart i) (PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀)))
    (triv : ι → (Fin n → ℂ) → ℂ)
    (hholo : ∀ i, DifferentiableOn ℂ (triv i) (PolydiscCauchy.uniformPolydisc 0 A.r₀))
    (heq : ∀ i, ∀ z ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀,
      normSq (A.chart i z) = ‖triv i z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * A.potential i z)) :
    (HolomorphicChartSection.ofContinuous A m normSq hnn hint hcont_norm hcont_chart
      triv hholo heq).normSq = normSq := rfl

/-- Set of square-root supremum-to-$L^2$ ratios of positive-energy sections of `A` at power `m`,
anchored at `1` so `1 ∈ atlasDistortionRatioSet A m` unconditionally. -/
def atlasDistortionRatioSet {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (m : ℕ) : Set ℝ :=
  insert 1 { q : ℝ | ∃ s : HolomorphicChartSection A m,
    0 < s.sectionL2Sq ∧ q = Real.sqrt (s.sectionSupSq / s.sectionL2Sq) }

/-- `@[simp]` membership characterization of `atlasDistortionRatioSet`. -/
@[simp] theorem mem_atlasDistortionRatioSet_iff {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (m : ℕ) (q : ℝ) :
    q ∈ atlasDistortionRatioSet A m ↔
      q = 1 ∨ ∃ s : HolomorphicChartSection A m,
        0 < s.sectionL2Sq ∧ q = Real.sqrt (s.sectionSupSq / s.sectionL2Sq) := Iff.rfl

/-- Unconditional membership producer: `1 ∈ atlasDistortionRatioSet A m`. -/
theorem one_mem_atlasDistortionRatioSet {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (m : ℕ) :
    (1 : ℝ) ∈ atlasDistortionRatioSet A m := Or.inl rfl

/-- Intrinsic tensor-power $L^2$-to-supremum distortion factor `D_A(m) := sSup (...)` of a
`HermitianChartAtlas` at tensor power `m : ℕ`. -/
noncomputable def atlasSupDistortion {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (m : ℕ) : ℝ :=
  sSup (atlasDistortionRatioSet A m)

/-- `@[simp]` unfolding of `atlasSupDistortion`. -/
@[simp] theorem atlasSupDistortion_apply {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (A : HermitianChartAtlas ι X μ n) (m : ℕ) :
    atlasSupDistortion A m = sSup (atlasDistortionRatioSet A m) := rfl

end AtlasAndSectionDefs

section LocalToGlobalBridge

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n m : ℕ}

/-- Restricting `s.triv i` to the shifted half-radius polydisc `uniformPolydisc z₀ (A.r₀ / 2)`
around any covering point `z₀ ∈ closedPolydisc 0 (fun _ ↦ A.r₀ / 2)` preserves holomorphicity. -/
theorem HolomorphicChartSection.differentiableOn_half {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) (i : ι) {z₀ : Fin n → ℂ}
    (hz₀ : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀ / 2)) :
    DifferentiableOn ℂ (s.triv i) (PolydiscCauchy.uniformPolydisc z₀ (A.r₀ / 2)) :=
  (s.holomorphic_triv i).mono (uniformPolydisc_half_subset hz₀)

/-- On `uniformPolydisc z₀ (A.r₀ / 2)` (`z₀ ∈ closedPolydisc 0 (fun _ ↦ A.r₀ / 2)`), the twisted
local Hermitian density `‖s.triv i z‖ ^ 2 * exp (-2 m ψ_i(z))` is Lebesgue integrable. -/
theorem HolomorphicChartSection.integrableOn_twisted_half {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) (i : ι) {z₀ : Fin n → ℂ}
    (hz₀ : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀ / 2)) :
    IntegrableOn (fun z ↦ ‖s.triv i z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * A.potential i z))
      (PolydiscCauchy.uniformPolydisc z₀ (A.r₀ / 2)) volume := by
  have hsub := uniformPolydisc_half_subset hz₀
  have hmeas := (PolydiscCauchy.isOpen_uniformPolydisc z₀ (A.r₀ / 2)).measurableSet
  exact ((s.integrableOn_chart i).mono_set hsub).congr_fun
    (fun z hz ↦ s.normSq_chart_eq i z (hsub hz)) hmeas

/-- The local twisted $L^2$-integral of `s.triv i` over `uniformPolydisc z₀ (A.r₀ / 2)` is bounded
above by `A.cVol⁻¹ * s.sectionL2Sq`. -/
theorem HolomorphicChartSection.integral_twisted_half_le {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) (i : ι) {z₀ : Fin n → ℂ}
    (hz₀ : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀ / 2)) :
    (∫ z in PolydiscCauchy.uniformPolydisc z₀ (A.r₀ / 2),
        ‖s.triv i z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * A.potential i z)) ≤
      A.cVol⁻¹ * s.sectionL2Sq := by
  have hsub := uniformPolydisc_half_subset hz₀
  have hmeas := (PolydiscCauchy.isOpen_uniformPolydisc z₀ (A.r₀ / 2)).measurableSet
  have heq : (∫ z in PolydiscCauchy.uniformPolydisc z₀ (A.r₀ / 2),
        ‖s.triv i z‖ ^ 2 * Real.exp (-2 * (m : ℝ) * A.potential i z)) =
      ∫ z in PolydiscCauchy.uniformPolydisc z₀ (A.r₀ / 2), s.normSq (A.chart i z) :=
    setIntegral_congr_fun hmeas fun z hz ↦ (s.normSq_chart_eq i z (hsub hz)).symm
  have hmono : (∫ z in PolydiscCauchy.uniformPolydisc z₀ (A.r₀ / 2), s.normSq (A.chart i z)) ≤
      ∫ z in PolydiscCauchy.uniformPolydisc 0 A.r₀, s.normSq (A.chart i z) :=
    setIntegral_mono_set (s.integrableOn_chart i)
      (ae_of_all _ fun z ↦ s.normSq_nonneg (A.chart i z)) (Eventually.of_forall hsub)
  rw [heq, s.sectionL2Sq_apply]
  exact hmono.trans (A.integral_chart_le_inv_mul i s.normSq_nonneg s.integrable_normSq
    (s.integrableOn_chart i))

/-- **Local-Oscillation-to-Global-$L^2(\mu)$ Pointwise Inequality.** For any covering point
`z₀ ∈ closedPolydisc 0 (fun _ ↦ A.r₀ / 2)` and any shrinking radius `0 < r ≤ A.r₀ / 2` on which
`|A.potential i z - A.potential i z₀| ≤ ω`, one has
`s.normSq (A.chart i z₀) ≤ (exp (2 m ω) / (A.cVol * π^n * r^(2n))) * s.sectionL2Sq`. -/
theorem HolomorphicChartSection.normSq_le_of_local_oscillation {A : HermitianChartAtlas ι X μ n}
    (s : HolomorphicChartSection A m) (i : ι) {z₀ : Fin n → ℂ}
    (hz₀ : z₀ ∈ PolydiscCauchy.closedPolydisc 0 (fun _ ↦ A.r₀ / 2)) {r ω : ℝ}
    (hr : 0 < r) (hr_half : r ≤ A.r₀ / 2)
    (hosc : ∀ z ∈ PolydiscCauchy.uniformPolydisc z₀ r,
      |A.potential i z - A.potential i z₀| ≤ ω) :
    s.normSq (A.chart i z₀) ≤
      (Real.exp (2 * (m : ℝ) * ω) / (A.cVol * Real.pi ^ n * r ^ (2 * n))) * s.sectionL2Sq := by
  have hz₀_mem := mem_uniformPolydisc_of_mem_closedPolydisc_half A.hr₀ hz₀
  have hdiff_r : DifferentiableOn ℂ (s.triv i) (PolydiscCauchy.uniformPolydisc z₀ r) :=
    (s.differentiableOn_half i hz₀).mono (PolydiscCauchy.uniformPolydisc_mono hr_half)
  have hloc := PolydiscCauchy.twisted_norm_sq_le_of_oscillation hr hr_half m hdiff_r hosc
    (s.integrableOn_twisted_half i hz₀)
  have hglob := s.integral_twisted_half_le i hz₀
  have hfac_nn : 0 ≤ Real.exp (2 * (m : ℝ) * ω) / (Real.pi ^ n * r ^ (2 * n)) :=
    div_nonneg (Real.exp_nonneg _) (mul_nonneg (pow_nonneg Real.pi_pos.le n)
      (pow_nonneg hr.le (2 * n)))
  rw [s.normSq_chart_eq i z₀ hz₀_mem]
  calc
    ‖s.triv i z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * A.potential i z₀)
      ≤ Real.exp (2 * (m : ℝ) * ω) / (Real.pi ^ n * r ^ (2 * n)) *
          (A.cVol⁻¹ * s.sectionL2Sq) :=
        hloc.trans (mul_le_mul_of_nonneg_left hglob hfac_nn)
    _ = (Real.exp (2 * (m : ℝ) * ω) / (A.cVol * Real.pi ^ n * r ^ (2 * n))) * s.sectionL2Sq := by
        have hc_ne : A.cVol ≠ 0 := A.hcVol.ne'
        have hpi_ne : Real.pi ^ n ≠ 0 := (pow_pos Real.pi_pos n).ne'
        have hr_ne : r ^ (2 * n) ≠ 0 := (pow_pos hr (2 * n)).ne'
        field_simp [hc_ne, hpi_ne, hr_ne]

end LocalToGlobalBridge

/-! ### Part 2: Global Gromov Polynomial $(m + 1)^n$ Theorem & Two-Sided Sandwich -/

section GlobalGromovLipschitz

variable {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {n : ℕ}

/-- Explicit squared Gromov atlas constant
`max 1 (exp (max K 0 * A.r₀) / (A.cVol * π^n * (A.r₀ / 2)^(2n)))` for a Lipschitz potential bound
with constant `K`. Taking `max 1 ...` ensures `1 ≤ gromovAtlasConstSq A K` unconditionally. -/
noncomputable def gromovAtlasConstSq (A : HermitianChartAtlas ι X μ n) (K : ℝ) : ℝ :=
  max 1 (Real.exp (max K 0 * A.r₀) / (A.cVol * Real.pi ^ n * (A.r₀ / 2) ^ (2 * n)))

/-- `@[simp]` unfolding of `gromovAtlasConstSq`. -/
@[simp]
theorem gromovAtlasConstSq_apply (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    gromovAtlasConstSq A K =
      max 1 (Real.exp (max K 0 * A.r₀) / (A.cVol * Real.pi ^ n * (A.r₀ / 2) ^ (2 * n))) := rfl

/-- Unconditional lower bound `1 ≤ gromovAtlasConstSq A K`. -/
theorem one_le_gromovAtlasConstSq (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    1 ≤ gromovAtlasConstSq A K := le_max_left 1 _

/-- Strict positivity `0 < gromovAtlasConstSq A K`. -/
theorem gromovAtlasConstSq_pos (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    0 < gromovAtlasConstSq A K := zero_lt_one.trans_le (one_le_gromovAtlasConstSq A K)

/-- Square-root Gromov atlas constant `sqrt (gromovAtlasConstSq A K) ≥ 1`. -/
noncomputable def gromovAtlasConst (A : HermitianChartAtlas ι X μ n) (K : ℝ) : ℝ :=
  Real.sqrt (gromovAtlasConstSq A K)

/-- `@[simp]` unfolding of `gromovAtlasConst`. -/
@[simp]
theorem gromovAtlasConst_apply (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    gromovAtlasConst A K = Real.sqrt (gromovAtlasConstSq A K) := rfl

/-- Unconditional lower bound `1 ≤ gromovAtlasConst A K`. -/
theorem one_le_gromovAtlasConst (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    1 ≤ gromovAtlasConst A K := by
  rw [gromovAtlasConst_apply, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_gromovAtlasConstSq A K)

/-- Strict positivity `0 < gromovAtlasConst A K`. -/
theorem gromovAtlasConst_pos (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    0 < gromovAtlasConst A K := zero_lt_one.trans_le (one_le_gromovAtlasConst A K)

/-- Squaring `gromovAtlasConst A K` recovers `gromovAtlasConstSq A K`. -/
theorem sq_gromovAtlasConst (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    gromovAtlasConst A K ^ 2 = gromovAtlasConstSq A K :=
  Real.sq_sqrt (gromovAtlasConstSq_pos A K).le

/-- Polynomial $(m + 1)^n$ Gromov distortion `gromovAtlasConst A K * (m + 1)^n`. -/
noncomputable def gromovPolyDistortion (A : HermitianChartAtlas ι X μ n) (K : ℝ) (m : ℕ) : ℝ :=
  gromovAtlasConst A K * ((m : ℝ) + 1) ^ n

/-- `@[simp]` unfolding of `gromovPolyDistortion`. -/
@[simp]
theorem gromovPolyDistortion_apply (A : HermitianChartAtlas ι X μ n) (K : ℝ) (m : ℕ) :
    gromovPolyDistortion A K m = gromovAtlasConst A K * ((m : ℝ) + 1) ^ n := rfl

/-- `gromovPolyDistortion A K` satisfies `BernsteinMarkov.HasPolySupDistortion` with constant
`gromovAtlasConst A K` and exponent `n`. -/
theorem hasPolySupDistortion_gromovPolyDistortion (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    BernsteinMarkov.HasPolySupDistortion (gromovPolyDistortion A K) (gromovAtlasConst A K) n := by
  rw [BernsteinMarkov.hasPolySupDistortion_iff]
  refine ⟨one_le_gromovAtlasConst A K, fun m ↦ ⟨?_, le_rfl⟩⟩
  rw [gromovPolyDistortion_apply]
  have hp : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  nlinarith [one_le_gromovAtlasConst A K]

/-- `gromovPolyDistortion A K` satisfies `BernsteinMarkov.HasBernsteinMarkovProperty`. -/
theorem hasBernsteinMarkovProperty_gromovPolyDistortion
    (A : HermitianChartAtlas ι X μ n) (K : ℝ) :
    BernsteinMarkov.HasBernsteinMarkovProperty (gromovPolyDistortion A K) :=
  (hasPolySupDistortion_gromovPolyDistortion A K).hasBernsteinMarkovProperty

/-- **Global Gromov Pointwise $L^2$-to-Supremum Bound (Lipschitz Metric Potentials).** Under
`HasLipschitzPotentials A K`, every tensor power `m : ℕ`, every `s : HolomorphicChartSection A m`,
and every point `x : X` satisfies
`s.normSq x ≤ gromovAtlasConstSq A K * (m + 1)^(2n) * s.sectionL2Sq`. -/
theorem normSq_le_gromov_lipschitz {A : HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : HasLipschitzPotentials A K) {m : ℕ} (s : HolomorphicChartSection A m) (x : X) :
    s.normSq x ≤ gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq := by
  rcases A.cover_half x with ⟨i, z₀, hz₀, rfl⟩
  have hz₀_mem := mem_uniformPolydisc_of_mem_closedPolydisc_half A.hr₀ hz₀
  have hsub := uniformPolydisc_half_subset hz₀
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hψ_lip : ∀ z ∈ PolydiscCauchy.uniformPolydisc z₀ (A.r₀ / 2),
      |A.potential i z - A.potential i z₀| ≤ K' * dist z z₀ := fun z hz ↦
    (hLip i z (hsub hz) z₀ hz₀_mem).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) dist_nonneg)
  have hloc := PolydiscCauchy.twisted_norm_sq_le_gromov_lipschitz_dist A.half_r₀_pos hK' m
    (s.differentiableOn_half i hz₀) hψ_lip (s.integrableOn_twisted_half i hz₀)
  have hglob := s.integral_twisted_half_le i hz₀
  have hraw_le : Real.exp (2 * K' * (A.r₀ / 2)) / (Real.pi ^ n * (A.r₀ / 2) ^ (2 * n)) *
      A.cVol⁻¹ ≤ gromovAtlasConstSq A K := by
    have heq : Real.exp (2 * K' * (A.r₀ / 2)) / (Real.pi ^ n * (A.r₀ / 2) ^ (2 * n)) * A.cVol⁻¹ =
        Real.exp (K' * A.r₀) / (A.cVol * Real.pi ^ n * (A.r₀ / 2) ^ (2 * n)) := by
      have harg : 2 * K' * (A.r₀ / 2) = K' * A.r₀ := by ring
      rw [harg]
      have hc_ne : A.cVol ≠ 0 := A.hcVol.ne'
      have hpi_ne : Real.pi ^ n ≠ 0 := (pow_pos Real.pi_pos n).ne'
      have hr_ne : (A.r₀ / 2) ^ (2 * n) ≠ 0 := (pow_pos A.half_r₀_pos (2 * n)).ne'
      field_simp [hc_ne, hpi_ne, hr_ne]
    rw [heq, gromovAtlasConstSq_apply]
    exact le_max_right 1 _
  have hm_pow_nn : 0 ≤ ((m : ℝ) + 1) ^ (2 * n) := by positivity
  have hpre_nn : 0 ≤ (Real.exp (2 * K' * (A.r₀ / 2)) / (Real.pi ^ n * (A.r₀ / 2) ^ (2 * n))) *
      ((m : ℝ) + 1) ^ (2 * n) := by
    have hr_pos : 0 < A.r₀ / 2 := A.half_r₀_pos
    positivity
  rw [s.normSq_chart_eq i z₀ hz₀_mem]
  calc
    ‖s.triv i z₀‖ ^ 2 * Real.exp (-2 * (m : ℝ) * A.potential i z₀)
      ≤ ((Real.exp (2 * K' * (A.r₀ / 2)) / (Real.pi ^ n * (A.r₀ / 2) ^ (2 * n))) *
          ((m : ℝ) + 1) ^ (2 * n)) * (A.cVol⁻¹ * s.sectionL2Sq) :=
        hloc.trans (mul_le_mul_of_nonneg_left hglob hpre_nn)
    _ = (Real.exp (2 * K' * (A.r₀ / 2)) / (Real.pi ^ n * (A.r₀ / 2) ^ (2 * n)) * A.cVol⁻¹) *
          ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq := by ring
    _ ≤ gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hraw_le hm_pow_nn)
          s.sectionL2Sq_nonneg

/-- Under `HasLipschitzPotentials A K`, `Set.range s.normSq` is bounded above on `X`. -/
theorem bddAbove_range_normSq_of_lipschitz {A : HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : HasLipschitzPotentials A K) {m : ℕ} (s : HolomorphicChartSection A m) :
    BddAbove (Set.range s.normSq) := by
  refine ⟨gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact normSq_le_gromov_lipschitz hLip s x

/-- **Global Gromov Supremum-Squared Bound (Lipschitz Metric Potentials).** Under
`HasLipschitzPotentials A K`, every `s : HolomorphicChartSection A m` satisfies
`s.sectionSupSq ≤ gromovAtlasConstSq A K * (m + 1)^(2n) * s.sectionL2Sq`. -/
theorem sectionSupSq_le_gromov_lipschitz {A : HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : HasLipschitzPotentials A K) {m : ℕ} (s : HolomorphicChartSection A m) :
    s.sectionSupSq ≤ gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq := by
  rw [s.sectionSupSq_apply]
  have hrhs_nn : 0 ≤ gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq :=
    mul_nonneg (mul_nonneg (gromovAtlasConstSq_pos A K).le (by positivity)) s.sectionL2Sq_nonneg
  by_cases hne : (Set.range s.normSq).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨x, rfl⟩
    exact normSq_le_gromov_lipschitz hLip s x
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hrhs_nn

/-- **Square-Root Global Gromov Bound:**
`sqrt s.sectionSupSq ≤ gromovPolyDistortion A K m * sqrt s.sectionL2Sq`. -/
theorem sqrt_sectionSupSq_le_gromovPolyDistortion {A : HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : HasLipschitzPotentials A K) {m : ℕ} (s : HolomorphicChartSection A m) :
    Real.sqrt s.sectionSupSq ≤ gromovPolyDistortion A K m * Real.sqrt s.sectionL2Sq := by
  have hsq := sectionSupSq_le_gromov_lipschitz hLip s
  have hrew : gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq =
      (gromovPolyDistortion A K m) ^ 2 * s.sectionL2Sq := by
    rw [gromovPolyDistortion_apply, mul_pow, sq_gromovAtlasConst, mul_comm 2 n, pow_mul]
  rw [hrew] at hsq
  have hpoly_nn : 0 ≤ gromovPolyDistortion A K m :=
    (hasPolySupDistortion_gromovPolyDistortion A K).pos m |>.le
  calc
    Real.sqrt s.sectionSupSq ≤ Real.sqrt ((gromovPolyDistortion A K m) ^ 2 * s.sectionL2Sq) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((gromovPolyDistortion A K m) ^ 2) * Real.sqrt s.sectionL2Sq :=
      Real.sqrt_mul (sq_nonneg _) s.sectionL2Sq
    _ = gromovPolyDistortion A K m * Real.sqrt s.sectionL2Sq := by
      rw [Real.sqrt_sq hpoly_nn]

/-- Under `HasLipschitzPotentials A K`, the intrinsic atlas distortion `atlasSupDistortion A m` is
bounded above by `gromovPolyDistortion A K m`. -/
theorem atlasSupDistortion_le_gromovPolyDistortion {A : HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : HasLipschitzPotentials A K) (m : ℕ) :
    atlasSupDistortion A m ≤ gromovPolyDistortion A K m := by
  rw [atlasSupDistortion_apply]
  refine csSup_le ⟨1, Or.inl rfl⟩ ?_
  rintro q hq
  rw [mem_atlasDistortionRatioSet_iff] at hq
  rcases hq with rfl | ⟨s, hs_pos, rfl⟩
  · exact (hasPolySupDistortion_gromovPolyDistortion A K).one_le m
  · have hdiv : s.sectionSupSq / s.sectionL2Sq ≤ (gromovPolyDistortion A K m) ^ 2 := by
      rw [div_le_iff₀ hs_pos]
      have hrew : (gromovPolyDistortion A K m) ^ 2 * s.sectionL2Sq =
          gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq := by
        rw [gromovPolyDistortion_apply, mul_pow, sq_gromovAtlasConst, mul_comm 2 n, pow_mul]
      rw [hrew]
      exact sectionSupSq_le_gromov_lipschitz hLip s
    have hpoly_nn : 0 ≤ gromovPolyDistortion A K m :=
      ((hasPolySupDistortion_gromovPolyDistortion A K).pos m).le
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hpoly_nn)

/-- **Intrinsic Atlas Polynomial Distortion Theorem.** Under `HasLipschitzPotentials A K`, the
intrinsic distortion sequence `atlasSupDistortion A` satisfies `HasPolySupDistortion` with constant
`gromovAtlasConst A K` and exponent `n`. -/
theorem hasPolySupDistortion_atlasSupDistortion {A : HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : HasLipschitzPotentials A K) :
    BernsteinMarkov.HasPolySupDistortion (atlasSupDistortion A) (gromovAtlasConst A K) n := by
  rw [BernsteinMarkov.hasPolySupDistortion_iff]
  refine ⟨one_le_gromovAtlasConst A K, fun m ↦ ⟨?_, ?_⟩⟩
  · rw [atlasSupDistortion_apply]
    refine le_csSup ⟨gromovPolyDistortion A K m, ?_⟩ (Or.inl rfl)
    rintro q hq
    rw [mem_atlasDistortionRatioSet_iff] at hq
    rcases hq with rfl | ⟨s, hs_pos, rfl⟩
    · exact (hasPolySupDistortion_gromovPolyDistortion A K).one_le m
    · have hdiv : s.sectionSupSq / s.sectionL2Sq ≤ (gromovPolyDistortion A K m) ^ 2 := by
        rw [div_le_iff₀ hs_pos]
        have hrew : (gromovPolyDistortion A K m) ^ 2 * s.sectionL2Sq =
            gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq := by
          rw [gromovPolyDistortion_apply, mul_pow, sq_gromovAtlasConst, mul_comm 2 n, pow_mul]
        rw [hrew]
        exact sectionSupSq_le_gromov_lipschitz hLip s
      exact (Real.sqrt_le_sqrt hdiv).trans_eq
        (Real.sqrt_sq ((hasPolySupDistortion_gromovPolyDistortion A K).pos m).le)
  · simpa only [gromovPolyDistortion_apply] using atlasSupDistortion_le_gromovPolyDistortion hLip m

/-- Reverse global $L^2$-vs-supremum bound for a section with bounded range under a finite measure:
`s.sectionL2Sq ≤ (μ Set.univ).toReal * s.sectionSupSq`. -/
theorem sectionL2Sq_le_toReal_univ_mul_sectionSupSq [IsFiniteMeasure μ]
    {A : HermitianChartAtlas ι X μ n} {m : ℕ} (s : HolomorphicChartSection A m)
    (hbdd : BddAbove (Set.range s.normSq)) :
    s.sectionL2Sq ≤ (μ Set.univ).toReal * s.sectionSupSq := by
  by_cases hX : Nonempty X
  · rw [s.sectionL2Sq_apply, s.sectionSupSq_apply]
    have hconst : Integrable (fun _ : X ↦ sSup (Set.range s.normSq)) μ := integrable_const _
    calc
      (∫ x, s.normSq x ∂μ) ≤ ∫ _ : X, sSup (Set.range s.normSq) ∂μ :=
        integral_mono s.integrable_normSq hconst fun x ↦ le_csSup hbdd ⟨x, rfl⟩
      _ = (μ Set.univ).toReal * sSup (Set.range s.normSq) := by
        rw [integral_const, measureReal_def, smul_eq_mul]
  · have hemp : ∀ x : X, False := fun x ↦ hX ⟨x⟩
    have hμ0 : μ Set.univ = 0 := by
      have huniv : (Set.univ : Set X) = ∅ := eq_empty_iff_forall_notMem.mpr fun x _ ↦ hemp x
      rw [huniv, measure_empty]
    have hint0 : s.sectionL2Sq = 0 := by
      rw [s.sectionL2Sq_apply]
      have hzero_ae : s.normSq =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := ae_of_all μ fun x ↦ (hemp x).elim
      rw [integral_congr_ae hzero_ae, integral_zero]
    rw [hint0, hμ0, ENNReal.toReal_zero, zero_mul]

/-- **Two-Sided Global Gromov Sandwich (Finite Measure).** Under `[IsFiniteMeasure μ]` and
`HasLipschitzPotentials A K`, every `s : HolomorphicChartSection A m` satisfies both
`s.sectionL2Sq ≤ (μ Set.univ).toReal * s.sectionSupSq` and
`s.sectionSupSq ≤ gromovAtlasConstSq A K * (m + 1)^(2n) * s.sectionL2Sq`. -/
theorem two_sided_gromov_sandwich [IsFiniteMeasure μ] {A : HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : HasLipschitzPotentials A K) {m : ℕ} (s : HolomorphicChartSection A m) :
    s.sectionL2Sq ≤ (μ Set.univ).toReal * s.sectionSupSq ∧
      s.sectionSupSq ≤ gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq :=
  ⟨sectionL2Sq_le_toReal_univ_mul_sectionSupSq s (bddAbove_range_normSq_of_lipschitz hLip s),
    sectionSupSq_le_gromov_lipschitz hLip s⟩

/-- **Two-Sided Global Gromov Sandwich (Probability Measure).** When `μ(X) = 1`,
`s.sectionL2Sq ≤ s.sectionSupSq ≤ gromovAtlasConstSq A K * (m + 1)^(2n) * s.sectionL2Sq`. -/
theorem two_sided_gromov_sandwich_prob [IsProbabilityMeasure μ] {A : HermitianChartAtlas ι X μ n}
    {K : ℝ} (hLip : HasLipschitzPotentials A K) {m : ℕ} (s : HolomorphicChartSection A m) :
    s.sectionL2Sq ≤ s.sectionSupSq ∧
      s.sectionSupSq ≤ gromovAtlasConstSq A K * ((m : ℝ) + 1) ^ (2 * n) * s.sectionL2Sq := by
  have h := two_sided_gromov_sandwich hLip s
  simpa [measure_univ] using h

/-- **Continuous-Map Norm Sandwich (`BernsteinMarkov.l2Norm` Bridge).** On a compact probability
space `(X, μ)`, if `u : C(X, ℝ)` represents the pointwise norm of `s` (`∀ x, s.normSq x = u x ^ 2`),
then `BernsteinMarkov.l2Norm μ u ≤ ‖u‖ ≤ gromovPolyDistortion A K m * BernsteinMarkov.l2Norm μ u`.
-/
theorem continuous_norm_two_sided_gromov_prob [CompactSpace X] [OpensMeasurableSpace X]
    [IsProbabilityMeasure μ] {A : HermitianChartAtlas ι X μ n} {K : ℝ}
    (hLip : HasLipschitzPotentials A K) {m : ℕ} (s : HolomorphicChartSection A m)
    (u : C(X, ℝ)) (hu_eq : ∀ x : X, s.normSq x = (u x) ^ 2) :
    BernsteinMarkov.l2Norm μ u ≤ ‖u‖ ∧
      ‖u‖ ≤ gromovPolyDistortion A K m * BernsteinMarkov.l2Norm μ u := by
  refine ⟨BernsteinMarkov.l2Norm_le_norm_of_isProbabilityMeasure μ u, ?_⟩
  have hfun : (fun x : X ↦ ‖u x‖ ^ 2) = s.normSq := funext fun x ↦ by
    rw [Real.norm_eq_abs, sq_abs, hu_eq x]
  have hl2 : BernsteinMarkov.l2Norm μ u = Real.sqrt s.sectionL2Sq := by
    rw [BernsteinMarkov.l2Norm_apply, s.sectionL2Sq_apply, hfun]
  rw [hl2]
  have hrhs_nn : 0 ≤ gromovPolyDistortion A K m * Real.sqrt s.sectionL2Sq :=
    mul_nonneg ((hasPolySupDistortion_gromovPolyDistortion A K).pos m).le (Real.sqrt_nonneg _)
  rw [ContinuousMap.norm_le u hrhs_nn]
  intro x
  have hx_le : (u x) ^ 2 ≤ s.sectionSupSq := by
    rw [← hu_eq x, s.sectionSupSq_apply]
    exact le_csSup (bddAbove_range_normSq_of_lipschitz hLip s) ⟨x, rfl⟩
  calc
    ‖u x‖ = Real.sqrt ((u x) ^ 2) := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt s.sectionSupSq := Real.sqrt_le_sqrt hx_le
    _ ≤ gromovPolyDistortion A K m * Real.sqrt s.sectionL2Sq :=
      sqrt_sectionSupSq_le_gromovPolyDistortion hLip s

end GlobalGromovLipschitz

/-! ### Part 3: Concrete Classical Atlas Producers (Point Bergman & Two-Chart $\mathbb{P}^1$) -/

section ConcreteProducers

/-- **Concrete Atlas Producer 1: Zero-Dimensional Point Bergman Atlas** (`n = 0`) on `Unit`
equipped with Dirac probability measure `Measure.dirac ()` and flat metric potential `0`. -/
noncomputable def pointBergmanAtlas :
    HermitianChartAtlas Unit Unit (Measure.dirac ()) 0 where
  r₀ := 1
  hr₀ := zero_lt_one
  chart _ _ := ()
  potential _ _ := 0
  cVol := 1
  hcVol := zero_lt_one
  cover_half x := ⟨(), 0, fun j ↦ Fin.elim0 j, Subsingleton.elim () x⟩
  integral_chart_le _ g _ _ _ := by
    have huniv : PolydiscCauchy.uniformPolydisc (0 : Fin 0 → ℂ) 1 = Set.univ := by
      ext z
      simp only [PolydiscCauchy.mem_uniformPolydisc_iff, mem_univ, iff_true]
      exact fun j ↦ Fin.elim0 j
    have hvol : volume.real (Set.univ : Set (Fin 0 → ℂ)) = 1 := by
      rw [Measure.real, ← huniv, PolydiscCauchy.volume_uniformPolydisc 0 zero_le_one]
      simp
    rw [huniv, setIntegral_const, smul_eq_mul, hvol, one_mul, one_mul, integral_dirac]

/-- `@[simp]` outer radius of `pointBergmanAtlas`. -/
@[simp] theorem pointBergmanAtlas_r₀ : pointBergmanAtlas.r₀ = 1 := rfl

/-- `@[simp]` volume constant of `pointBergmanAtlas`. -/
@[simp] theorem pointBergmanAtlas_cVol : pointBergmanAtlas.cVol = 1 := rfl

/-- `@[simp]` potential evaluation of `pointBergmanAtlas`. -/
@[simp] theorem pointBergmanAtlas_potential (i : Unit) (z : Fin 0 → ℂ) :
    pointBergmanAtlas.potential i z = 0 := rfl

/-- Unconditional producer 1 for `HasLipschitzPotentials`: `pointBergmanAtlas` is `0`-Lipschitz. -/
theorem hasLipschitzPotentials_pointBergmanAtlas :
    HasLipschitzPotentials pointBergmanAtlas 0 := by
  rw [hasLipschitzPotentials_iff]
  intro _ _ _ _ _
  simp

/-- Unconditional producer 1 for `HasContinuousPotentials`: `pointBergmanAtlas` has continuous
potentials. -/
theorem hasContinuousPotentials_pointBergmanAtlas :
    HasContinuousPotentials pointBergmanAtlas :=
  hasContinuousPotentials_iff _ |>.mpr fun _ ↦ continuousOn_const

/-- **Concrete Section Producer 1:** Constant holomorphic section `c : ℂ` over `pointBergmanAtlas`
at tensor power `m : ℕ`. -/
noncomputable def pointConstSection (m : ℕ) (c : ℂ) :
    HolomorphicChartSection pointBergmanAtlas m where
  normSq _ := ‖c‖ ^ 2
  normSq_nonneg _ := sq_nonneg ‖c‖
  integrable_normSq := integrable_const _
  triv _ _ := c
  holomorphic_triv _ := differentiableOn_const c
  integrableOn_chart _ := by
    refine integrableOn_const ?_
    rw [pointBergmanAtlas_r₀, PolydiscCauchy.volume_uniformPolydisc 0 zero_le_one]
    exact ENNReal.ofReal_ne_top
  normSq_chart_eq _ _ _ := by simp

/-- `@[simp]` `normSq` evaluation of `pointConstSection`. -/
@[simp] theorem pointConstSection_normSq (m : ℕ) (c : ℂ) (x : Unit) :
    (pointConstSection m c).normSq x = ‖c‖ ^ 2 := rfl

/-- Exact $L^2$ energy `(pointConstSection m c).sectionL2Sq = ‖c‖ ^ 2`. -/
theorem pointConstSection_sectionL2Sq (m : ℕ) (c : ℂ) :
    (pointConstSection m c).sectionL2Sq = ‖c‖ ^ 2 := by
  rw [HolomorphicChartSection.sectionL2Sq_apply, integral_dirac, pointConstSection_normSq]

/-- Exact supremum squared norm `(pointConstSection m c).sectionSupSq = ‖c‖ ^ 2`. -/
theorem pointConstSection_sectionSupSq (m : ℕ) (c : ℂ) :
    (pointConstSection m c).sectionSupSq = ‖c‖ ^ 2 := by
  rw [HolomorphicChartSection.sectionSupSq_apply]
  have hrng : Set.range (pointConstSection m c).normSq = {‖c‖ ^ 2} := by
    ext y
    simp [eq_comm]
  rw [hrng, csSup_singleton]

private lemma measurableEmbedding_sum_inl (α β : Type*) [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (@Sum.inl α β) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩

/-- Normalized Fubini–Study area density `(π (1 + ‖z‖²)²)⁻¹` on the affine chart `ℂ` of `ℙ¹(ℂ)`. -/
noncomputable def fubiniStudyDensity (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹)

/-- `@[simp]` evaluation of `fubiniStudyDensity`. -/
@[simp] theorem fubiniStudyDensity_apply (z : ℂ) :
    fubiniStudyDensity z = ENNReal.ofReal ((Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹) := rfl

/-- Normalized Fubini–Study Borel measure `volume.withDensity fubiniStudyDensity` on `ℂ`. -/
noncomputable def fubiniStudyAffineMeasure : Measure ℂ := volume.withDensity fubiniStudyDensity

/-- `@[simp]` unfolding of `fubiniStudyAffineMeasure`. -/
@[simp] theorem fubiniStudyAffineMeasure_def :
    fubiniStudyAffineMeasure = volume.withDensity fubiniStudyDensity := rfl

/-- Global Fubini–Study measure on `ℙ¹(ℂ) ≃ ℂ ⊕ Unit`, pushing forward `fubiniStudyAffineMeasure`
along the open dense affine chart `Sum.inl : ℂ → ℂ ⊕ Unit` (with `[0 : 1] = ∞` having mass `0`). -/
noncomputable def fubiniStudyProjMeasure : Measure (ℂ ⊕ Unit) :=
  fubiniStudyAffineMeasure.map Sum.inl

/-- `@[simp]` unfolding of `fubiniStudyProjMeasure`. -/
@[simp] theorem fubiniStudyProjMeasure_def :
    fubiniStudyProjMeasure = fubiniStudyAffineMeasure.map Sum.inl := rfl

/-- Standard two-chart holomorphic atlas `Fin 2 → (Fin 1 → ℂ) → ℂ ⊕ Unit` of `ℙ¹(ℂ)`: chart `0`
is `z ↦ [1 : z_0] = Sum.inl (z 0)` and chart `1` is `w ↦ [w_0 : 1]` (`∞` at `w 0 = 0`,
`Sum.inl (w 0)⁻¹` for `w 0 ≠ 0`). -/
noncomputable def projLineChart (i : Fin 2) (z : Fin 1 → ℂ) : ℂ ⊕ Unit :=
  if i = 0 then Sum.inl (z 0) else if z 0 = 0 then Sum.inr () else Sum.inl (z 0)⁻¹

/-- `@[simp]` evaluation of `projLineChart` on the affine chart `i = 0`. -/
@[simp] theorem projLineChart_zero (z : Fin 1 → ℂ) : projLineChart 0 z = Sum.inl (z 0) := rfl

/-- `@[simp]` evaluation of `projLineChart` on the infinity chart `i = 1`. -/
@[simp] theorem projLineChart_one (z : Fin 1 → ℂ) :
    projLineChart 1 z = if z 0 = 0 then Sum.inr () else Sum.inl (z 0)⁻¹ := rfl

private lemma measurable_fubiniStudyDensity : Measurable fubiniStudyDensity := by
  have hc : Continuous (fun z : ℂ ↦ (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹) :=
    Continuous.inv₀ (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).pow 2))
      fun _ ↦ by positivity
  exact hc.measurable.ennreal_ofReal

private lemma integral_fubiniStudyProjMeasure {g : ℂ ⊕ Unit → ℝ} :
    ∫ x, g x ∂fubiniStudyProjMeasure =
      ∫ z : ℂ, (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * g (Sum.inl z) := by
  have hemb := measurableEmbedding_sum_inl ℂ Unit
  rw [fubiniStudyProjMeasure_def, hemb.integral_map, fubiniStudyAffineMeasure_def]
  rw [integral_withDensity_eq_integral_toReal_smul measurable_fubiniStudyDensity
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only [fubiniStudyDensity, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

private lemma integrable_fubiniStudyProjMeasure_iff {g : ℂ ⊕ Unit → ℝ} :
    Integrable g fubiniStudyProjMeasure ↔
      Integrable (fun z : ℂ ↦ (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * g (Sum.inl z)) volume := by
  have hemb := measurableEmbedding_sum_inl ℂ Unit
  rw [fubiniStudyProjMeasure_def, hemb.integrable_map_iff, fubiniStudyAffineMeasure_def]
  rw [integrable_withDensity_iff_integrable_smul' measurable_fubiniStudyDensity
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [fubiniStudyDensity, smul_eq_mul, Function.comp_apply]
  rw [ENNReal.toReal_ofReal (by positivity)]

private lemma setIntegral_fin1_uniformPolydisc_two (H : ℂ → ℝ) :
    (∫ z in PolydiscCauchy.uniformPolydisc (0 : Fin 1 → ℂ) 2, H (z 0)) =
      ∫ w in Metric.ball (0 : ℂ) 2, H w ∧
    (IntegrableOn (fun z : Fin 1 → ℂ ↦ H (z 0))
        (PolydiscCauchy.uniformPolydisc 0 2) volume ↔
      IntegrableOn H (Metric.ball (0 : ℂ) 2) volume) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℂ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  have he_apply : ∀ z : Fin 1 → ℂ, e z = z 0 := fun _ ↦ rfl
  have hpre : e ⁻¹' Metric.ball (0 : ℂ) 2 =
      PolydiscCauchy.uniformPolydisc (0 : Fin 1 → ℂ) 2 := by
    ext z
    rw [mem_preimage, he_apply, mem_ball_zero_iff,
      PolydiscCauchy.mem_uniformPolydisc_iff, Fin.forall_fin_one]
    simp
  refine ⟨?_, ?_⟩
  · have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding H (Metric.ball (0 : ℂ) 2)
    rwa [hpre] at h1
  · have h2 := hmp.integrableOn_comp_preimage (f := H) (s := Metric.ball (0 : ℂ) 2)
      e.measurableEmbedding
    rwa [hpre] at h2

/-- Half-radius unit-disc covering of `ℂ ⊕ Unit` by the two projective charts `projLineChart 0`
and `projLineChart 1` at outer radius `r₀ = 2`. -/
theorem projLineChart_cover_half (x : ℂ ⊕ Unit) :
    ∃ i : Fin 2, ∃ z ∈ PolydiscCauchy.closedPolydisc (0 : Fin 1 → ℂ) (fun _ ↦ (2 : ℝ) / 2),
      projLineChart i z = x := by
  rcases x with c | u
  · rcases le_or_gt ‖c‖ 1 with hle | hgt
    · refine ⟨0, fun _ ↦ c, ?_, rfl⟩
      rw [PolydiscCauchy.mem_closedPolydisc_iff, Fin.forall_fin_one, Pi.zero_apply, dist_zero_right]
      linarith
    · have hc0 : c ≠ 0 := by
        rintro rfl
        norm_num at hgt
      have hcinv0 : c⁻¹ ≠ 0 := inv_ne_zero hc0
      refine ⟨1, fun _ ↦ c⁻¹, ?_, ?_⟩
      · rw [PolydiscCauchy.mem_closedPolydisc_iff, Fin.forall_fin_one, Pi.zero_apply,
          dist_zero_right, norm_inv]
        have hle1 : ‖c‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
        linarith
      · simp only [projLineChart_one, hcinv0, ↓reduceIte, inv_inv]
  · cases u
    refine ⟨1, 0, ?_, by simp⟩
    rw [PolydiscCauchy.mem_closedPolydisc_iff]
    intro _
    norm_num

/-- Volume comparison inequality `(25 π)⁻¹ * ∫_{Δ(0, 2)} g (projLineChart i z) ≤ ∫ g ∂μ_FS` across
both projective charts `i ∈ Fin 2`. -/
theorem projLineChart_integral_le (i : Fin 2) (g : ℂ ⊕ Unit → ℝ)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g fubiniStudyProjMeasure)
    (hg_chart : IntegrableOn (fun z ↦ g (projLineChart i z))
      (PolydiscCauchy.uniformPolydisc 0 2) volume) :
    (25 * Real.pi)⁻¹ *
      (∫ z in PolydiscCauchy.uniformPolydisc 0 2, g (projLineChart i z)) ≤
      ∫ x, g x ∂fubiniStudyProjMeasure := by
  let F : ℂ → ℝ := fun z ↦ (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * g (Sum.inl z)
  have hF_int : Integrable F volume := integrable_fubiniStudyProjMeasure_iff.mp hg_int
  have hF_nn : ∀ z, 0 ≤ F z := fun z ↦ mul_nonneg (by positivity) (hg_nn _)
  rw [integral_fubiniStudyProjMeasure]
  by_cases hi : i = 0
  · subst hi
    simp only [projLineChart, ↓reduceIte] at hg_chart ⊢
    have hconv := setIntegral_fin1_uniformPolydisc_two (fun w ↦ g (Sum.inl w))
    have hball_int : IntegrableOn (fun w ↦ g (Sum.inl w)) (Metric.ball (0 : ℂ) 2) volume :=
      hconv.2.mp hg_chart
    rw [hconv.1, ← integral_const_mul]
    have hpt : ∀ w ∈ Metric.ball (0 : ℂ) 2, (25 * Real.pi)⁻¹ * g (Sum.inl w) ≤ F w := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      have hsq : ‖w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
      have hpow2 : (1 + ‖w‖ ^ 2) ^ 2 ≤ 25 := by nlinarith [sq_nonneg ‖w‖]
      have hden : Real.pi * (1 + ‖w‖ ^ 2) ^ 2 ≤ 25 * Real.pi := by nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) hden) (hg_nn (Sum.inl w))
    exact (setIntegral_mono_on (hball_int.const_mul _) hF_int.integrableOn
      isOpen_ball.measurableSet hpt).trans
      (setIntegral_le_integral hF_int (ae_of_all _ hF_nn))
  · simp only [projLineChart, hi, ↓reduceIte] at hg_chart ⊢
    let H : ℂ → ℝ := fun w ↦ g (if w = 0 then Sum.inr () else Sum.inl w⁻¹)
    have hconv := setIntegral_fin1_uniformPolydisc_two H
    have hH_int : IntegrableOn H (Metric.ball (0 : ℂ) 2) volume := hconv.2.mp hg_chart
    let s : Set ℂ := Metric.ball (0 : ℂ) 2 \ {0}
    have hs_meas : MeasurableSet s := isOpen_ball.measurableSet.diff (measurableSet_singleton 0)
    have hs_ae : (s : Set ℂ) =ᵐ[volume] Metric.ball (0 : ℂ) 2 :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))
    have hs_int : IntegrableOn (fun w ↦ g (Sum.inl w⁻¹)) s volume := by
      refine (hH_int.mono_set sdiff_subset).congr_fun (fun w hw ↦ ?_) hs_meas
      have hw0 : w ≠ 0 := hw.2
      simp [H, hw0]
    have heq_ball : (∫ w in Metric.ball (0 : ℂ) 2, H w) = ∫ w in s, g (Sum.inl w⁻¹) := by
      rw [← setIntegral_congr_set hs_ae]
      refine setIntegral_congr_fun hs_meas fun w hw ↦ ?_
      have hw0 : w ≠ 0 := hw.2
      simp [H, hw0]
    change (25 * Real.pi)⁻¹ *
      (∫ z in PolydiscCauchy.uniformPolydisc (0 : Fin 1 → ℂ) 2, H (z 0)) ≤ ∫ z : ℂ, F z
    rw [hconv.1, heq_ball, ← integral_const_mul]
    let f' : ℂ → ℂ →L[ℝ] ℂ := fun w ↦
      (ContinuousLinearMap.toSpanSingleton ℂ (-(w ^ 2)⁻¹)).restrictScalars ℝ
    have hfderiv : ∀ w ∈ s, HasFDerivWithinAt (Inv.inv : ℂ → ℂ) (f' w) s w := fun w hw ↦
      ((hasDerivAt_inv hw.2).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hinj : InjOn (Inv.inv : ℂ → ℂ) s := inv_injective.injOn
    have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
      volume hs_meas hfderiv hinj F
    have hrhs_int : IntegrableOn (fun w ↦ |(f' w).det| • F w⁻¹) s volume :=
      (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        volume hs_meas hfderiv hinj F).mp hF_int.integrableOn
    have hdet : ∀ w : ℂ, |(f' w).det| = (‖w‖ ^ 4)⁻¹ := fun w ↦ by
      have hd : (f' w).det = (‖w‖ ^ 4)⁻¹ := by
        simp [f', ContinuousLinearMap.det, LinearMap.det_restrictScalars,
          Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq, ← pow_mul]
      rw [hd, abs_of_nonneg (by positivity)]
    have hpt : ∀ w ∈ s, (25 * Real.pi)⁻¹ * g (Sum.inl w⁻¹) ≤ |(f' w).det| • F w⁻¹ := by
      intro w hw
      have hw_lt : ‖w‖ < 2 := mem_ball_zero_iff.mp hw.1
      have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw.2
      rw [hdet w, smul_eq_mul]
      dsimp only [F]
      have halg : (‖w‖ ^ 4)⁻¹ * ((Real.pi * (1 + ‖w⁻¹‖ ^ 2) ^ 2)⁻¹ * g (Sum.inl w⁻¹)) =
          (Real.pi * (1 + ‖w‖ ^ 2) ^ 2)⁻¹ * g (Sum.inl w⁻¹) := by
        rw [norm_inv]
        have hpos1 : 1 + (‖w‖⁻¹) ^ 2 ≠ 0 := by positivity
        have hpos2 : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hw_ne, hpos1, hpos2, hpi]
        ring
      rw [halg]
      have hsq : ‖w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
      have hpow2 : (1 + ‖w‖ ^ 2) ^ 2 ≤ 25 := by nlinarith [sq_nonneg ‖w‖]
      have hden : Real.pi * (1 + ‖w‖ ^ 2) ^ 2 ≤ 25 * Real.pi := by nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) hden) (hg_nn (Sum.inl w⁻¹))
    exact (setIntegral_mono_on (hs_int.const_mul _) hrhs_int hs_meas hpt).trans
      (hjac.symm.trans_le (setIntegral_le_integral hF_int (ae_of_all _ hF_nn)))

/-- **Concrete Atlas Producer 2: Two-Chart Fubini–Study Atlas on $\mathbb{P}^1(\mathbb{C})$**
(`n = 1`, `r₀ = 2`, `cVol = (25 π)⁻¹`), covering `ℂ ⊕ Unit` by the closed unit discs `‖z‖ ≤ 1`
and `‖w‖ ≤ 1` in the affine and infinity charts with local Kähler potential
`FubiniStudySup.fubiniStudyPotential`. -/
noncomputable def fubiniStudyProjLineAtlas :
    HermitianChartAtlas (Fin 2) (ℂ ⊕ Unit) fubiniStudyProjMeasure 1 where
  r₀ := 2
  hr₀ := zero_lt_two
  chart := projLineChart
  potential _ z := FubiniStudySup.fubiniStudyPotential (z 0)
  cVol := (25 * Real.pi)⁻¹
  hcVol := by positivity
  cover_half := projLineChart_cover_half
  integral_chart_le := projLineChart_integral_le

/-- `@[simp]` outer radius of `fubiniStudyProjLineAtlas`. -/
@[simp] theorem fubiniStudyProjLineAtlas_r₀ : fubiniStudyProjLineAtlas.r₀ = 2 := rfl

/-- `@[simp]` volume constant of `fubiniStudyProjLineAtlas`. -/
@[simp] theorem fubiniStudyProjLineAtlas_cVol :
    fubiniStudyProjLineAtlas.cVol = (25 * Real.pi)⁻¹ := rfl

/-- `@[simp]` chart map of `fubiniStudyProjLineAtlas`. -/
@[simp] theorem fubiniStudyProjLineAtlas_chart (i : Fin 2) (z : Fin 1 → ℂ) :
    fubiniStudyProjLineAtlas.chart i z = projLineChart i z := rfl

/-- `@[simp]` potential evaluation of `fubiniStudyProjLineAtlas`. -/
@[simp] theorem fubiniStudyProjLineAtlas_potential (i : Fin 2) (z : Fin 1 → ℂ) :
    fubiniStudyProjLineAtlas.potential i z = FubiniStudySup.fubiniStudyPotential (z 0) := rfl

/-- Unconditional producer 2 for `HasLipschitzPotentials`: `fubiniStudyProjLineAtlas` has
`(1 / 2)`-Lipschitz potentials on `uniformPolydisc 0 2`. -/
theorem hasLipschitzPotentials_fubiniStudyProjLineAtlas :
    HasLipschitzPotentials fubiniStudyProjLineAtlas (1 / 2) := by
  rw [hasLipschitzPotentials_iff]
  intro _ z _ w _
  rw [fubiniStudyProjLineAtlas_potential, fubiniStudyProjLineAtlas_potential]
  exact (FubiniStudySup.abs_fubiniStudyPotential_sub_le (z 0) (w 0)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist z w 0) (by norm_num))

/-- Unconditional producer 2 for `HasContinuousPotentials`: `fubiniStudyProjLineAtlas` has
continuous potentials on `closedPolydisc 0 (fun _ ↦ 2)`. -/
theorem hasContinuousPotentials_fubiniStudyProjLineAtlas :
    HasContinuousPotentials fubiniStudyProjLineAtlas := by
  rw [hasContinuousPotentials_iff]
  intro _
  exact (FubiniStudySup.continuous_fubiniStudyPotential.comp (continuous_apply 0)).continuousOn

/-- Evaluation of any complex polynomial `p : Polynomial ℂ` is entire (`Differentiable ℂ`). -/
theorem differentiable_polynomial_eval (p : Polynomial ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ p.eval w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    exact hp.add hq
  | monomial k a =>
    simp_rw [Polynomial.eval_monomial]
    have hpow : Differentiable ℂ (fun w : ℂ ↦ w ^ k) := by
      induction k with
      | zero =>
        simp_rw [pow_zero]
        exact differentiable_const (1 : ℂ)
      | succ k ih =>
        simp_rw [pow_succ]
        exact ih.mul (fun _ ↦ differentiableAt_id)
    exact (differentiable_const a).mul hpow

/-- Two-chart Hermitian transition identity matching global `Sum.elim` Fubini–Study section norms
with `p` in chart `0` and `fubiniStudyReciprocal m p` in chart `1`. -/
theorem fubiniStudyChart_normSq_eq {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m)
    (i : Fin 2) (z : Fin 1 → ℂ) :
    Sum.elim (FubiniStudySup.fubiniStudyNormSq m p) (fun _ : Unit ↦ ‖p.coeff m‖ ^ 2)
        (projLineChart i z) =
      ‖(if i = 0 then p.eval (z 0) else (FubiniStudySup.fubiniStudyReciprocal m p).eval (z 0))‖ ^ 2
        * Real.exp (-2 * (m : ℝ) * FubiniStudySup.fubiniStudyPotential (z 0)) := by
  by_cases hi : i = 0
  · subst hi
    simp only [projLineChart, ↓reduceIte, Sum.elim_inl]
    exact FubiniStudySup.fubiniStudyNormSq_eq_mul_exp m p (z 0)
  · simp only [projLineChart, hi, ↓reduceIte]
    by_cases hz0 : z 0 = 0
    · simp only [hz0, ↓reduceIte, Sum.elim_inr,
        FubiniStudySup.eval_zero_fubiniStudyReciprocal, FubiniStudySup.fubiniStudyPotential_zero,
        mul_zero, Real.exp_zero, mul_one]
    · simp only [hz0, ↓reduceIte, Sum.elim_inl]
      have hinv : FubiniStudySup.fubiniStudyNormSq m p (z 0)⁻¹ =
          FubiniStudySup.fubiniStudyNormSq m (FubiniStudySup.fubiniStudyReciprocal m p) (z 0) := by
        have h1 := FubiniStudySup.fubiniStudyNormSq_fubiniStudyReciprocal_inv hp (inv_ne_zero hz0)
        rw [inv_inv] at h1
        exact h1.symm
      rw [hinv, FubiniStudySup.fubiniStudyNormSq_eq_mul_exp]

/-- Global `fubiniStudyProjMeasure`-integrability of the projective Fubini–Study section norm. -/
theorem integrable_fubiniStudy_sumElim {m : ℕ} {p : Polynomial ℂ} (hp : p.natDegree ≤ m) :
    Integrable
      (Sum.elim (FubiniStudySup.fubiniStudyNormSq m p) (fun _ : Unit ↦ ‖p.coeff m‖ ^ 2))
      fubiniStudyProjMeasure := by
  rw [integrable_fubiniStudyProjMeasure_iff]
  have hbase := (FubiniStudySup.integrable_fubiniStudyL2_integrand hp).const_mul (Real.pi)⁻¹
  refine hbase.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Sum.elim_inl]
  rw [FubiniStudySup.fubiniStudyNormSq_apply, pow_add]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : (1 + ‖z‖ ^ 2) ^ m ≠ 0 := by positivity
  have h2 : (1 + ‖z‖ ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, h1, h2]

/-- **Concrete Section Producer 2:** Global holomorphic section on `ℙ¹(ℂ)` attached to any
polynomial `p : Polynomial ℂ` of degree `p.natDegree ≤ m` over `fubiniStudyProjLineAtlas`. -/
noncomputable def fubiniStudyChartSection {m : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ m) :
    HolomorphicChartSection fubiniStudyProjLineAtlas m where
  normSq := Sum.elim (FubiniStudySup.fubiniStudyNormSq m p) (fun _ ↦ ‖p.coeff m‖ ^ 2)
  normSq_nonneg := Sum.rec (FubiniStudySup.fubiniStudyNormSq_nonneg m p) (fun _ ↦ sq_nonneg _)
  integrable_normSq := integrable_fubiniStudy_sumElim hp
  triv i z :=
    if i = 0 then p.eval (z 0) else (FubiniStudySup.fubiniStudyReciprocal m p).eval (z 0)
  holomorphic_triv i := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact ((differentiable_polynomial_eval p).comp (differentiable_apply 0)).differentiableOn
    · simp only [hi, ↓reduceIte]
      exact ((differentiable_polynomial_eval (FubiniStudySup.fubiniStudyReciprocal m p)).comp
        (differentiable_apply 0)).differentiableOn
  integrableOn_chart i := by
    let q : Polynomial ℂ := if i = 0 then p else FubiniStudySup.fubiniStudyReciprocal m p
    let G : (Fin 1 → ℂ) → ℝ := fun z ↦
      ‖q.eval (z 0)‖ ^ 2 * Real.exp (-2 * (m : ℝ) * FubiniStudySup.fubiniStudyPotential (z 0))
    have hcont : Continuous G :=
      ((((differentiable_polynomial_eval q).continuous.comp (continuous_apply 0)).norm).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (FubiniStudySup.continuous_fubiniStudyPotential.comp (continuous_apply 0))))
    have hintG : IntegrableOn G (PolydiscCauchy.uniformPolydisc (0 : Fin 1 → ℂ) 2) volume := by
      rw [PolydiscCauchy.uniformPolydisc_def]
      exact (hcont.continuousOn.integrableOn_compact
        (PolydiscCauchy.isCompact_closedPolydisc 0 _)).mono_set
        (PolydiscCauchy.openPolydisc_subset_closedPolydisc 0 _)
    refine hintG.congr_fun (fun z _ ↦ ?_) (PolydiscCauchy.isOpen_uniformPolydisc 0 2).measurableSet
    rw [fubiniStudyProjLineAtlas_chart, fubiniStudyChart_normSq_eq hp i z]
    by_cases hi : i = 0
    · simp [G, q, hi]
    · simp [G, q, hi]
  normSq_chart_eq i z _ := fubiniStudyChart_normSq_eq hp i z

/-- `@[simp]` `normSq` evaluation of `fubiniStudyChartSection` on affine points `Sum.inl z`. -/
@[simp] theorem fubiniStudyChartSection_normSq_inl {m : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ m)
    (z : ℂ) :
    (fubiniStudyChartSection p hp).normSq (Sum.inl z) =
      FubiniStudySup.fubiniStudyNormSq m p z := rfl

/-- `@[simp]` `normSq` evaluation of `fubiniStudyChartSection` at infinity `Sum.inr ()`. -/
@[simp] theorem fubiniStudyChartSection_normSq_inr {m : ℕ} (p : Polynomial ℂ)
    (hp : p.natDegree ≤ m) :
    (fubiniStudyChartSection p hp).normSq (Sum.inr ()) = ‖p.coeff m‖ ^ 2 := rfl

/-- Unconditional `HolomorphicChartSection` producer: constant section `1 ∈ H^0(ℙ¹, O(m))`. -/
noncomputable def fubiniStudyOneSection (m : ℕ) :
    HolomorphicChartSection fubiniStudyProjLineAtlas m :=
  fubiniStudyChartSection 1 (by simp)

/-- `@[simp]` unfolding of `fubiniStudyOneSection`. -/
@[simp] theorem fubiniStudyOneSection_def (m : ℕ) :
    fubiniStudyOneSection m = fubiniStudyChartSection 1 (by simp) := rfl

/-- Unconditional `HolomorphicChartSection` producer: monomial section `X^m ∈ H^0(ℙ¹, O(m))`. -/
noncomputable def fubiniStudyMonomialSection (m : ℕ) :
    HolomorphicChartSection fubiniStudyProjLineAtlas m :=
  fubiniStudyChartSection (Polynomial.X ^ m) (by simp)

/-- `@[simp]` unfolding of `fubiniStudyMonomialSection`. -/
@[simp] theorem fubiniStudyMonomialSection_def (m : ℕ) :
    fubiniStudyMonomialSection m = fubiniStudyChartSection (Polynomial.X ^ m) (by simp) := rfl

/-- **Exact $L^2$ Identification:** `(fubiniStudyChartSection p hp).sectionL2Sq` equals
`FubiniStudySup.fubiniStudyL2Sq m p`. -/
@[simp]
theorem fubiniStudyChartSection_sectionL2Sq {m : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ m) :
    (fubiniStudyChartSection p hp).sectionL2Sq = FubiniStudySup.fubiniStudyL2Sq m p := by
  rw [HolomorphicChartSection.sectionL2Sq_apply, integral_fubiniStudyProjMeasure,
    FubiniStudySup.fubiniStudyL2Sq_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [fubiniStudyChartSection_normSq_inl, FubiniStudySup.fubiniStudyNormSq_apply, pow_add]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : (1 + ‖z‖ ^ 2) ^ m ≠ 0 := by positivity
  have h2 : (1 + ‖z‖ ^ 2) ^ 2 ≠ 0 := by positivity
  field_simp [hpi, h1, h2]

/-- **Exact Supremum Identification:** `(fubiniStudyChartSection p hp).sectionSupSq` equals
`FubiniStudySup.fubiniStudySupSq m p`. -/
@[simp]
theorem fubiniStudyChartSection_sectionSupSq {m : ℕ} (p : Polynomial ℂ) (hp : p.natDegree ≤ m) :
    (fubiniStudyChartSection p hp).sectionSupSq = FubiniStudySup.fubiniStudySupSq m p := by
  rw [HolomorphicChartSection.sectionSupSq_apply, FubiniStudySup.fubiniStudySupSq_def]
  congr 1
  ext y
  simp only [mem_range, mem_insert_iff]
  constructor
  · rintro ⟨z | ⟨⟩, rfl⟩
    · exact Or.inr ⟨z, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨z, rfl⟩)
    · exact ⟨Sum.inr (), rfl⟩
    · exact ⟨Sum.inl z, rfl⟩

/-- Concrete ratio producer: `sqrt (m + 1) ∈ atlasDistortionRatioSet fubiniStudyProjLineAtlas m`. -/
theorem sqrt_add_one_mem_atlasDistortionRatioSet_fubiniStudy (m : ℕ) :
    Real.sqrt ((m : ℝ) + 1) ∈ atlasDistortionRatioSet fubiniStudyProjLineAtlas m := by
  have hl2 : (fubiniStudyOneSection m).sectionL2Sq = ((m : ℝ) + 1)⁻¹ := by
    rw [fubiniStudyOneSection_def, fubiniStudyChartSection_sectionL2Sq,
      FubiniStudySup.fubiniStudyL2Sq_one]
  have hsup : (fubiniStudyOneSection m).sectionSupSq = 1 := by
    rw [fubiniStudyOneSection_def, fubiniStudyChartSection_sectionSupSq,
      FubiniStudySup.fubiniStudySupSq_one]
  have hl2_pos : 0 < (fubiniStudyOneSection m).sectionL2Sq := by
    rw [hl2]
    positivity
  refine Or.inr ⟨fubiniStudyOneSection m, hl2_pos, ?_⟩
  rw [hsup, hl2, div_inv_eq_mul, one_mul]

end ConcreteProducers

end AlgebraicGeometry.Arakelov.ChartSupAtlas
