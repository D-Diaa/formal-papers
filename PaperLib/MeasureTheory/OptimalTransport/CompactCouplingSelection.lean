/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.OptimalTransport.Cost.WeakConvergence
import TauCeti.MeasureTheory.OptimalTransport.Disintegration
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Measurable Selection of Optimal Couplings and Three-Plan Disintegration

This module establishes the Kuratowski--Ryll-Nardzewski measurable selection theorem for optimal
transport plans on compact metric spaces (Ambrosio--Gigli--Savaré, *Gradient Flows in Metric Spaces
and in the Space of Probability Measures*, Lemma 12.4.7), together with the three-plan
disintegration and fiberwise optimal gluing theorem:

1. **Continuity of transport cost on compact metric spaces**: for a continuous nonnegative cost
   `c : X × X → ℝ≥0` on a compact metric Borel space `X`, the functional
   `(μ₀, μ₁) ↦ TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) μ₀ μ₁` is weakly continuous on
   `ProbabilityMeasure X × ProbabilityMeasure X`
   (`MeasureTheory.continuous_transportCost_of_continuous`).
2. **Measurable selection of optimal couplings**: using compactness and metrizability of
   `ProbabilityMeasure (X × X)`, closedness of the optimal-coupling locus, and
   `TauCeti.exists_measurable_forall_mem`, we construct a universal Borel measurable selector
   `ProbabilityMeasure X × ProbabilityMeasure X → ProbabilityMeasure (X × X)`
   (`MeasureTheory.exists_measurable_selector_isOptimalCoupling`), measurable and Markov-kernel
   selections for pairs of Markov kernels `κ₀, κ₁ : Kernel Y X`
   (`MeasureTheory.exists_measurable_isOptimalCoupling_of_continuous`,
   `MeasureTheory.exists_kernel_isOptimalCoupling`), and specializations to the quadratic cost
   `edist z.1 z.2 ^ 2` and $2$-Wasserstein distance `TauCeti.wassersteinEDist 2`.
3. **Three-plan disintegration and gluing**: given finite couplings `π₀` of `(ν, μ₀)` and `π₁` of
   `(ν, μ₁)` with standard Borel target `X` and a Markov kernel `γ_cond : Kernel Y (X × X)`
   coupling `π₀.condKernel y` and `π₁.condKernel y` for `ν`-a.e. `y`,
   `MeasureTheory.threePlan ν γ_cond` (`ν ⊗ₘ γ_cond`) has `(y, x₀)`-marginal `π₀`,
   `(y, x₁)`-marginal `π₁`, and iterated `lintegral`
   (`MeasureTheory.exists_threePlan_with_marginals_and_lintegral`). On compact metric `X`, choosing
   `γ_cond` via quadratic measurable selection yields a three-plan realizing
   `∫⁻ y, TauCeti.wassersteinEDist 2 (π₀.condKernel y) (π₁.condKernel y) ^ 2 ∂ν`
   (`MeasureTheory.exists_threePlan_optimal_fibers`).
4. **Examples and counterexample**: specializations to `Unit`, two-point antipodal fibers in
   `[0, 1]`, and moving Dirac masses on `[0, 1]`, together with a bounded lower semicontinuous
   off-diagonal cost on `[0, 1]` showing that weak continuity fails without `Continuous c`.

## Main definitions

- `MeasureTheory.threePlan`: the three-marginal plan `ν ⊗ₘ γ_cond` on `Y × X × X`.

## Main results

- `MeasureTheory.continuous_transportCost_of_continuous`: weak continuity of optimal transport cost
  for a continuous nonnegative cost on a compact metric Borel space.
- `MeasureTheory.exists_measurable_selector_isOptimalCoupling`: universal Borel measurable selector
  on `ProbabilityMeasure X × ProbabilityMeasure X`.
- `MeasureTheory.exists_measurable_isOptimalCoupling_of_continuous`,
  `MeasureTheory.exists_kernel_isOptimalCoupling`: measurable and Markov-kernel optimal coupling
  selections for continuous nonnegative costs.
- `MeasureTheory.exists_measurable_isOptimalCoupling_edist_sq`,
  `MeasureTheory.exists_kernel_isOptimalCoupling_edist_sq`,
  `MeasureTheory.exists_measurable_wassersteinTwo_optimalCoupling`,
  `MeasureTheory.exists_kernel_wassersteinTwo_optimalCoupling`: quadratic-cost and
  $2$-Wasserstein measurable selections.
- `MeasureTheory.threePlan_def`, `MeasureTheory.threePlan_zero_left`,
  `MeasureTheory.threePlan_zero_right`, `MeasureTheory.fst_threePlan`,
  `MeasureTheory.snd_threePlan`, `MeasureTheory.map_prodMap_id_fst_threePlan`,
  `MeasureTheory.map_prodMap_id_snd_threePlan`, `MeasureTheory.lintegral_threePlan`,
  `MeasureTheory.map_prodMap_id_fst_threePlan_eq`, `MeasureTheory.map_prodMap_id_snd_threePlan_eq`,
  `MeasureTheory.exists_threePlan_with_marginals_and_lintegral`,
  `MeasureTheory.exists_threePlan_optimal_fibers`: three-plan API, gluing, and fiberwise
  $W_2$-optimal gluing.
- `MeasureTheory.exists_measurable_isOptimalCoupling_unit`,
  `MeasureTheory.exists_threePlan_optimal_fibers_twoPoint`,
  `MeasureTheory.exists_measurable_wassersteinTwo_optimalCoupling_unitInterval`,
  `MeasureTheory.exists_lowerSemicontinuous_not_continuous_transportCost_unitInterval`: concrete
  examples on `Unit` and `[0, 1]` and a lower semicontinuous counterexample to weak continuity.

## References

- L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows: In Metric Spaces and in the Space of
  Probability Measures*, Lectures in Mathematics ETH Zürich, Birkhäuser Basel, 2005,
  doi:10.1007/978-3-7643-8722-8, ISBN 978-3-7643-8721-1 (Lemma 12.4.7).
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, doi:10.1007/978-3-540-71050-9, ISBN 978-3-540-71049-3.
- D. H. Wagner, *Survey of Measurable Selection Theorems*, SIAM J. Control Optim. **15** (1977),
  no. 5, 859--903, doi:10.1137/0315056.

## Tags

optimal transport, measurable selection, Kuratowski-Ryll-Nardzewski, compact metric space,
three-plan, disintegration, Wasserstein distance
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

private lemma separableSpace_of_compactSpace (X : Type*) [PseudoMetricSpace X] [CompactSpace X] :
    TopologicalSpace.SeparableSpace X :=
  TopologicalSpace.isSeparable_univ_iff.1 (isCompact_univ (X := X)).totallyBounded.isSeparable

/-! ### 1. Weak continuity of transport cost on compact metric spaces -/

section CostContinuity

private def diagOscCost {X : Type*} [PseudoMetricSpace X] (M : ℝ≥0) (r : ℝ) : X × X → ℝ≥0∞ :=
  fun p ↦ if edist p.1 p.2 ≤ ENNReal.ofReal r then 0 else (M : ℝ≥0∞)

private lemma diagOscCost_comm {X : Type*} [PseudoMetricSpace X] (M : ℝ≥0) (r : ℝ) (x y : X) :
    diagOscCost M r (x, y) = diagOscCost M r (y, x) := by
  simp only [diagOscCost, edist_comm]

private lemma diagOscCost_le {X : Type*} [PseudoMetricSpace X] (M : ℝ≥0) (r : ℝ) (z : X × X) :
    diagOscCost M r z ≤ (M : ℝ≥0∞) := by
  by_cases h : edist z.1 z.2 ≤ ENNReal.ofReal r <;> simp [diagOscCost, h]

private lemma measurable_diagOscCost {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (X × X)] (M : ℝ≥0) (r : ℝ) :
    Measurable (diagOscCost (X := X) M r) :=
  Measurable.ite (isClosed_le continuous_edist continuous_const).measurableSet
    measurable_const measurable_const

private lemma lowerSemicontinuous_diagOscCost {X : Type*} [PseudoMetricSpace X]
    (M : ℝ≥0) (r : ℝ) : LowerSemicontinuous (diagOscCost (X := X) M r) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_
  by_cases ha : (M : ℝ≥0∞) ≤ a
  · have huniv : diagOscCost (X := X) M r ⁻¹' Iic a = univ := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (diagOscCost_le M r p).trans ha
    rw [huniv]
    exact isClosed_univ
  · have ha' : a < (M : ℝ≥0∞) := lt_of_not_ge ha
    have hset : diagOscCost (X := X) M r ⁻¹' Iic a =
        {p : X × X | edist p.1 p.2 ≤ ENNReal.ofReal r} := by
      ext p
      by_cases hp : edist p.1 p.2 ≤ ENNReal.ofReal r
      · simp [diagOscCost, hp]
      · simp [diagOscCost, hp, ha'.not_ge]
    rw [hset]
    exact isClosed_le continuous_edist continuous_const

private lemma transportCost_le_add_diagOscCost {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {c : X × X → ℝ≥0} (hc : Continuous c) {M : ℝ≥0}
    (hM : ∀ z : X × X, c z ≤ M) {ε : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hcδ : ∀ z₁ z₂ : X × X, dist z₁ z₂ < δ → dist (c z₁) (c z₂) < (ε : ℝ))
    (μ₁ μ₂ ν₁ ν₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) μ₁ ν₁ ≤
      TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) μ₂ ν₂ +
        TauCeti.transportCost (diagOscCost M (δ / 2)) μ₁ μ₂ +
        TauCeti.transportCost (diagOscCost M (δ / 2)) ν₂ ν₁ +
        ((ε : ℝ≥0∞) + (ε : ℝ≥0∞)) := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_compactSpace X
  have : PolishSpace X := inferInstance
  have : StandardBorelSpace X := inferInstance
  let c' : X × X → ℝ≥0∞ := fun z ↦ (c z : ℝ≥0∞)
  let ω : X × X → ℝ≥0∞ := diagOscCost M (δ / 2)
  have hc'_lsc : LowerSemicontinuous c' := (ENNReal.continuous_coe.comp hc).lowerSemicontinuous
  have hω_lsc : LowerSemicontinuous ω := lowerSemicontinuous_diagOscCost M (δ / 2)
  have hc'_meas : Measurable c' := hc'_lsc.measurable
  have hω_meas : Measurable ω := measurable_diagOscCost M (δ / 2)
  -- Step 1: Pointwise triangle-type envelopes using the truncated oscillation cost `ω`.
  have hstep_of_dist : ∀ z₁ z₂ : X × X, dist z₁ z₂ < δ → c' z₁ ≤ c' z₂ + (ε : ℝ≥0∞) := by
    intro z₁ z₂ hz
    have hreal : (c z₁ : ℝ) ≤ (c z₂ : ℝ) + (ε : ℝ) := by
      have h1 : (c z₁ : ℝ) - (c z₂ : ℝ) ≤ |(c z₁ : ℝ) - (c z₂ : ℝ)| := le_abs_self _
      have h2 : |(c z₁ : ℝ) - (c z₂ : ℝ)| < (ε : ℝ) := by
        simpa [NNReal.dist_eq, Real.dist_eq] using hcδ z₁ z₂ hz
      linarith
    have hnn : c z₁ ≤ c z₂ + ε := by exact_mod_cast hreal
    exact (ENNReal.coe_le_coe.2 hnn).trans_eq (ENNReal.coe_add _ _)
  have hleft : ∀ x₁ x₂ y : X, c' (x₁, y) ≤ ω (x₁, x₂) + (c' (x₂, y) + (ε : ℝ≥0∞)) := by
    intro x₁ x₂ y
    by_cases h : edist x₁ x₂ ≤ ENNReal.ofReal (δ / 2)
    · have hx : dist x₁ x₂ < δ := by
        rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le] at h
        linarith
      have hz : dist ((x₁, y) : X × X) (x₂, y) < δ := by
        rw [Prod.dist_eq, dist_self]; exact max_lt hx hδ
      simpa [ω, diagOscCost, h] using hstep_of_dist (x₁, y) (x₂, y) hz
    · simp only [ω, diagOscCost, h, ↓reduceIte]
      exact (ENNReal.coe_le_coe.2 (hM (x₁, y))).trans le_self_add
  have hright : ∀ x y₂ y₁ : X, c' (x, y₁) ≤ (c' (x, y₂) + (ε : ℝ≥0∞)) + ω (y₂, y₁) := by
    intro x y₂ y₁
    by_cases h : edist y₂ y₁ ≤ ENNReal.ofReal (δ / 2)
    · have hy : dist y₁ y₂ < δ := by
        rw [edist_comm, edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le] at h
        linarith
      have hz : dist ((x, y₁) : X × X) (x, y₂) < δ := by
        rw [Prod.dist_eq, dist_self]; exact max_lt hδ hy
      simpa [ω, diagOscCost, h] using hstep_of_dist (x, y₁) (x, y₂) hz
    · simp only [ω, diagOscCost, h, ↓reduceIte]
      exact (ENNReal.coe_le_coe.2 (hM (x, y₁))).trans le_add_self
  -- Step 2: Glue optimal plans `(μ₁, μ₂) → (μ₂, ν₂) → (ν₂, ν₁)` into a coupling `η` of `(μ₁, ν₁)`.
  obtain ⟨σ₁, hσ₁⟩ := TauCeti.exists_isOptimalCoupling μ₁ μ₂ hω_lsc
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling μ₂ ν₂ hc'_lsc
  obtain ⟨σ₂, hσ₂⟩ := TauCeti.exists_isOptimalCoupling ν₂ ν₁ hω_lsc
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  obtain ⟨ζ, hζfst, hζsnd, hζcost⟩ :=
    MeasureTheory.Measure.exists_comp_lintegral_le_of_exists_glue
      (MeasureTheory.Measure.exists_glue_of_standardBorel_right σ₁ π
        (hσ₁.toIsCoupling.snd_eq.trans hπ.toIsCoupling.fst_eq.symm))
      hω_meas (hc'_meas.add measurable_const) hleft
  have : IsFiniteMeasure σ₂ := hσ₂.toIsCoupling.isFiniteMeasure
  obtain ⟨η, hηfst, hηsnd, hηcost⟩ :=
    MeasureTheory.Measure.exists_comp_lintegral_le_of_exists_glue
      (MeasureTheory.Measure.exists_glue_of_standardBorel_right ζ σ₂
        (hζsnd.trans (hπ.toIsCoupling.snd_eq.trans hσ₂.toIsCoupling.fst_eq.symm)))
      (hc'_meas.add measurable_const) hω_meas hright
  have hηcoup : TauCeti.IsCoupling η μ₁ ν₁ :=
    ⟨hηfst.trans (hζfst.trans hσ₁.toIsCoupling.fst_eq),
     hηsnd.trans hσ₂.toIsCoupling.snd_eq⟩
  -- Step 3: Chain the glued integral inequalities to bound `transportCost c' μ₁ ν₁`.
  have : IsProbabilityMeasure ζ :=
    ⟨by rw [← Measure.fst_univ, hζfst, hσ₁.toIsCoupling.fst_eq, measure_univ]⟩
  have hπadd : ∫⁻ v, (c' v + (ε : ℝ≥0∞)) ∂π =
      TauCeti.transportCost c' μ₂ ν₂ + (ε : ℝ≥0∞) := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      hπ.lintegral_eq]
  have hζadd : ∫⁻ w, (c' w + (ε : ℝ≥0∞)) ∂ζ = (∫⁻ w, c' w ∂ζ) + (ε : ℝ≥0∞) := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  calc TauCeti.transportCost c' μ₁ ν₁
      ≤ ∫⁻ q, c' q ∂η := TauCeti.transportCost_le_lintegral hηcoup c'
    _ ≤ (∫⁻ w, (c' w + (ε : ℝ≥0∞)) ∂ζ) + ∫⁻ v, ω v ∂σ₂ := hηcost
    _ = (∫⁻ w, c' w ∂ζ) + (ε : ℝ≥0∞) + TauCeti.transportCost ω ν₂ ν₁ := by
        rw [hζadd, hσ₂.lintegral_eq]
    _ ≤ ((∫⁻ w, ω w ∂σ₁) + ∫⁻ v, (c' v + (ε : ℝ≥0∞)) ∂π) + (ε : ℝ≥0∞) +
          TauCeti.transportCost ω ν₂ ν₁ := by gcongr; exact hζcost
    _ = (TauCeti.transportCost ω μ₁ μ₂ + (TauCeti.transportCost c' μ₂ ν₂ + (ε : ℝ≥0∞))) +
          (ε : ℝ≥0∞) + TauCeti.transportCost ω ν₂ ν₁ := by rw [hσ₁.lintegral_eq, hπadd]
    _ = TauCeti.transportCost c' μ₂ ν₂ + TauCeti.transportCost ω μ₁ μ₂ +
          TauCeti.transportCost ω ν₂ ν₁ + ((ε : ℝ≥0∞) + (ε : ℝ≥0∞)) := by ring

/-- **Weak continuity of transport cost on compact metric spaces.** For a compact metric Borel
space `X` and a continuous nonnegative cost `c : X × X → ℝ≥0`, the transport cost
`(μ₀, μ₁) ↦ TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) μ₀ μ₁` is continuous for the product
weak topology on `ProbabilityMeasure X × ProbabilityMeasure X`. -/
theorem continuous_transportCost_of_continuous
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {c : X × X → ℝ≥0} (hc : Continuous c) :
    Continuous fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
      TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) q.1.toMeasure q.2.toMeasure := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_compactSpace X
  have : PolishSpace X := inferInstance
  let c' : X × X → ℝ≥0∞ := fun z ↦ (c z : ℝ≥0∞)
  have hc'_lsc : LowerSemicontinuous c' := (ENNReal.continuous_coe.comp hc).lowerSemicontinuous
  refine continuous_iff_seqContinuous.2 fun qs q hq ↦ ?_
  let μs : ℕ → ProbabilityMeasure X := fun n ↦ (qs n).1
  let νs : ℕ → ProbabilityMeasure X := fun n ↦ (qs n).2
  have hμ : Tendsto μs atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq
  have hν : Tendsto νs atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq
  have hliminf : TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure ≤
      liminf (fun n ↦ TauCeti.transportCost c' (μs n).toMeasure (νs n).toMeasure) atTop :=
    TauCeti.transportCost_le_liminf_transportCost_of_lowerSemicontinuous hc'_lsc hμ hν
  refine tendsto_of_le_liminf_of_limsup_le hliminf ?_
  let M : ℝ≥0 := sSup (range c)
  have hM : ∀ z : X × X, c z ≤ M :=
    fun z ↦ le_csSup (isCompact_range hc).bddAbove (mem_range_self z)
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
  let ε : ℝ≥0 := r / 4
  have hε : 0 < ε := by positivity
  have hcu : UniformContinuous c := CompactSpace.uniformContinuous_of_continuous hc
  obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuous_iff.1 hcu (ε : ℝ) (NNReal.coe_pos.2 hε)
  have hcδ' : ∀ z₁ z₂ : X × X, dist z₁ z₂ < δ → dist (c z₁) (c z₂) < (ε : ℝ) :=
    fun z₁ z₂ hz ↦ hcδ hz
  let ω : X × X → ℝ≥0∞ := diagOscCost M (δ / 2)
  have hω_tend : ∀ η > 0, ∃ δ' > 0, ∀ x y : X, edist x y < δ' → ω (x, y) ≤ η := fun _ _ ↦
    ⟨ENNReal.ofReal (δ / 2), ENNReal.ofReal_pos.2 (half_pos hδ),
      fun _ _ hxy ↦ by simp [ω, diagOscCost, hxy.le]⟩
  have ht₁ : Tendsto (fun n ↦ TauCeti.transportCost ω (μs n).toMeasure q.1.toMeasure)
      atTop (𝓝 0) :=
    TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure
      ENNReal.coe_ne_top (diagOscCost_le M (δ / 2)) hω_tend hμ
  have ht₂ : Tendsto (fun n ↦ TauCeti.transportCost ω (νs n).toMeasure q.2.toMeasure)
      atTop (𝓝 0) :=
    TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure
      ENNReal.coe_ne_top (diagOscCost_le M (δ / 2)) hω_tend hν
  have ht₂' : Tendsto (fun n ↦ TauCeti.transportCost ω q.2.toMeasure (νs n).toMeasure)
      atTop (𝓝 0) :=
    ht₂.congr fun n ↦
      TauCeti.transportCost_comm (diagOscCost_comm M (δ / 2)) (νs n).toMeasure q.2.toMeasure
  let η : ℝ≥0∞ := (ε : ℝ≥0∞)
  have hη : 0 < η := ENNReal.coe_pos.2 hε
  have hev₁ : ∀ᶠ n in atTop, TauCeti.transportCost ω (μs n).toMeasure q.1.toMeasure ≤ η :=
    ht₁.eventually (ge_mem_nhds hη)
  have hev₂ : ∀ᶠ n in atTop, TauCeti.transportCost ω q.2.toMeasure (νs n).toMeasure ≤ η :=
    ht₂'.eventually (ge_mem_nhds hη)
  have hsum_r : η + η + ((ε : ℝ≥0∞) + (ε : ℝ≥0∞)) = (r : ℝ≥0∞) := by
    simp only [η, ← ENNReal.coe_add, ε]; congr 1; ring
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev₁, hev₂] with n hn₁ hn₂
  have hbound := transportCost_le_add_diagOscCost hc hM hδ hcδ'
    (μs n).toMeasure q.1.toMeasure (νs n).toMeasure q.2.toMeasure
  calc TauCeti.transportCost c' (μs n).toMeasure (νs n).toMeasure
      ≤ TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure +
          TauCeti.transportCost ω (μs n).toMeasure q.1.toMeasure +
          TauCeti.transportCost ω q.2.toMeasure (νs n).toMeasure +
          ((ε : ℝ≥0∞) + (ε : ℝ≥0∞)) := hbound
    _ ≤ TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure + η + η +
          ((ε : ℝ≥0∞) + (ε : ℝ≥0∞)) := by gcongr
    _ = TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure + (r : ℝ≥0∞) := by
        rw [add_assoc (TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure) η η,
          add_assoc (TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure) (η + η), hsum_r]

end CostContinuity

/-! ### 2. Kuratowski--Ryll-Nardzewski measurable selection of optimal couplings -/

section MeasurableSelection

/-- **Universal Borel measurable selector for optimal transport plans on compact metric spaces.**
Given a compact metric Borel space `X` and a continuous nonnegative cost `c : X × X → ℝ≥0`, there
exists a Borel measurable map
`Φ : ProbabilityMeasure X × ProbabilityMeasure X → ProbabilityMeasure (X × X)` sending each pair
`(μ₀, μ₁)` to an optimal coupling of `μ₀` and `μ₁`. -/
theorem exists_measurable_selector_isOptimalCoupling
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {c : X × X → ℝ≥0} (hc : Continuous c) :
    ∃ Φ : ProbabilityMeasure X × ProbabilityMeasure X → ProbabilityMeasure (X × X),
      Measurable Φ ∧
      ∀ q : ProbabilityMeasure X × ProbabilityMeasure X,
        TauCeti.IsOptimalCoupling (fun z ↦ (c z : ℝ≥0∞)) (Φ q : Measure (X × X))
          q.1.toMeasure q.2.toMeasure := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_compactSpace X
  have : PolishSpace X := inferInstance
  let P := ProbabilityMeasure (X × X)
  let Q := ProbabilityMeasure X × ProbabilityMeasure X
  let c' : X × X → ℝ≥0∞ := fun z ↦ (c z : ℝ≥0∞)
  have hc'_lsc : LowerSemicontinuous c' := (ENNReal.continuous_coe.comp hc).lowerSemicontinuous
  let : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  have : PolishSpace P := inferInstance
  have : BorelSpace P := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let marg : P → Q := fun π ↦ (π.map Prod.fst, π.map Prod.snd)
  have hmarg : Continuous marg :=
    (ProbabilityMeasure.continuous_map_of_measurable continuous_fst measurable_fst).prodMk
      (ProbabilityMeasure.continuous_map_of_measurable continuous_snd measurable_snd)
  let J : P → ℝ≥0∞ := fun π ↦ ∫⁻ z, c' z ∂π.toMeasure
  have hJ : Continuous J :=
    ProbabilityMeasure.continuous_lintegral_continuousMap (⟨c, hc⟩ : C(X × X, ℝ≥0))
  let V : Q → ℝ≥0∞ := fun q ↦ TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure
  have hV : Continuous V := continuous_transportCost_of_continuous hc
  let Opt : Set P := {π : P | J π = V (marg π)}
  have hOpt : IsClosed Opt := isClosed_eq hJ (hV.comp hmarg)
  let M : Q → Set P :=
    fun q ↦ {π : P | TauCeti.IsOptimalCoupling c' π.toMeasure q.1.toMeasure q.2.toMeasure}
  have hM_eq (q : Q) (π : P) : π ∈ M q ↔ marg π = q ∧ π ∈ Opt := by
    constructor
    · intro hπ
      obtain ⟨h1, h2⟩ := TauCeti.isCoupling_toMeasure_iff.1 hπ.toIsCoupling
      have hmq : marg π = q := Prod.ext h1 h2
      exact ⟨hmq, by simpa only [Opt, mem_ofPred_eq, J, V, hmq] using hπ.lintegral_eq⟩
    · rintro ⟨hmq, hcost⟩
      have hcoup : TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure :=
        TauCeti.isCoupling_toMeasure_iff.2 ⟨congrArg Prod.fst hmq, congrArg Prod.snd hmq⟩
      have hlint : ∫⁻ z, c' z ∂π.toMeasure =
          TauCeti.transportCost c' q.1.toMeasure q.2.toMeasure := by
        simpa only [Opt, mem_ofPred_eq, J, V, hmq] using hcost
      exact TauCeti.isOptimalCoupling_iff.2
        ⟨hcoup, fun σ hσ ↦ hlint.trans_le (TauCeti.transportCost_le_lintegral hσ c')⟩
  have hclosed : ∀ q : Q, IsClosed (M q) := fun q ↦ by
    have hset : M q = marg ⁻¹' {q} ∩ Opt := by ext π; simp [hM_eq q π]
    rw [hset]
    exact (isClosed_singleton.preimage hmarg).inter hOpt
  have hne : ∀ q : Q, (M q).Nonempty := fun q ↦ by
    obtain ⟨π, hπ⟩ := TauCeti.exists_coupling_isOptimalCoupling q.1 q.2 hc'_lsc
    exact ⟨π.1, hπ⟩
  have hM : ∀ U : Set P, IsOpen U → MeasurableSet {q : Q | (M q ∩ U).Nonempty} := by
    intro U hU
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    have himg (n : ℕ) : {q : Q | (M q ∩ C n).Nonempty} = marg '' (Opt ∩ C n) := by
      ext q
      simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_image]
      exact ⟨fun ⟨π, hπM, hπC⟩ ↦ ⟨π, ⟨((hM_eq q π).1 hπM).2, hπC⟩, ((hM_eq q π).1 hπM).1⟩,
        fun ⟨π, ⟨hπOpt, hπC⟩, hmq⟩ ↦ ⟨π, (hM_eq q π).2 ⟨hmq, hπOpt⟩, hπC⟩⟩
    have hunion : {q : Q | (M q ∩ U).Nonempty} = ⋃ n, marg '' (Opt ∩ C n) := by
      simp_rw [← himg]
      ext q
      simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_iUnion]
      constructor
      · rintro ⟨π, hπM, hπU⟩
        rw [← hCU, mem_iUnion] at hπU
        obtain ⟨n, hπC⟩ := hπU
        exact ⟨n, π, hπM, hπC⟩
      · rintro ⟨n, π, hπM, hπC⟩
        exact ⟨π, hπM, hCU ▸ mem_iUnion.2 ⟨n, hπC⟩⟩
    rw [hunion]
    exact MeasurableSet.iUnion fun n ↦
      (((hCc n).isCompact.inter_left hOpt).image hmarg).isClosed.measurableSet
  exact TauCeti.exists_measurable_forall_mem hclosed hne hM

section Kernels

variable {Y X : Type*} [MeasurableSpace Y] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Measurable selection of optimal transport plans for Markov kernels.** Given a measurable
space `Y`, a compact metric Borel space `X`, a continuous nonnegative cost `c : X × X → ℝ≥0`, and
two Markov kernels `κ₀ κ₁ : Kernel Y X`, there exists a measurable map
`γ : Y → ProbabilityMeasure (X × X)` such that `(γ y : Measure (X × X))` is an optimal coupling
of `κ₀ y` and `κ₁ y` for every `y : Y`. -/
theorem exists_measurable_isOptimalCoupling_of_continuous
    {c : X × X → ℝ≥0} (hc : Continuous c) (κ₀ κ₁ : Kernel Y X)
    [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ∃ γ : Y → ProbabilityMeasure (X × X), Measurable γ ∧
      ∀ y : Y, TauCeti.IsOptimalCoupling (fun z ↦ (c z : ℝ≥0∞)) (γ y : Measure (X × X))
        (κ₀ y) (κ₁ y) := by
  obtain ⟨Φ, hΦmeas, hΦopt⟩ := exists_measurable_selector_isOptimalCoupling hc
  refine ⟨fun y ↦ Φ (κ₀.probabilityMeasure y, κ₁.probabilityMeasure y),
    hΦmeas.comp (κ₀.measurable_probabilityMeasure.prodMk κ₁.measurable_probabilityMeasure),
    fun y ↦ ?_⟩
  simpa using hΦopt (κ₀.probabilityMeasure y, κ₁.probabilityMeasure y)

/-- **Markov kernel selection of optimal transport plans.** Given a measurable space `Y`, a compact
metric Borel space `X`, a continuous nonnegative cost `c : X × X → ℝ≥0`, and two Markov kernels
`κ₀ κ₁ : Kernel Y X`, there exists a Markov kernel `γ : Kernel Y (X × X)` such that `γ y` is an
optimal coupling of `κ₀ y` and `κ₁ y` for every `y : Y`. -/
theorem exists_kernel_isOptimalCoupling
    {c : X × X → ℝ≥0} (hc : Continuous c) (κ₀ κ₁ : Kernel Y X)
    [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ∃ γ : Kernel Y (X × X), IsMarkovKernel γ ∧
      ∀ y : Y, TauCeti.IsOptimalCoupling (fun z ↦ (c z : ℝ≥0∞)) (γ y) (κ₀ y) (κ₁ y) := by
  obtain ⟨γ, hγmeas, hγopt⟩ := exists_measurable_isOptimalCoupling_of_continuous hc κ₀ κ₁
  exact ⟨⟨fun y ↦ (γ y : Measure (X × X)), measurable_subtype_coe.comp hγmeas⟩,
    ⟨fun y ↦ (γ y).2⟩, hγopt⟩

private lemma coe_nndist_sq_eq_edist_sq {Z : Type*} [PseudoMetricSpace Z] (z : Z × Z) :
    ((nndist z.1 z.2 ^ 2 : ℝ≥0) : ℝ≥0∞) = edist z.1 z.2 ^ 2 := by
  rw [ENNReal.coe_pow, edist_nndist]

/-- **Measurable selection of quadratic optimal transport plans.** Given a measurable space `Y`, a
compact metric Borel space `X`, and two Markov kernels `κ₀ κ₁ : Kernel Y X`, there exists a
measurable map `γ : Y → ProbabilityMeasure (X × X)` such that `(γ y : Measure (X × X))` is an
optimal coupling of `κ₀ y` and `κ₁ y` for the squared distance cost `fun z ↦ edist z.1 z.2 ^ 2`. -/
theorem exists_measurable_isOptimalCoupling_edist_sq
    (κ₀ κ₁ : Kernel Y X) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ∃ γ : Y → ProbabilityMeasure (X × X), Measurable γ ∧
      ∀ y : Y, TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ 2)
        (γ y : Measure (X × X)) (κ₀ y) (κ₁ y) := by
  have hc : Continuous fun z : X × X ↦ nndist z.1 z.2 ^ 2 :=
    (continuous_fst.nndist continuous_snd).pow 2
  obtain ⟨γ, hγmeas, hγopt⟩ := exists_measurable_isOptimalCoupling_of_continuous hc κ₀ κ₁
  exact ⟨γ, hγmeas, fun y ↦ by simpa only [coe_nndist_sq_eq_edist_sq] using hγopt y⟩

/-- **Markov kernel selection of quadratic optimal transport plans.** Given a measurable space `Y`,
a compact metric Borel space `X`, and two Markov kernels `κ₀ κ₁ : Kernel Y X`, there exists a Markov
kernel `γ : Kernel Y (X × X)` such that `γ y` is an optimal coupling of `κ₀ y` and `κ₁ y` for
the squared distance cost `fun z ↦ edist z.1 z.2 ^ 2`. -/
theorem exists_kernel_isOptimalCoupling_edist_sq
    (κ₀ κ₁ : Kernel Y X) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ∃ γ : Kernel Y (X × X), IsMarkovKernel γ ∧
      ∀ y : Y, TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ 2)
        (γ y) (κ₀ y) (κ₁ y) := by
  obtain ⟨γ, hγmeas, hγopt⟩ := exists_measurable_isOptimalCoupling_edist_sq κ₀ κ₁
  exact ⟨⟨fun y ↦ (γ y : Measure (X × X)), measurable_subtype_coe.comp hγmeas⟩,
    ⟨fun y ↦ (γ y).2⟩, hγopt⟩

/-- **Measurable selection of $2$-Wasserstein optimal couplings.** Given a measurable space `Y`, a
compact metric Borel space `X`, and two Markov kernels `κ₀ κ₁ : Kernel Y X`, there exists a
measurable map `γ : Y → ProbabilityMeasure (X × X)` such that `(γ y : Measure (X × X))` couples
`κ₀ y` and `κ₁ y` and attains `eLpNorm (fun z ↦ edist z.1 z.2) 2 (γ y) =
TauCeti.wassersteinEDist 2 (κ₀ y) (κ₁ y)` for every `y : Y`. -/
theorem exists_measurable_wassersteinTwo_optimalCoupling
    (κ₀ κ₁ : Kernel Y X) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ∃ γ : Y → ProbabilityMeasure (X × X), Measurable γ ∧
      ∀ y : Y, TauCeti.IsCoupling (γ y : Measure (X × X)) (κ₀ y) (κ₁ y) ∧
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 (γ y : Measure (X × X)) =
          TauCeti.wassersteinEDist 2 (κ₀ y) (κ₁ y) := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_compactSpace X
  obtain ⟨γ, hγmeas, hγopt⟩ := exists_measurable_isOptimalCoupling_edist_sq κ₀ κ₁
  refine ⟨γ, hγmeas, fun y ↦ ?_⟩
  refine (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).1 ?_
  simpa using hγopt y

/-- **Markov kernel selection of $2$-Wasserstein optimal couplings.** Given a measurable space `Y`,
a compact metric Borel space `X`, and two Markov kernels `κ₀ κ₁ : Kernel Y X`, there exists a Markov
kernel `γ : Kernel Y (X × X)` such that `γ y` couples `κ₀ y` and `κ₁ y` and attains
`eLpNorm (fun z ↦ edist z.1 z.2) 2 (γ y) = TauCeti.wassersteinEDist 2 (κ₀ y) (κ₁ y)` for every
`y : Y`. -/
theorem exists_kernel_wassersteinTwo_optimalCoupling
    (κ₀ κ₁ : Kernel Y X) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ∃ γ : Kernel Y (X × X), IsMarkovKernel γ ∧
      ∀ y : Y, TauCeti.IsCoupling (γ y) (κ₀ y) (κ₁ y) ∧
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 (γ y) =
          TauCeti.wassersteinEDist 2 (κ₀ y) (κ₁ y) := by
  obtain ⟨γ, hγmeas, hγopt⟩ := exists_measurable_wassersteinTwo_optimalCoupling κ₀ κ₁
  exact ⟨⟨fun y ↦ (γ y : Measure (X × X)), measurable_subtype_coe.comp hγmeas⟩,
    ⟨fun y ↦ (γ y).2⟩, hγopt⟩

end Kernels

end MeasurableSelection

/-! ### 3. Three-plan disintegration and fiberwise optimal gluing -/

section ThreePlan

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]

/-- The three-marginal plan `ν ⊗ₘ γ_cond` on `Y × X × X` formed by integrating a kernel
`γ_cond : Kernel Y (X × X)` against a base measure `ν : Measure Y`. -/
def threePlan (ν : Measure Y) (γ_cond : Kernel Y (X × X)) : Measure (Y × X × X) :=
  ν ⊗ₘ γ_cond

/-- Definitional unfolding of `MeasureTheory.threePlan`. -/
theorem threePlan_def (ν : Measure Y) (γ_cond : Kernel Y (X × X)) :
    threePlan ν γ_cond = ν ⊗ₘ γ_cond := by rfl

@[simp, grind =]
theorem threePlan_zero_left (γ_cond : Kernel Y (X × X)) : threePlan (0 : Measure Y) γ_cond = 0 := by
  simp [threePlan_def]

@[simp, grind =]
theorem threePlan_zero_right (ν : Measure Y) : threePlan ν (0 : Kernel Y (X × X)) = 0 := by
  simp [threePlan_def]

/-- Every `MeasureTheory.threePlan` is s-finite. -/
instance instSFiniteThreePlan (ν : Measure Y) (γ_cond : Kernel Y (X × X)) :
    SFinite (threePlan ν γ_cond) := by
  rw [threePlan_def]; infer_instance

/-- The three-plan of a finite measure and a finite kernel is a finite measure. -/
instance instIsFiniteMeasureThreePlan (ν : Measure Y) [IsFiniteMeasure ν]
    (γ_cond : Kernel Y (X × X)) [IsFiniteKernel γ_cond] : IsFiniteMeasure (threePlan ν γ_cond) := by
  rw [threePlan_def]; infer_instance

/-- The three-plan of a probability measure and a Markov kernel is a probability measure. -/
instance instIsProbabilityMeasureThreePlan (ν : Measure Y) [IsProbabilityMeasure ν]
    (γ_cond : Kernel Y (X × X)) [IsMarkovKernel γ_cond] :
    IsProbabilityMeasure (threePlan ν γ_cond) := by
  rw [threePlan_def]; infer_instance

/-- First marginal of `MeasureTheory.threePlan` on `Y`. -/
@[simp, grind =]
theorem fst_threePlan (ν : Measure Y) [SFinite ν] (γ_cond : Kernel Y (X × X))
    [IsMarkovKernel γ_cond] : (threePlan ν γ_cond).fst = ν := by
  rw [threePlan_def, Measure.fst_compProd]

/-- Joint `(X × X)`-marginal of `MeasureTheory.threePlan`. -/
@[simp, grind =]
theorem snd_threePlan (ν : Measure Y) [SFinite ν] (γ_cond : Kernel Y (X × X))
    [IsSFiniteKernel γ_cond] : (threePlan ν γ_cond).snd = γ_cond ∘ₘ ν := by
  rw [threePlan_def, Measure.snd_compProd]

/-- First `(Y × X)`-marginal of `MeasureTheory.threePlan`. -/
@[simp, grind =]
theorem map_prodMap_id_fst_threePlan (ν : Measure Y) [SFinite ν] (γ_cond : Kernel Y (X × X))
    [IsSFiniteKernel γ_cond] :
    (threePlan ν γ_cond).map (Prod.map id Prod.fst) = ν ⊗ₘ γ_cond.map Prod.fst := by
  rw [threePlan_def, ← Measure.compProd_map measurable_fst]

/-- Second `(Y × X)`-marginal of `MeasureTheory.threePlan`. -/
@[simp, grind =]
theorem map_prodMap_id_snd_threePlan (ν : Measure Y) [SFinite ν] (γ_cond : Kernel Y (X × X))
    [IsSFiniteKernel γ_cond] :
    (threePlan ν γ_cond).map (Prod.map id Prod.snd) = ν ⊗ₘ γ_cond.map Prod.snd := by
  rw [threePlan_def, ← Measure.compProd_map measurable_snd]

/-- Iterated Lebesgue integration against `MeasureTheory.threePlan`. -/
theorem lintegral_threePlan (ν : Measure Y) [SFinite ν] (γ_cond : Kernel Y (X × X))
    [IsSFiniteKernel γ_cond] {f : Y × X × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂threePlan ν γ_cond = ∫⁻ y, ∫⁻ p, f (y, p.1, p.2) ∂(γ_cond y) ∂ν := by
  rw [threePlan_def, Measure.lintegral_compProd hf]

/-- If `γ_cond y` has first marginal `π₀.condKernel y` for `ν`-almost every `y`, then the
`(y, x₀)`-marginal of `MeasureTheory.threePlan ν γ_cond` reconstructs `π₀`. -/
theorem map_prodMap_id_fst_threePlan_eq [StandardBorelSpace X] [Nonempty X]
    {ν : Measure Y} [SFinite ν] {μ₀ : Measure X} {π₀ : Measure (Y × X)} [IsFiniteMeasure π₀]
    (hπ₀ : TauCeti.IsCoupling π₀ ν μ₀) (γ_cond : Kernel Y (X × X)) [IsSFiniteKernel γ_cond]
    (hfst : ∀ᵐ y ∂ν, (γ_cond y).fst = π₀.condKernel y) :
    (threePlan ν γ_cond).map (Prod.map id Prod.fst) = π₀ := by
  rw [map_prodMap_id_fst_threePlan]
  have hae : γ_cond.map Prod.fst =ᵐ[ν] π₀.condKernel := by
    filter_upwards [hfst] with y hy; rwa [Kernel.map_apply _ measurable_fst]
  rw [Measure.compProd_congr hae, hπ₀.compProd_condKernel]

/-- If `γ_cond y` has second marginal `π₁.condKernel y` for `ν`-almost every `y`, then the
`(y, x₁)`-marginal of `MeasureTheory.threePlan ν γ_cond` reconstructs `π₁`. -/
theorem map_prodMap_id_snd_threePlan_eq [StandardBorelSpace X] [Nonempty X]
    {ν : Measure Y} [SFinite ν] {μ₁ : Measure X} {π₁ : Measure (Y × X)} [IsFiniteMeasure π₁]
    (hπ₁ : TauCeti.IsCoupling π₁ ν μ₁) (γ_cond : Kernel Y (X × X)) [IsSFiniteKernel γ_cond]
    (hsnd : ∀ᵐ y ∂ν, (γ_cond y).snd = π₁.condKernel y) :
    (threePlan ν γ_cond).map (Prod.map id Prod.snd) = π₁ := by
  rw [map_prodMap_id_snd_threePlan]
  have hae : γ_cond.map Prod.snd =ᵐ[ν] π₁.condKernel := by
    filter_upwards [hsnd] with y hy; rwa [Kernel.map_apply _ measurable_snd]
  rw [Measure.compProd_congr hae, hπ₁.compProd_condKernel]

/-- **Three-plan disintegration and gluing.** Given a probability measure `ν` on `Y`, finite
couplings `π₀` of `(ν, μ₀)` and `π₁` of `(ν, μ₁)` with standard Borel nonempty target `X`, and a
Markov kernel `γ_cond : Kernel Y (X × X)` coupling `π₀.condKernel y` and `π₁.condKernel y` for
`ν`-almost every `y`, the composition-product `ν ⊗ₘ γ_cond` has `(y, x₀)`-marginal `π₀`,
`(y, x₁)`-marginal `π₁`, and iterated `lintegral` against `ν` and `γ_cond`. -/
theorem exists_threePlan_with_marginals_and_lintegral [StandardBorelSpace X] [Nonempty X]
    {ν : Measure Y} [IsProbabilityMeasure ν] {μ₀ μ₁ : Measure X}
    {π₀ π₁ : Measure (Y × X)} [IsFiniteMeasure π₀] [IsFiniteMeasure π₁]
    (hπ₀ : TauCeti.IsCoupling π₀ ν μ₀) (hπ₁ : TauCeti.IsCoupling π₁ ν μ₁)
    (γ_cond : Kernel Y (X × X)) [IsMarkovKernel γ_cond]
    (hcond : ∀ᵐ y ∂ν, TauCeti.IsCoupling (γ_cond y) (π₀.condKernel y) (π₁.condKernel y)) :
    ∃ γ : Measure (Y × X × X),
      TauCeti.IsCoupling (γ.map (Prod.map id Prod.fst)) ν μ₀ ∧
      γ.map (Prod.map id Prod.fst) = π₀ ∧
      TauCeti.IsCoupling (γ.map (Prod.map id Prod.snd)) ν μ₁ ∧
      γ.map (Prod.map id Prod.snd) = π₁ ∧
      ∀ f : Y × X × X → ℝ≥0∞, Measurable f →
        ∫⁻ z, f z ∂γ = ∫⁻ y, ∫⁻ p, f (y, p.1, p.2) ∂(γ_cond y) ∂ν := by
  have hfst := map_prodMap_id_fst_threePlan_eq hπ₀ γ_cond (hcond.mono fun _ hy ↦ hy.fst_eq)
  have hsnd := map_prodMap_id_snd_threePlan_eq hπ₁ γ_cond (hcond.mono fun _ hy ↦ hy.snd_eq)
  exact ⟨threePlan ν γ_cond, hfst.symm ▸ hπ₀, hfst, hsnd.symm ▸ hπ₁, hsnd,
    fun _ hf ↦ lintegral_threePlan ν γ_cond hf⟩

end ThreePlan

/-- **Three-plan gluing with fiberwise optimal quadratic couplings.** Given finite couplings `π₀`
of `(ν, μ₀)` and `π₁` of `(ν, μ₁)` where `ν` is a probability measure on `Y` and `X` is a nonempty
compact metric Borel space, there exists a three-marginal plan `γ` on `Y × X × X` whose
`(y, x₀)`-marginal is `π₀`, whose `(y, x₁)`-marginal is `π₁`, and whose expected squared distance
between the `X`-coordinates equals the `ν`-integral of the squared $2$-Wasserstein distances
between the conditional fibers `π₀.condKernel y` and `π₁.condKernel y`. -/
theorem exists_threePlan_optimal_fibers
    {Y X : Type*} [MeasurableSpace Y] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {ν : Measure Y} [IsProbabilityMeasure ν] {μ₀ μ₁ : Measure X}
    {π₀ π₁ : Measure (Y × X)} [IsFiniteMeasure π₀] [IsFiniteMeasure π₁]
    (hπ₀ : TauCeti.IsCoupling π₀ ν μ₀) (hπ₁ : TauCeti.IsCoupling π₁ ν μ₁) :
    ∃ γ : Measure (Y × X × X),
      γ.map (Prod.map id Prod.fst) = π₀ ∧
      γ.map (Prod.map id Prod.snd) = π₁ ∧
      ∫⁻ z, edist z.2.1 z.2.2 ^ 2 ∂γ =
        ∫⁻ y, TauCeti.wassersteinEDist 2 (π₀.condKernel y) (π₁.condKernel y) ^ 2 ∂ν := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_compactSpace X
  have : PolishSpace X := inferInstance
  obtain ⟨γ_cond, hγmarkov, hγopt⟩ :=
    exists_kernel_isOptimalCoupling_edist_sq π₀.condKernel π₁.condKernel
  obtain ⟨γ, -, hγ₀, -, hγ₁, hlint⟩ := exists_threePlan_with_marginals_and_lintegral
    hπ₀ hπ₁ γ_cond (ae_of_all ν fun y ↦ (hγopt y).toIsCoupling)
  refine ⟨γ, hγ₀, hγ₁, ?_⟩
  rw [hlint (fun z ↦ edist z.2.1 z.2.2 ^ 2) ((measurable_edist.comp measurable_snd).pow_const 2)]
  refine lintegral_congr fun y ↦ ?_
  have hy : TauCeti.IsOptimalCoupling (fun p : X × X ↦ edist p.1 p.2 ^ (2 : ℝ≥0∞).toReal)
      (γ_cond y) (π₀.condKernel y) (π₁.condKernel y) := by simpa using hγopt y
  simpa using hy.lintegral_edist_rpow_eq measurable_edist
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top

/-! ### 4. Examples and counterexample on `Unit` and `[0, 1]` -/

section Examples

/-- On `Unit`, any pair of Markov kernels into `Unit` and continuous cost `c` admits a measurable
family of optimal couplings realizing the constant cost `c ((), ())`. -/
theorem exists_measurable_isOptimalCoupling_unit
    {Y : Type*} [MeasurableSpace Y] {c : Unit × Unit → ℝ≥0} (hc : Continuous c)
    (κ₀ κ₁ : Kernel Y Unit) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ∃ γ : Y → ProbabilityMeasure (Unit × Unit), Measurable γ ∧
      ∀ y : Y, TauCeti.IsOptimalCoupling (fun z ↦ (c z : ℝ≥0∞)) (γ y : Measure (Unit × Unit))
        (κ₀ y) (κ₁ y) ∧
        ∫⁻ z, (c z : ℝ≥0∞) ∂(γ y : Measure (Unit × Unit)) = (c ((), ()) : ℝ≥0∞) := by
  obtain ⟨γ, hγmeas, hγopt⟩ := exists_measurable_isOptimalCoupling_of_continuous hc κ₀ κ₁
  refine ⟨γ, hγmeas, fun y ↦ ⟨hγopt y, ?_⟩⟩
  have hconst : (fun z : Unit × Unit ↦ (c z : ℝ≥0∞)) = fun _ ↦ (c ((), ()) : ℝ≥0∞) := by
    funext ⟨⟨⟩, ⟨⟩⟩; rfl
  rw [hconst, lintegral_const, measure_univ, mul_one]

/-- For the uniform two-point base measure `ν = 2⁻¹ • δ₀ + 2⁻¹ • δ₁` on `I = [0, 1]`, the diagonal
plan `π₀` and antipodal flip plan `π₁` admit a fiberwise $W_2$-optimal three-plan `γ` on
`I × I × I` whose expected squared fiber displacement equals `1`. -/
theorem exists_threePlan_optimal_fibers_twoPoint :
    let I := Set.Icc (0 : ℝ) 1
    let x₀ : I := ⟨0, left_mem_Icc.2 zero_le_one⟩
    let x₁ : I := ⟨1, right_mem_Icc.2 zero_le_one⟩
    let flip : I → I := fun y ↦ ⟨1 - (y : ℝ), ⟨sub_nonneg.2 y.2.2, sub_le_self 1 y.2.1⟩⟩
    let ν : Measure I := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁
    let π₀ : Measure (I × I) := ν.diagonalCoupling
    let π₁ : Measure (I × I) := ν.map fun y ↦ (y, flip y)
    ∃ γ : Measure (I × I × I),
      γ.map (Prod.map id Prod.fst) = π₀ ∧
      γ.map (Prod.map id Prod.snd) = π₁ ∧
      ∫⁻ z, edist z.2.1 z.2.2 ^ 2 ∂γ = 1 := by
  intro I x₀ x₁ flip ν π₀ π₁
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hflip : Measurable flip :=
    (Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _).measurable
  have hπ₀ : TauCeti.IsCoupling π₀ ν ν := ν.isCoupling_diagonalCoupling
  have hπ₁ : TauCeti.IsCoupling π₁ ν (ν.map flip) :=
    ⟨(Measure.fst_map_prodMk measurable_id hflip).trans Measure.map_id,
     Measure.snd_map_prodMk measurable_id hflip⟩
  have : IsProbabilityMeasure π₀ := hπ₀.isProbabilityMeasure
  have : IsProbabilityMeasure π₁ := hπ₁.isProbabilityMeasure
  obtain ⟨γ, hγ₀, hγ₁, hint⟩ := exists_threePlan_optimal_fibers hπ₀ hπ₁
  refine ⟨γ, hγ₀, hγ₁, hint.trans ?_⟩
  have hk₀ : π₀.condKernel =ᵐ[ν] Kernel.id :=
    ((hπ₀.ae_eq_condKernel_iff_compProd_eq Kernel.id).2
      ((Measure.compProd_id (μ := ν)).trans ν.measurePreserving_diagonal.map_eq)).symm
  have hk₁ : π₁.condKernel =ᵐ[ν] Kernel.deterministic flip hflip :=
    ((hπ₁.ae_eq_condKernel_iff_compProd_eq (Kernel.deterministic flip hflip)).2
      (Measure.compProd_deterministic hflip)).symm
  have hsupp : ∀ᵐ y ∂ν, y = x₀ ∨ y = x₁ := ae_iff.2 (by simp [ν])
  have hae : (fun y ↦ TauCeti.wassersteinEDist 2 (π₀.condKernel y) (π₁.condKernel y) ^ 2)
      =ᵐ[ν] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [hk₀, hk₁, hsupp] with y hy₀ hy₁ hy
    rw [hy₀, hy₁, Kernel.id_apply, Kernel.deterministic_apply hflip,
      TauCeti.wassersteinEDist_dirac_dirac (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    rcases hy with rfl | rfl
    · rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      change ENNReal.ofReal |(0 : ℝ) - (1 - 0)| ^ 2 = 1; norm_num
    · rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      change ENNReal.ofReal |(1 : ℝ) - (1 - 1)| ^ 2 = 1; norm_num
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- On the compact interval `[0, 1]`, moving a point mass along `y ∈ [0, 1]` admits a measurable
family of $2$-Wasserstein optimal couplings attaining `edist 0 y`. -/
theorem exists_measurable_wassersteinTwo_optimalCoupling_unitInterval :
    let I := Set.Icc (0 : ℝ) 1
    let x₀ : I := ⟨0, left_mem_Icc.2 zero_le_one⟩
    let κ₀ : Kernel I I := Kernel.const I (Measure.dirac x₀)
    let κ₁ : Kernel I I := Kernel.id
    ∃ γ : I → ProbabilityMeasure (I × I), Measurable γ ∧
      ∀ y : I, TauCeti.IsCoupling (γ y : Measure (I × I)) (κ₀ y) (κ₁ y) ∧
        eLpNorm (fun z : I × I ↦ edist z.1 z.2) 2 (γ y : Measure (I × I)) =
          ENNReal.ofReal (y : ℝ) := by
  intro I x₀ κ₀ κ₁
  obtain ⟨γ, hγmeas, hγopt⟩ := exists_measurable_wassersteinTwo_optimalCoupling κ₀ κ₁
  refine ⟨γ, hγmeas, fun y ↦ ⟨(hγopt y).1, (hγopt y).2.trans ?_⟩⟩
  simp only [κ₀, κ₁, Kernel.const_apply, Kernel.id_apply,
    TauCeti.wassersteinEDist_dirac_dirac (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
  change ENNReal.ofReal |(0 : ℝ) - (y : ℝ)| = ENNReal.ofReal (y : ℝ)
  rw [zero_sub, abs_neg, abs_of_nonneg y.2.1]

/-- Sharpness of continuity in `MeasureTheory.continuous_transportCost_of_continuous`: on the
compact metric space `[0, 1]`, the off-diagonal indicator cost `c` is lower semicontinuous and
bounded by `1`, yet `(μ₀, μ₁) ↦ TauCeti.transportCost c μ₀ μ₁` fails to be weakly continuous. -/
theorem exists_lowerSemicontinuous_not_continuous_transportCost_unitInterval :
    let I := Set.Icc (0 : ℝ) 1
    ∃ c : I × I → ℝ≥0∞, LowerSemicontinuous c ∧ (∀ z, c z ≤ 1) ∧
      ¬Continuous fun q : ProbabilityMeasure I × ProbabilityMeasure I ↦
        TauCeti.transportCost c q.1.toMeasure q.2.toMeasure := by
  intro I
  let c : I × I → ℝ≥0∞ := (diagonal I)ᶜ.indicator 1
  have hc_le : ∀ z : I × I, c z ≤ 1 := fun z ↦ by
    by_cases hz : z ∈ (diagonal I)ᶜ <;> simp [c, hz]
  have hc_lsc : LowerSemicontinuous c := by
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_
    by_cases ha : (1 : ℝ≥0∞) ≤ a
    · have huniv : c ⁻¹' Iic a = univ := by
        ext z; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact (hc_le z).trans ha
      rw [huniv]; exact isClosed_univ
    · have ha' : a < 1 := lt_of_not_ge ha
      have hdiag : c ⁻¹' Iic a = diagonal I := by
        ext z; by_cases hz : z.1 = z.2 <;> simp [c, mem_diagonal_iff, hz, ha'.not_ge]
      rw [hdiag]; exact isClosed_diagonal
  refine ⟨c, hc_lsc, hc_le, fun hcont ↦ ?_⟩
  let x₀ : I := ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hcomp : Continuous fun x : I ↦
      TauCeti.transportCost c (diracProba x).toMeasure (diracProba x₀).toMeasure :=
    hcont.comp (continuous_diracProba.prodMk continuous_const)
  have hval : (fun x : I ↦
      TauCeti.transportCost c (diracProba x).toMeasure (diracProba x₀).toMeasure) =
      fun x : I ↦ c (x, x₀) :=
    funext fun x ↦ TauCeti.transportCost_dirac_dirac hc_lsc.measurable x x₀
  rw [hval] at hcomp
  have hop : IsOpen {x : I | c (x, x₀) < 1} := isOpen_lt hcomp continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hop x₀ (by simp [c, mem_diagonal_iff])
  let t : ℝ := min (r / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hr) zero_lt_one
  let x₁ : I := ⟨t, ⟨ht_pos.le, min_le_right _ _⟩⟩
  have hx₁_ball : x₁ ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |t - 0| < r
    rw [sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  have hx₁_lt : c (x₁, x₀) < 1 := hball hx₁_ball
  have hx₁_ne : x₁ ≠ x₀ := fun h ↦ ht_pos.ne' (congrArg Subtype.val h)
  have hx₁_eq : c (x₁, x₀) = 1 := by simp [c, mem_diagonal_iff, hx₁_ne]
  exact lt_irrefl (1 : ℝ≥0∞) (hx₁_eq ▸ hx₁_lt)

end Examples

end MeasureTheory
