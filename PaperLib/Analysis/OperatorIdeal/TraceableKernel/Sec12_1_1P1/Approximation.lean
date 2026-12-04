/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.StrongConvergence
public import TauCeti.MeasureTheory.Function.Lp.Indicator

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Compactly Supported Approximation, Complex $L^\infty$ Indicators, and Trace Extension

This module develops measure-theoretic and operator-theoretic approximation tools on locally
compact Hausdorff second-countable Borel spaces for extending canonical trace identities of
trace-class operators on $L^2(\nu)$ from compactly supported continuous `[0, 1]`-valued multipliers
to all bounded measurable symbols in $L^\infty(\nu)$.

## Main declarations

- `MeasureTheory.isLocallyFiniteMeasure_withDensity_ofReal`,
  `MeasureTheory.isFiniteMeasureOnCompacts_withDensity_ofReal`,
  `MeasureTheory.sigmaFinite_withDensity_ofReal`,
  `MeasureTheory.regular_withDensity_ofReal`: subordinate density measures
  `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` associated to locally integrable functions are
  locally finite, finite on compacts, $\sigma$-finite, and regular.
- `MeasureTheory.linftyIndicatorComplex`,
  `MeasureTheory.coeFn_linftyIndicatorComplex`,
  `MeasureTheory.linftyIndicatorComplex_empty`,
  `MeasureTheory.linftyIndicatorComplex_univ`,
  `MeasureTheory.linftyIndicatorComplex_union`,
  `MeasureTheory.norm_linftyIndicatorComplex_le`,
  `MeasureTheory.norm_linftyIndicatorComplex_of_pos`: complex $L^\infty(\nu)$ indicator classes
  of arbitrary measurable sets without finite-measure restrictions.
- `MeasureTheory.SimpleFunc.exists_tendsto_toLpTop_complex`,
  `MeasureTheory.SimpleFunc.denseRange_toLpTop_complex`,
  `MeasureTheory.SimpleFunc.toLpTop_eq_sum_linftyIndicatorComplex`,
  `ContinuousLinearMap.ext_linftyIndicatorComplex`,
  `MeasureTheory.lpTop_induction_complex`: uniform simple-function approximation in complex
  $L^\infty(\nu)$, fiber decomposition into complex $L^\infty$ indicators, continuous linear map
  extensionality, and closed-subspace induction.
- `MeasureTheory.exists_seq_measurable_lt_top_indicator_tendsto`: monotone compact-exhaustion
  reduction of arbitrary measurable sets to finite-measure measurable subsets with everywhere
  pointwise indicator convergence.
- `MeasureTheory.ccRealToLpInfty`, `MeasureTheory.coeFn_ccRealToLpInfty`,
  `MeasureTheory.norm_ccRealToLpInfty_le_one`,
  `MeasureTheory.exists_seq_compactlySupported_tendsto_ae_indicator`: Urysohn and Borel–Cantelli
  construction of `[0, 1]`-valued compactly supported continuous functions converging almost
  everywhere (without passing to a subsequence) and in $L^p(\nu)$ ($1 \le p < \infty$) to the
  indicator of any finite-measure measurable set.
- `MeasureTheory.operatorTrace_mulOp_eq_integral_of_compactlySupported`,
  `MeasureTheory.operatorTrace_eq_integral_of_compactlySupported`: master trace-extension theorem
  identifying `(Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * d x ∂ν` for every `ρ : Lp ℂ ∞ ν` (and
  `T.operatorTrace = ∫ x, d x ∂ν` at `ρ = 1`) from compactly supported continuous `[0, 1]`-valued
  test functions.
- `MeasureTheory.unitIccL2Complex`, `MeasureTheory.unitIccRankOneCLM`,
  `MeasureTheory.operatorTrace_mulOp_unitIccRankOneCLM`,
  `MeasureTheory.operatorTrace_unitIccRankOneCLM`: concrete non-degenerate rank-one witness on
  `Lp ℂ 2 (volume : Measure ℝ)` over `Set.Icc (0 : ℝ) 1`.

## Source correspondence

- Reusable locally finite weighted-measure regularity, complex $L^\infty$ simple-function density,
  Borel–Cantelli Urysohn indicator approximation, and trace-extension infrastructure supporting
  traceable-kernel operator analysis.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Subordinate locally finite weighted measures -/

section SubordinateWeightedMeasure

/-- For any locally integrable function `f : X → ℝ` on a topological space with measurable opens,
the subordinate weighted measure `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` is locally finite.
-/
theorem isLocallyFiniteMeasure_withDensity_ofReal {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : LocallyIntegrable f μ) :
    IsLocallyFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨V, hVx, hVint⟩ := hf x
  refine ⟨interior V, interior_mem_nhds.2 hVx, ?_⟩
  rw [withDensity_apply _ isOpen_interior.measurableSet]
  have hle : ∫⁻ y in interior V, ENNReal.ofReal (f y) ∂μ ≤
      ∫⁻ y in interior V, ‖f y‖ₑ ∂μ := by
    refine lintegral_mono fun y ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (f y))
  exact hle.trans_lt (hVint.mono_set interior_subset).2

/-- For any locally integrable function `f : X → ℝ` on a topological space with measurable opens,
the weighted measure `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_withDensity_ofReal {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : LocallyIntegrable f μ) :
    IsFiniteMeasureOnCompacts (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have := isLocallyFiniteMeasure_withDensity_ofReal hf
  infer_instance

/-- On a second-countable topological space with measurable opens, the weighted measure
`μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` of a locally integrable function is $\sigma$-finite.
-/
theorem sigmaFinite_withDensity_ofReal {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : LocallyIntegrable f μ) :
    SigmaFinite (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  have := isLocallyFiniteMeasure_withDensity_ofReal hf
  infer_instance

/-- On a locally compact Hausdorff second-countable Borel space, the weighted measure
`μ.withDensity (fun x ↦ ENNReal.ofReal (f x))` of a locally integrable function is regular. -/
theorem regular_withDensity_ofReal {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : LocallyIntegrable f μ) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).Regular := by
  have := isLocallyFiniteMeasure_withDensity_ofReal hf
  infer_instance

end SubordinateWeightedMeasure

/-! ### 2. Complex $L^\infty$ indicator symbols and density of simple functions -/

section ComplexLinftyIndicators

variable {α : Type*} [MeasurableSpace α]

/-- The class in `Lp ℂ ∞ ν` of the complex indicator function `s.indicator 1` of any measurable
set `s`, requiring no finiteness condition on `ν s`. -/
def linftyIndicatorComplex (ν : Measure α) (s : Set α) (hs : MeasurableSet s) : Lp ℂ ∞ ν :=
  SimpleFunc.toLpTop ν ℂ (SimpleFunc.piecewise s hs (SimpleFunc.const α (1 : ℂ)) 0)

/-- Almost-everywhere pointwise evaluation of `MeasureTheory.linftyIndicatorComplex`. -/
theorem coeFn_linftyIndicatorComplex (ν : Measure α) {s : Set α} (hs : MeasurableSet s) :
    (linftyIndicatorComplex ν s hs : α → ℂ) =ᵐ[ν] s.indicator 1 := by
  filter_upwards [SimpleFunc.coeFn_toLpTop (μ := ν) (𝕜 := ℂ)
    (SimpleFunc.piecewise s hs (SimpleFunc.const α (1 : ℂ)) 0)] with x hx
  rw [linftyIndicatorComplex, hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

@[simp]
theorem linftyIndicatorComplex_empty (ν : Measure α) :
    linftyIndicatorComplex ν ∅ MeasurableSet.empty = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linftyIndicatorComplex ν MeasurableSet.empty, Lp.coeFn_zero ℂ ∞ ν]
    with x h h0
  rw [h, h0, Set.indicator_empty, Pi.zero_apply]

@[simp]
theorem linftyIndicatorComplex_univ (ν : Measure α) :
    linftyIndicatorComplex ν univ MeasurableSet.univ = 1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linftyIndicatorComplex ν MeasurableSet.univ,
    Lp.coeFn_one (E := ℂ) (μ := ν)] with x h h1
  rw [h, h1, Set.indicator_univ]

/-- Complex $L^\infty$ indicators of disjoint measurable sets add. -/
theorem linftyIndicatorComplex_union (ν : Measure α) {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : Disjoint s t) :
    linftyIndicatorComplex ν (s ∪ t) (hs.union ht) =
      linftyIndicatorComplex ν s hs + linftyIndicatorComplex ν t ht := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linftyIndicatorComplex ν (hs.union ht),
    coeFn_linftyIndicatorComplex ν hs, coeFn_linftyIndicatorComplex ν ht,
    Lp.coeFn_add (linftyIndicatorComplex ν s hs) (linftyIndicatorComplex ν t ht)]
    with x h hsx htx hadd
  rw [h, hadd, Pi.add_apply, hsx, htx, Set.indicator_union_of_disjoint hst]

/-- The $L^\infty$ norm of `linftyIndicatorComplex ν s hs` is at most `1`. -/
theorem norm_linftyIndicatorComplex_le (ν : Measure α) {s : Set α} (hs : MeasurableSet s) :
    ‖linftyIndicatorComplex ν s hs‖ ≤ 1 := by
  refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
  filter_upwards [coeFn_linftyIndicatorComplex ν hs] with x hx
  rw [hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

/-- When `0 < ν s`, the $L^\infty$ norm of `linftyIndicatorComplex ν s hs` equals `1`. -/
theorem norm_linftyIndicatorComplex_of_pos (ν : Measure α) {s : Set α} (hs : MeasurableSet s)
    (hpos : 0 < ν s) :
    ‖linftyIndicatorComplex ν s hs‖ = 1 := by
  refine le_antisymm (norm_linftyIndicatorComplex_le ν hs) ?_
  by_contra! hlt
  have hae : ∀ᵐ x ∂ν, x ∉ s := by
    filter_upwards [coeFn_linftyIndicatorComplex ν hs,
      Lp.ae_norm_le_norm_top (linftyIndicatorComplex ν s hs)] with x hx hle
    intro hxs
    rw [hx, Set.indicator_of_mem hxs, Pi.one_apply, norm_one] at hle
    exact not_lt_of_ge hle hlt
  exact hpos.ne' (measure_eq_zero_iff_ae_notMem.2 hae)

/-- Every element `φ : Lp ℂ ∞ ν` is the norm limit of a sequence of classes of complex simple
functions in `Lp ℂ ∞ ν`. -/
theorem SimpleFunc.exists_tendsto_toLpTop_complex {ν : Measure α} (φ : Lp ℂ ∞ ν) :
    ∃ s : ℕ → SimpleFunc α ℂ, Tendsto (fun n ↦ SimpleFunc.toLpTop ν ℂ (s n)) atTop (𝓝 φ) := by
  classical
  set C := ‖φ‖
  have hφ := Lp.aestronglyMeasurable φ
  have hg_meas : Measurable (hφ.mk φ) := hφ.stronglyMeasurable_mk.measurable
  have hS_meas : MeasurableSet {x : α | ‖hφ.mk φ x‖ ≤ C} :=
    measurableSet_le hg_meas.norm measurable_const
  let f : α → ℂ := {x : α | ‖hφ.mk φ x‖ ≤ C}.indicator (hφ.mk φ)
  have hf_meas : Measurable f := hg_meas.indicator hS_meas
  have hf_ball (x : α) : f x ∈ Metric.closedBall (0 : ℂ) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx : x ∈ {x : α | ‖hφ.mk φ x‖ ≤ C}
    · simpa [f, Set.indicator_of_mem hx] using hx
    · simp only [f, Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg φ
  have hφf : (φ : α → ℂ) =ᵐ[ν] f := by
    filter_upwards [hφ.ae_eq_mk, Lp.ae_norm_le_norm_top φ] with x hmk hle
    have hx : x ∈ {x : α | ‖hφ.mk φ x‖ ≤ C} := by
      simpa only [Set.mem_ofPred_eq, ← hmk] using hle
    rw [hmk]
    exact (Set.indicator_of_mem hx _).symm
  have h₀ : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) C := Metric.mem_closedBall_self (norm_nonneg φ)
  have hunif := SimpleFunc.tendstoUniformly_approxOn hf_meas h₀
    (isCompact_closedBall (0 : ℂ) C).totallyBounded fun x ↦ subset_closure (hf_ball x)
  refine ⟨fun n ↦ SimpleFunc.approxOn f hf_meas (Metric.closedBall (0 : ℂ) C) 0 h₀ n, ?_⟩
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (Lp.norm_top_le_of_ae_bound (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  let sn := SimpleFunc.approxOn f hf_meas (Metric.closedBall (0 : ℂ) C) 0 h₀ n
  filter_upwards [Lp.coeFn_sub (SimpleFunc.toLpTop ν ℂ sn) φ,
    SimpleFunc.coeFn_toLpTop (μ := ν) (𝕜 := ℂ) sn, hφf] with x hsub hx hφx
  rw [hsub, Pi.sub_apply, hx, hφx, ← dist_eq_norm, dist_comm]
  exact (hN n hn x).le

/-- Complex simple functions are dense in `Lp ℂ ∞ ν` for every measure `ν`. -/
theorem SimpleFunc.denseRange_toLpTop_complex (ν : Measure α) :
    DenseRange (SimpleFunc.toLpTop ν ℂ : SimpleFunc α ℂ →ₗ[ℂ] Lp ℂ ∞ ν) := by
  intro φ
  obtain ⟨s, hs⟩ := SimpleFunc.exists_tendsto_toLpTop_complex φ
  exact mem_closure_of_tendsto hs (Eventually.of_forall fun n ↦ Set.mem_range_self (s n))

/-- The `L∞(ν)` class of a complex simple function `s` decomposes into the finite sum over
`c ∈ s.range` of `c • linftyIndicatorComplex ν (s ⁻¹' {c}) (s.measurableSet_fiber c)`. -/
theorem SimpleFunc.toLpTop_eq_sum_linftyIndicatorComplex (ν : Measure α) (s : SimpleFunc α ℂ) :
    SimpleFunc.toLpTop ν ℂ s =
      ∑ c ∈ s.range, c • linftyIndicatorComplex ν (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  refine Lp.ext ?_
  have hsum_ae :
      (⇑(∑ c ∈ s.range, c • linftyIndicatorComplex ν (s ⁻¹' {c}) (s.measurableSet_fiber c)) :
        α → ℂ) =ᵐ[ν]
      fun x ↦ ∑ c ∈ s.range,
        (c • linftyIndicatorComplex ν (s ⁻¹' {c}) (s.measurableSet_fiber c) : Lp ℂ ∞ ν) x :=
    Lp.coeFn_fun_finsetSum s.range fun c ↦
      c • linftyIndicatorComplex ν (s ⁻¹' {c}) (s.measurableSet_fiber c)
  have hterm_ae : ∀ᵐ x ∂ν, ∀ c ∈ s.range,
      (c • linftyIndicatorComplex ν (s ⁻¹' {c}) (s.measurableSet_fiber c) : Lp ℂ ∞ ν) x =
        c * (s ⁻¹' {c}).indicator (1 : α → ℂ) x := by
    have hsub : ∀ᵐ x ∂ν, ∀ c : ↥s.range,
        (c.1 • linftyIndicatorComplex ν (s ⁻¹' {c.1}) (s.measurableSet_fiber c.1) : Lp ℂ ∞ ν) x =
          c.1 * (s ⁻¹' {c.1}).indicator (1 : α → ℂ) x := by
      rw [ae_all_iff]
      intro c
      filter_upwards [Lp.coeFn_smul c.1
          (linftyIndicatorComplex ν (s ⁻¹' {c.1}) (s.measurableSet_fiber c.1)),
        coeFn_linftyIndicatorComplex ν (s.measurableSet_fiber c.1)] with x hsmul hind
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hind]
    filter_upwards [hsub] with x hx c hc
    exact hx ⟨c, hc⟩
  filter_upwards [SimpleFunc.coeFn_toLpTop (μ := ν) (𝕜 := ℂ) s, hsum_ae, hterm_ae]
    with x hs hsum hterm
  rw [hs, hsum, Finset.sum_congr rfl fun c hc ↦ hterm c hc,
    Finset.sum_eq_single (s x)]
  · simp
  · intro c _ hcs
    have hx_notMem : x ∉ s ⁻¹' {c} := fun hx ↦ hcs (Set.mem_singleton_iff.1 hx).symm
    simp [hx_notMem]
  · intro hnotMem
    exact False.elim (hnotMem (SimpleFunc.mem_range_self s x))

/-- Closed-subspace induction principle for `Lp ℂ ∞ ν`: any closed `ℂ`-submodule containing all
measurable indicator classes `linftyIndicatorComplex ν E hE` is `⊤`. -/
theorem lpTop_induction_complex {ν : Measure α} (P : Submodule ℂ (Lp ℂ ∞ ν))
    (hclosed : IsClosed (P : Set (Lp ℂ ∞ ν)))
    (hind : ∀ (E : Set α) (hE : MeasurableSet E), linftyIndicatorComplex ν E hE ∈ P) :
    P = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  obtain ⟨s, hs⟩ := SimpleFunc.exists_tendsto_toLpTop_complex φ
  refine hclosed.mem_of_tendsto hs (Eventually.of_forall fun n ↦ ?_)
  rw [SimpleFunc.toLpTop_eq_sum_linftyIndicatorComplex]
  exact P.sum_mem fun c _ ↦ P.smul_mem c (hind _ _)

end ComplexLinftyIndicators

end MeasureTheory

namespace ContinuousLinearMap

/-- Two continuous `ℂ`-linear maps out of `MeasureTheory.Lp ℂ ∞ ν` into a Hausdorff topological
module that agree on all indicator classes `MeasureTheory.linftyIndicatorComplex ν E hE` are
equal. -/
theorem ext_linftyIndicatorComplex {α M : Type*} [MeasurableSpace α] {ν : MeasureTheory.Measure α}
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M] [T2Space M]
    {L₁ L₂ : MeasureTheory.Lp ℂ ∞ ν →L[ℂ] M}
    (h : ∀ (E : Set α) (hE : MeasurableSet E),
      L₁ (MeasureTheory.linftyIndicatorComplex ν E hE) =
        L₂ (MeasureTheory.linftyIndicatorComplex ν E hE)) :
    L₁ = L₂ := by
  let P : Submodule ℂ (MeasureTheory.Lp ℂ ∞ ν) := LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap
  have hclosed : IsClosed (P : Set (MeasureTheory.Lp ℂ ∞ ν)) :=
    isClosed_eq L₁.continuous L₂.continuous
  have htop : P = ⊤ := MeasureTheory.lpTop_induction_complex P hclosed h
  ext φ
  have hmem : φ ∈ P := by
    rw [htop]
    exact Submodule.mem_top
  exact hmem

end ContinuousLinearMap

namespace MeasureTheory

/-! ### 3. Compact-exhaustion reduction (`E` measurable $\to$ `E ∩ K_n` of finite measure) -/

section CompactExhaustionReduction

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- On a locally compact Hausdorff second-countable Borel space equipped with a locally finite
measure `ν`, every measurable set `E` is exhausted by a monotone sequence `E_seq : ℕ → Set X` of
measurable subsets of `E` of finite `ν`-measure whose complex indicators converge everywhere
pointwise to `E.indicator 1`, with uniform `L∞(ν)` norm bound `≤ 1`. -/
theorem exists_seq_measurable_lt_top_indicator_tendsto {ν : Measure X} [IsLocallyFiniteMeasure ν]
    {E : Set X} (hE : MeasurableSet E) :
    ∃ (E_seq : ℕ → Set X) (hE_meas : ∀ n, MeasurableSet (E_seq n)),
      Monotone E_seq ∧
      (∀ n, E_seq n ⊆ E) ∧
      (∀ n, ν (E_seq n) < ∞) ∧
      (∀ x, Tendsto (fun n ↦ (E_seq n).indicator (1 : X → ℂ) x) atTop (𝓝 (E.indicator 1 x))) ∧
      (∀ n, ‖linftyIndicatorComplex ν (E_seq n) (hE_meas n)‖ ≤ 1) := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  let E_seq : ℕ → Set X := fun n ↦ E ∩ K n
  have hE_meas (n : ℕ) : MeasurableSet (E_seq n) :=
    hE.inter (K.isCompact n).isClosed.measurableSet
  refine ⟨E_seq, hE_meas, ?_, fun _ ↦ Set.inter_subset_left, ?_, ?_,
    fun n ↦ norm_linftyIndicatorComplex_le ν (hE_meas n)⟩
  · intro m n hmn x hx
    exact ⟨hx.1, K.subset hmn hx.2⟩
  · intro n
    exact (measure_mono Set.inter_subset_right).trans_lt (K.isCompact n).measure_lt_top
  · intro x
    by_cases hxE : x ∈ E
    · obtain ⟨N, hN⟩ := K.exists_mem x
      rw [Set.indicator_of_mem hxE]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (Set.indicator_of_mem (s := E_seq n) ⟨hxE, K.subset hn hN⟩ _).symm
    · rw [Set.indicator_of_notMem hxE]
      refine tendsto_const_nhds.congr' ?_
      refine Eventually.of_forall fun n ↦ ?_
      exact (Set.indicator_of_notMem (s := E_seq n) (fun hx ↦ hxE hx.1) _).symm

end CompactExhaustionReduction

/-! ### 4. Bounded `[0, 1]`-valued $C_c(X)$ approximation of finite-measure indicators -/

section CcRealToLpInfty

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Embed a real-valued continuous compactly supported function `φ : X → ℝ` into `Lp ℂ ∞ ν` as the
equivalence class of `x ↦ (φ x : ℂ)`. -/
def ccRealToLpInfty (ν : Measure X) {φ : X → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) : Lp ℂ ∞ ν :=
  ((Complex.continuous_ofReal.comp hφ).memLp_top_of_hasCompactSupport
    (hsupp.comp_left Complex.ofReal_zero) ν).toLp (fun x ↦ (φ x : ℂ))

/-- Almost-everywhere pointwise evaluation of `MeasureTheory.ccRealToLpInfty`. -/
theorem coeFn_ccRealToLpInfty (ν : Measure X) {φ : X → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    (ccRealToLpInfty ν hφ hsupp : X → ℂ) =ᵐ[ν] fun x ↦ (φ x : ℂ) :=
  ((Complex.continuous_ofReal.comp hφ).memLp_top_of_hasCompactSupport
    (hsupp.comp_left Complex.ofReal_zero) ν).coeFn_toLp

/-- If `0 ≤ φ x ≤ 1` for every `x : X`, then `‖ccRealToLpInfty ν hφ hsupp‖ ≤ 1`. -/
theorem norm_ccRealToLpInfty_le_one (ν : Measure X) {φ : X → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) (h01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    ‖ccRealToLpInfty ν hφ hsupp‖ ≤ 1 := by
  refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
  filter_upwards [coeFn_ccRealToLpInfty ν hφ hsupp] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
  exact (h01 x).2

end CcRealToLpInfty

section CompactlySupportedApproximation

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Urysohn + Borel–Cantelli `[0, 1]`-valued $C_c(X)$ approximation of finite-measure
indicators**: on a locally compact Hausdorff second-countable Borel space equipped with a locally
finite measure `ν`, for every measurable set `E` with `ν E < ∞`, there exists a sequence
`ρ_k : ℕ → X → ℝ` of `[0, 1]`-valued continuous compactly supported functions converging `ν`-almost
everywhere (without passing to a subsequence) and in `Lᵖ(ν)` (`1 ≤ p < ∞`) to the indicator of `E`.
-/
theorem exists_seq_compactlySupported_tendsto_ae_indicator {ν : Measure X}
    [IsLocallyFiniteMeasure ν] {E : Set X} (hE : MeasurableSet E) (hEν : ν E < ∞) :
    ∃ (ρ_k : ℕ → X → ℝ) (hcont : ∀ k, Continuous (ρ_k k))
      (hsupp : ∀ k, HasCompactSupport (ρ_k k)),
      (∀ k x, 0 ≤ ρ_k k x ∧ ρ_k k x ≤ 1) ∧
      (∀ᵐ x ∂ν, Tendsto (fun k ↦ ρ_k k x) atTop (𝓝 (E.indicator (1 : X → ℝ) x))) ∧
      (∀ᵐ x ∂ν, Tendsto (fun k ↦ (ccRealToLpInfty ν (hcont k) (hsupp k) : X → ℂ) x) atTop
        (𝓝 (linftyIndicatorComplex ν E hE x))) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ (ρ_k k x : ℂ) - E.indicator 1 x) p ν) atTop (𝓝 0)) := by
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hstep (k : ℕ) :
      ∃ (K U : Set X) (φ : X → ℝ),
        K ⊆ E ∧ E ⊆ U ∧ IsCompact K ∧ IsClosed K ∧ IsOpen U ∧
        ν (U \ K) ≤ (1 / 2 : ℝ≥0∞) ^ k ∧
        Continuous φ ∧ HasCompactSupport φ ∧ EqOn φ 1 K ∧ EqOn φ 0 Uᶜ ∧
        ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := by
    let η : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ k
    have hη_ne : η ≠ 0 := pow_ne_zero k (by simp)
    have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη_ne).ne'
    obtain ⟨K, hKE, hKc, hKcl, hK⟩ := hE.exists_isCompact_isClosed_sdiff_lt hEν.ne hη2
    obtain ⟨U, hEU, hUo, -, hU⟩ := hE.exists_isOpen_sdiff_lt hEν.ne hη2
    obtain ⟨f, hfK, hfU, hfs, hf01⟩ := exists_continuous_one_zero_of_isCompact hKc
      hUo.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 (hKE.trans hEU))
    have hsub : U \ K ⊆ U \ E ∪ E \ K := fun x hx ↦ by
      by_cases hxE : x ∈ E
      exacts [Or.inr ⟨hxE, hx.2⟩, Or.inl ⟨hx.1, hxE⟩]
    have hνUK : ν (U \ K) ≤ η := calc
      ν (U \ K) ≤ ν (U \ E) + ν (E \ K) := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ η / 2 + η / 2 := add_le_add hU.le hK.le
      _ = η := ENNReal.add_halves η
    exact ⟨K, U, f, hKE, hEU, hKc, hKcl, hUo, hνUK, f.continuous, hfs, hfK, hfU,
      fun x ↦ hf01 x⟩
  choose K_k U_k ρ_k hKE hEU hKc hKcl hUo hνUK hcont hsupp hρK hρUc h01 using hstep
  have hsum_fin : (∑' k : ℕ, ν (U_k k \ K_k k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hνUK)
    have hgeom : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) = 2 := by
      simpa only [one_div] using ENNReal.tsum_geometric_two
    rw [hgeom]
    exact ENNReal.ofNat_ne_top
  have hBC : ∀ᵐ x ∂ν, ∀ᶠ k in atTop, x ∉ U_k k \ K_k k := ae_eventually_notMem hsum_fin
  have hae_real : ∀ᵐ x ∂ν, Tendsto (fun k ↦ ρ_k k x) atTop (𝓝 (E.indicator (1 : X → ℝ) x)) := by
    filter_upwards [hBC] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with k hxk
    by_cases hxE : x ∈ E
    · have hxK : x ∈ K_k k := by
        by_contra hxnotK
        exact hxk ⟨hEU k hxE, hxnotK⟩
      rw [Set.indicator_of_mem hxE, Pi.one_apply, hρK k hxK, Pi.one_apply]
    · rw [Set.indicator_of_notMem hxE]
      by_cases hxU : x ∈ U_k k
      · exact False.elim (hxk ⟨hxU, fun hxK ↦ hxE (hKE k hxK)⟩)
      · rw [hρUc k hxU, Pi.zero_apply]
  have hae_complex :
      ∀ᵐ x ∂ν, Tendsto (fun k ↦ (ccRealToLpInfty ν (hcont k) (hsupp k) : X → ℂ) x) atTop
        (𝓝 (linftyIndicatorComplex ν E hE x)) := by
    have hcoe_all : ∀ᵐ x ∂ν, ∀ k : ℕ,
        (ccRealToLpInfty ν (hcont k) (hsupp k) : X → ℂ) x = (ρ_k k x : ℂ) :=
      ae_all_iff.2 fun k ↦ coeFn_ccRealToLpInfty ν (hcont k) (hsupp k)
    filter_upwards [hae_real, hcoe_all, coeFn_linftyIndicatorComplex ν hE] with x hlim hcoe hind
    have hcast : Tendsto (fun k ↦ (ρ_k k x : ℂ)) atTop
        (𝓝 ((E.indicator (1 : X → ℝ) x : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hlim
    have hind_eq : ((E.indicator (1 : X → ℝ) x : ℝ) : ℂ) = linftyIndicatorComplex ν E hE x := by
      rw [hind]
      by_cases hxE : x ∈ E <;> simp [hxE]
    rw [← hind_eq]
    exact hcast.congr fun k ↦ (hcoe k).symm
  have heLp : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      Tendsto (fun k ↦ eLpNorm (fun x ↦ (ρ_k k x : ℂ) - E.indicator 1 x) p ν) atTop (𝓝 0) := by
    intro p hp1 hp_top
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hinv_pos : 0 < 1 / p.toReal := one_div_pos.2 hp_pos
    have hle (k : ℕ) :
        eLpNorm (fun x ↦ (ρ_k k x : ℂ) - E.indicator 1 x) p ν ≤
          ((1 / 2 : ℝ≥0∞) ^ (1 / p.toReal)) ^ k := by
      have hmeas_diff : AEStronglyMeasurable (fun x ↦ (ρ_k k x : ℂ) - E.indicator 1 x) ν :=
        ((Complex.continuous_ofReal.comp (hcont k)).aestronglyMeasurable).sub
          (aestronglyMeasurable_const.indicator hE)
      have hpt (x : X) :
          ‖(ρ_k k x : ℂ) - E.indicator 1 x‖ ≤ ‖(U_k k \ K_k k).indicator (fun _ : X ↦ (1 : ℝ)) x‖ :=
        by
        by_cases hxK : x ∈ K_k k
        · have hxE : x ∈ E := hKE k hxK
          have hnot : x ∉ U_k k \ K_k k := fun h ↦ h.2 hxK
          simp [hρK k hxK, hxE, hnot]
        by_cases hxU : x ∈ U_k k
        · rw [Set.indicator_of_mem (show x ∈ U_k k \ K_k k from ⟨hxU, hxK⟩), norm_one]
          by_cases hxE : x ∈ E
          · rw [Set.indicator_of_mem hxE, Pi.one_apply, ← Complex.ofReal_one,
              ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact abs_sub_le_iff.2 ⟨by linarith [(h01 k x).2], by linarith [(h01 k x).1]⟩
          · rw [Set.indicator_of_notMem hxE, sub_zero, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (h01 k x).1]
            exact (h01 k x).2
        · have hxnotE : x ∉ E := fun hxE ↦ hxU (hEU k hxE)
          have hnot : x ∉ U_k k \ K_k k := fun h ↦ hxU h.1
          simp [hρUc k hxU, hxnotE, hnot]
      have hmono : eLpNorm (fun x ↦ (ρ_k k x : ℂ) - E.indicator 1 x) p ν ≤
          eLpNorm ((U_k k \ K_k k).indicator (fun _ : X ↦ (1 : ℝ))) p ν :=
        eLpNorm_mono hmeas_diff hpt
      have hmeas_UK : NullMeasurableSet (U_k k \ K_k k) ν :=
        ((hUo k).measurableSet.diff (hKcl k).measurableSet).nullMeasurableSet
      calc eLpNorm (fun x ↦ (ρ_k k x : ℂ) - E.indicator 1 x) p ν
          ≤ eLpNorm ((U_k k \ K_k k).indicator (fun _ : X ↦ (1 : ℝ))) p ν := hmono
        _ = ‖(1 : ℝ)‖ₑ * ν (U_k k \ K_k k) ^ (1 / p.toReal) :=
            eLpNorm_indicator_const hmeas_UK hp0 hp_top
        _ ≤ 1 * ((1 / 2 : ℝ≥0∞) ^ k) ^ (1 / p.toReal) := by
            rw [eNorm_one]
            gcongr
            exact hνUK k
        _ = ((1 / 2 : ℝ≥0∞) ^ (1 / p.toReal)) ^ k := by
            rw [one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm,
              ENNReal.rpow_mul, ENNReal.rpow_natCast]
    have hr_lt_one : (1 / 2 : ℝ≥0∞) ^ (1 / p.toReal) < 1 := by
      have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by
        rw [one_div]
        exact ENNReal.inv_lt_one.2 (by norm_num)
      simpa only [ENNReal.one_rpow] using ENNReal.rpow_lt_rpow hhalf hinv_pos
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt_one) (fun _ ↦ bot_le) hle
  exact ⟨ρ_k, hcont, hsupp, h01, hae_real, hae_complex, heLp⟩

end CompactlySupportedApproximation

/-! ### 5. Master trace-extension theorem -/

section MasterTraceExtension

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private lemma integrable_lpTop_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (ρ : Lp ℂ ∞ ν) {d : α → ℂ} (hd : Integrable d ν) :
    Integrable (fun x ↦ ρ x * d x) ν := by
  refine (hd.norm.const_mul ‖ρ‖).mono'
    ((Lp.aestronglyMeasurable ρ).mul hd.aestronglyMeasurable) ?_
  filter_upwards [Lp.ae_norm_le_norm_top ρ] with x hρ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)

/-- **Master trace-extension theorem**: on a locally compact Hausdorff second-countable Borel space
equipped with a locally finite measure `ν`, let `T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν` be trace-class
(`T.nuclearENorm ≠ ∞`) and `d : X → ℂ` be `ν`-integrable. If
`(Lp.mulOp (ccRealToLpInfty ν hφ hsupp) ∘L T).operatorTrace = ∫ x, (φ x : ℂ) * d x ∂ν` holds for
every `[0, 1]`-valued compactly supported continuous function `φ : X → ℝ`, then for **every**
symbol `ρ : Lp ℂ ∞ ν`, the product `x ↦ ρ x * d x` is `ν`-integrable and
`(Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * d x ∂ν`. -/
theorem operatorTrace_mulOp_eq_integral_of_compactlySupported {ν : Measure X}
    [IsLocallyFiniteMeasure ν] {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hT : T.nuclearENorm ≠ ∞)
    {d : X → ℂ} (hd : Integrable d ν)
    (hcc : ∀ (φ : X → ℝ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ),
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
        (Lp.mulOp (ccRealToLpInfty ν hφ hsupp) ∘L T).operatorTrace =
          ∫ x, (φ x : ℂ) * d x ∂ν)
    (ρ : Lp ℂ ∞ ν) :
    Integrable (fun x ↦ ρ x * d x) ν ∧
      (Lp.mulOp ρ ∘L T).operatorTrace = ∫ x, ρ x * d x ∂ν := by
  refine ⟨integrable_lpTop_mul ρ hd, ?_⟩
  -- Step A: finite-measure measurable indicators via Urysohn + Borel–Cantelli + DCT.
  have hfin_ind : ∀ (E : Set X) (hE : MeasurableSet E), ν E < ∞ →
      (Lp.mulOp (linftyIndicatorComplex ν E hE) ∘L T).operatorTrace =
        ∫ x, linftyIndicatorComplex ν E hE x * d x ∂ν := by
    intro E hE hEν
    obtain ⟨ρ_k, hcont, hsupp, h01, -, hae_complex, -⟩ :=
      exists_seq_compactlySupported_tendsto_ae_indicator (ν := ν) hE hEν
    let sym : ℕ → Lp ℂ ∞ ν := fun k ↦ ccRealToLpInfty ν (hcont k) (hsupp k)
    have hnorm (k : ℕ) : ‖sym k‖ ≤ 1 := norm_ccRealToLpInfty_le_one ν (hcont k) (hsupp k) (h01 k)
    have htr_lim : Tendsto (fun k ↦ (Lp.mulOp (sym k) ∘L T).operatorTrace) atTop
        (𝓝 (Lp.mulOp (linftyIndicatorComplex ν E hE) ∘L T).operatorTrace) :=
      tendsto_operatorTrace_mulOp_comp_of_ae_tendsto hnorm hae_complex hT
    have hint_lim : Tendsto (fun k ↦ ∫ x, (ρ_k k x : ℂ) * d x ∂ν) atTop
        (𝓝 (∫ x, linftyIndicatorComplex ν E hE x * d x ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖d x‖)
        (fun k ↦ ((Complex.continuous_ofReal.comp (hcont k)).aestronglyMeasurable).mul
          hd.aestronglyMeasurable) hd.norm (fun k ↦ .of_forall fun x ↦ ?_) ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h01 k x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (h01 k x).2
      · have hcoe_all : ∀ᵐ x ∂ν, ∀ k : ℕ, sym k x = (ρ_k k x : ℂ) :=
          ae_all_iff.2 fun k ↦ coeFn_ccRealToLpInfty ν (hcont k) (hsupp k)
        filter_upwards [hae_complex, hcoe_all] with x hx hcoe
        have hx' : Tendsto (fun k ↦ (ρ_k k x : ℂ)) atTop (𝓝 (linftyIndicatorComplex ν E hE x)) :=
          hx.congr fun k ↦ hcoe k
        exact hx'.mul tendsto_const_nhds
    have heq : (fun k ↦ (Lp.mulOp (sym k) ∘L T).operatorTrace) =
        fun k ↦ ∫ x, (ρ_k k x : ℂ) * d x ∂ν :=
      funext fun k ↦ hcc (ρ_k k) (hcont k) (hsupp k) (h01 k)
    exact tendsto_nhds_unique (heq ▸ htr_lim) hint_lim
  -- Step B: arbitrary measurable indicators via compact exhaustion.
  have hall_ind : ∀ (E : Set X) (hE : MeasurableSet E),
      (Lp.mulOp (linftyIndicatorComplex ν E hE) ∘L T).operatorTrace =
        ∫ x, linftyIndicatorComplex ν E hE x * d x ∂ν := by
    intro E hE
    obtain ⟨E_seq, hE_meas, -, -, hE_fin, hE_pt, hE_norm⟩ :=
      exists_seq_measurable_lt_top_indicator_tendsto (ν := ν) hE
    let sym : ℕ → Lp ℂ ∞ ν := fun n ↦ linftyIndicatorComplex ν (E_seq n) (hE_meas n)
    have hcoe_all : ∀ᵐ x ∂ν, ∀ n : ℕ, sym n x = (E_seq n).indicator (1 : X → ℂ) x :=
      ae_all_iff.2 fun n ↦ coeFn_linftyIndicatorComplex ν (hE_meas n)
    have hae_lim : ∀ᵐ x ∂ν, Tendsto (fun n ↦ sym n x) atTop
        (𝓝 (linftyIndicatorComplex ν E hE x)) := by
      filter_upwards [hcoe_all, coeFn_linftyIndicatorComplex ν hE] with x hcoe hind
      rw [hind]
      exact (hE_pt x).congr fun n ↦ (hcoe n).symm
    have htr_lim : Tendsto (fun n ↦ (Lp.mulOp (sym n) ∘L T).operatorTrace) atTop
        (𝓝 (Lp.mulOp (linftyIndicatorComplex ν E hE) ∘L T).operatorTrace) :=
      tendsto_operatorTrace_mulOp_comp_of_ae_tendsto hE_norm hae_lim hT
    have hint_lim : Tendsto (fun n ↦ ∫ x, sym n x * d x ∂ν) atTop
        (𝓝 (∫ x, linftyIndicatorComplex ν E hE x * d x ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖d x‖)
        (fun n ↦ (Lp.aestronglyMeasurable (sym n)).mul hd.aestronglyMeasurable) hd.norm
        (fun n ↦ ?_) ?_
      · filter_upwards [Lp.ae_norm_le_norm_top (sym n)] with x hle
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hle.trans (hE_norm n))
      · filter_upwards [hae_lim] with x hx
        exact hx.mul tendsto_const_nhds
    have heq : (fun n ↦ (Lp.mulOp (sym n) ∘L T).operatorTrace) =
        fun n ↦ ∫ x, sym n x * d x ∂ν :=
      funext fun n ↦ hfin_ind (E_seq n) (hE_meas n) (hE_fin n)
    exact tendsto_nhds_unique (heq ▸ htr_lim) hint_lim
  -- Step C: construct both sides as continuous `ℂ`-linear functionals on `Lp ℂ ∞ ν` and apply
  -- `ContinuousLinearMap.ext_linftyIndicatorComplex`.
  have hT_lt : T.nuclearENorm < ∞ := lt_top_iff_ne_top.2 hT
  let L₁_lin : Lp ℂ ∞ ν →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ (Lp.mulOp ψ ∘L T).operatorTrace
      map_add' := fun ψ₁ ψ₂ ↦ by
        have hm₁ := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt
          (Lp.mulOp ψ₁)
        have hm₂ := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt
          (Lp.mulOp ψ₂)
        have hsum : Lp.mulOp (ψ₁ + ψ₂) ∘L T = (Lp.mulOp ψ₁ ∘L T) + (Lp.mulOp ψ₂ ∘L T) := by
          rw [Lp.mulOp_add, ContinuousLinearMap.add_comp]
        rw [hsum, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hm₁ hm₂]
      map_smul' := fun c ψ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Lp.mulOp_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.operatorTrace_smul] }
  have hL₁_bound : ∀ ψ : Lp ℂ ∞ ν, ‖L₁_lin ψ‖ ≤ T.nuclearENorm.toReal * ‖ψ‖ := by
    intro ψ
    have hm := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt
      (Lp.mulOp ψ)
    have hle1 : ‖(Lp.mulOp ψ ∘L T).operatorTrace‖ ≤ (Lp.mulOp ψ ∘L T).nuclearENorm.toReal :=
      ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hm
    have hle2 : (Lp.mulOp ψ ∘L T).nuclearENorm ≤
        ‖Lp.mulOp (E := ℂ) (p := 2) ψ‖ₑ * T.nuclearENorm := by
      calc (Lp.mulOp ψ ∘L T).nuclearENorm
          = (Lp.mulOp ψ ∘L T ∘L ContinuousLinearMap.id ℂ (Lp ℂ 2 ν)).nuclearENorm := by
            rw [ContinuousLinearMap.comp_id]
        _ ≤ ‖Lp.mulOp (E := ℂ) (p := 2) ψ‖ₑ * T.nuclearENorm *
              ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 ν)‖ₑ :=
            ContinuousLinearMap.nuclearENorm_comp_comp_le _ _ _
        _ ≤ ‖Lp.mulOp (E := ℂ) (p := 2) ψ‖ₑ * T.nuclearENorm * 1 := by
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_one.2 (ContinuousLinearMap.norm_id_le)
        _ = ‖Lp.mulOp (E := ℂ) (p := 2) ψ‖ₑ * T.nuclearENorm := mul_one _
    have hfin : ‖Lp.mulOp (E := ℂ) (p := 2) ψ‖ₑ * T.nuclearENorm ≠ ∞ :=
      ENNReal.mul_ne_top eNorm_ne_top hT
    calc ‖L₁_lin ψ‖
        ≤ (Lp.mulOp ψ ∘L T).nuclearENorm.toReal := hle1
      _ ≤ (‖Lp.mulOp (E := ℂ) (p := 2) ψ‖ₑ * T.nuclearENorm).toReal :=
          ENNReal.toReal_mono hfin hle2
      _ = ‖Lp.mulOp (E := ℂ) (p := 2) ψ‖ * T.nuclearENorm.toReal := by
          rw [ENNReal.toReal_mul, toReal_eNorm]
      _ ≤ ‖ψ‖ * T.nuclearENorm.toReal :=
          mul_le_mul_of_nonneg_right (Lp.norm_mulOp_le ψ) ENNReal.toReal_nonneg
      _ = T.nuclearENorm.toReal * ‖ψ‖ := mul_comm _ _
  let L₁ : Lp ℂ ∞ ν →L[ℂ] ℂ := L₁_lin.mkContinuous T.nuclearENorm.toReal hL₁_bound
  let L₂_lin : Lp ℂ ∞ ν →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ∫ x, ψ x * d x ∂ν
      map_add' := fun ψ₁ ψ₂ ↦ by
        have hcongr : ∫ x, (ψ₁ + ψ₂ : Lp ℂ ∞ ν) x * d x ∂ν =
            ∫ x, (ψ₁ x * d x + ψ₂ x * d x) ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with x hx
          rw [hx, Pi.add_apply, add_mul]
        rw [hcongr, integral_add (integrable_lpTop_mul ψ₁ hd) (integrable_lpTop_mul ψ₂ hd)]
      map_smul' := fun c ψ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c ψ] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
  have hL₂_bound : ∀ ψ : Lp ℂ ∞ ν, ‖L₂_lin ψ‖ ≤ (∫ x, ‖d x‖ ∂ν) * ‖ψ‖ := by
    intro ψ
    have hae : ∀ᵐ x ∂ν, ‖ψ x * d x‖ ≤ ‖ψ‖ * ‖d x‖ := by
      filter_upwards [Lp.ae_norm_le_norm_top ψ] with x hψ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hψ (norm_nonneg _)
    calc ‖L₂_lin ψ‖
        ≤ ∫ x, ‖ψ‖ * ‖d x‖ ∂ν := norm_integral_le_of_norm_le (hd.norm.const_mul ‖ψ‖) hae
      _ = ‖ψ‖ * ∫ x, ‖d x‖ ∂ν := integral_const_mul ‖ψ‖ _
      _ = (∫ x, ‖d x‖ ∂ν) * ‖ψ‖ := mul_comm _ _
  let L₂ : Lp ℂ ∞ ν →L[ℂ] ℂ := L₂_lin.mkContinuous (∫ x, ‖d x‖ ∂ν) hL₂_bound
  have hL_eq : L₁ = L₂ := ContinuousLinearMap.ext_linftyIndicatorComplex hall_ind
  exact DFunLike.congr_fun hL_eq ρ

/-- Specialization of `MeasureTheory.operatorTrace_mulOp_eq_integral_of_compactlySupported` to the
unit symbol `ρ = 1`: if `(Lp.mulOp (ccRealToLpInfty ν hφ hsupp) ∘L T).operatorTrace =
∫ x, (φ x : ℂ) * d x ∂ν` holds for every `[0, 1]`-valued compactly supported continuous `φ : X → ℝ`,
then `T.operatorTrace = ∫ x, d x ∂ν`. -/
theorem operatorTrace_eq_integral_of_compactlySupported {ν : Measure X}
    [IsLocallyFiniteMeasure ν] {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν} (hT : T.nuclearENorm ≠ ∞)
    {d : X → ℂ} (hd : Integrable d ν)
    (hcc : ∀ (φ : X → ℝ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ),
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
        (Lp.mulOp (ccRealToLpInfty ν hφ hsupp) ∘L T).operatorTrace =
          ∫ x, (φ x : ℂ) * d x ∂ν) :
    T.operatorTrace = ∫ x, d x ∂ν := by
  have h1 := (operatorTrace_mulOp_eq_integral_of_compactlySupported hT hd hcc (1 : Lp ℂ ∞ ν)).2
  rw [Lp.mulOp_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h1
  refine h1.trans (integral_congr_ae ?_)
  filter_upwards [Lp.coeFn_one (E := ℂ) (μ := ν)] with x hx
  rw [hx, Pi.one_apply, one_mul]

end MasterTraceExtension

/-! ### 6. Concrete benchmark witness on `(ℝ, volume)` -/

section ConcreteWitness

/-- The unit indicator vector in `Lp ℂ 2 (volume : Measure ℝ)` supported on `Set.Icc (0 : ℝ) 1`. -/
def unitIccL2Complex : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp (s := Set.Icc (0 : ℝ) 1) 2 measurableSet_Icc (by simp) (1 : ℂ)

/-- The concrete rank-one trace-class projection on `Lp ℂ 2 (volume : Measure ℝ)` associated to
`MeasureTheory.unitIccL2Complex`. -/
def unitIccRankOneCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  InnerProductSpace.rankOne ℂ unitIccL2Complex unitIccL2Complex

/-- Verification of `MeasureTheory.operatorTrace_mulOp_eq_integral_of_compactlySupported` on the
concrete non-degenerate rank-one operator `MeasureTheory.unitIccRankOneCLM` on
`Lp ℂ 2 (volume : Measure ℝ)`: for every `ρ : Lp ℂ ∞ (volume : Measure ℝ)`,
`(Lp.mulOp ρ ∘L unitIccRankOneCLM).operatorTrace = ∫ x in Set.Icc (0 : ℝ) 1, ρ x ∂volume`. -/
theorem operatorTrace_mulOp_unitIccRankOneCLM (ρ : Lp ℂ ∞ (volume : Measure ℝ)) :
    (Lp.mulOp ρ ∘L unitIccRankOneCLM).operatorTrace =
      ∫ x in Set.Icc (0 : ℝ) 1, ρ x ∂volume := by
  have hT : unitIccRankOneCLM.nuclearENorm ≠ ∞ := by
    rw [unitIccRankOneCLM, ContinuousLinearMap.nuclearENorm_rankOne]
    exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top
  let d : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator 1
  have hd : Integrable d (volume : Measure ℝ) :=
    (integrableOn_const (hs := by simp)).integrable_indicator measurableSet_Icc
  have hcc_all (φ : ℝ → ℝ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
      (Lp.mulOp (ccRealToLpInfty (volume : Measure ℝ) hφ hsupp) ∘L
        unitIccRankOneCLM).operatorTrace = ∫ x, (φ x : ℂ) * d x ∂volume := by
    have hcomp : Lp.mulOp (ccRealToLpInfty (volume : Measure ℝ) hφ hsupp) ∘L unitIccRankOneCLM =
        InnerProductSpace.rankOne ℂ
          (Lp.mulOp (ccRealToLpInfty (volume : Measure ℝ) hφ hsupp) unitIccL2Complex)
          unitIccL2Complex := by
      ext w
      simp [unitIccRankOneCLM, InnerProductSpace.rankOne_apply]
    rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
        (hs := measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (hμs := by simp) (c := (1 : ℂ)),
      Lp.coeFn_mulOp (ccRealToLpInfty (volume : Measure ℝ) hφ hsupp) unitIccL2Complex,
      coeFn_ccRealToLpInfty (volume : Measure ℝ) hφ hsupp] with x hu hmul hcoe
    change _ = (φ x : ℂ) * (Set.Icc (0 : ℝ) 1).indicator (1 : ℝ → ℂ) x
    rw [RCLike.inner_apply, hmul, smul_eq_mul, hcoe, unitIccL2Complex, hu]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  have hres := (operatorTrace_mulOp_eq_integral_of_compactlySupported hT hd
    (fun φ hφ hsupp _ ↦ hcc_all φ hφ hsupp) ρ).2
  rw [hres, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [d, hx]

/-- Exact nonzero trace witness: `unitIccRankOneCLM.operatorTrace = 1`. -/
@[simp]
theorem operatorTrace_unitIccRankOneCLM : unitIccRankOneCLM.operatorTrace = 1 := by
  have h := operatorTrace_mulOp_unitIccRankOneCLM (1 : Lp ℂ ∞ (volume : Measure ℝ))
  rw [Lp.mulOp_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h
  have hint : ∫ x in Set.Icc (0 : ℝ) 1, (1 : Lp ℂ ∞ (volume : Measure ℝ)) x ∂volume =
      ∫ x in Set.Icc (0 : ℝ) 1, (fun _ : ℝ ↦ (1 : ℂ)) x ∂volume :=
    integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_one (E := ℂ) (μ := (volume : Measure ℝ))))
  rw [h, hint, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]

end ConcreteWitness

end MeasureTheory
