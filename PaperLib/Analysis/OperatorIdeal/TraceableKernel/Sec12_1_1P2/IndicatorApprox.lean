/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.Approximation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UrysohnsLemma
public import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Function.Lp.One

/-!
# Complex `L∞` indicators, multiplication-operator convergence, and cutoff approximations

This module supplies measure-theoretic and topological approximation tools for complex-valued
essentially bounded functions, multiplication operators on `L²`, regular Borel measures on locally
compact spaces, and compact shells defined by a proper positive modulus, extending
`MeasureTheory.linftyIndicatorComplex` from
`PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.Approximation`.

## Main declarations

* `MeasureTheory.linftyIndicatorComplex_of_measure_eq_zero`: the complex `L∞` indicator of a
  measure-zero set is `0`.
* `MeasureTheory.SimpleFunc.toLpTop_piecewise_const_zero_complex`: a complex scalar multiple of a
  measurable indicator simple function maps to a scalar multiple of
  `MeasureTheory.linftyIndicatorComplex`.
* `MeasureTheory.SimpleFunc.denseRange_toLpTop_of_properSpace`: simple functions with values in a
  proper Borel normed space are dense in `Lp E ∞ μ`.
* `LinearMap.ext_linftyIndicatorComplex`: continuous `ℂ`-linear maps out of `Lp ℂ ∞ μ` are
  determined by their values on measurable indicators `MeasureTheory.linftyIndicatorComplex`.
* `MeasureTheory.memLp_top_of_continuous_hasCompactSupport`: every compactly supported continuous
  complex-valued function belongs to `L∞`.
* `MeasureTheory.continuousCompactSupportToLinftyC`: canonical embedding of a compactly supported
  continuous function into `Lp ℂ ∞ μ`.
* `MeasureTheory.Lp.tendsto_multiplicationOperator_of_ae_tendsto_of_bound`: strong operator
  convergence of multiplication operators on `L²` from uniformly bounded almost-everywhere
  convergence of symbols.
* `MeasureTheory.Lp.tendsto_multiplicationOperator_of_tendsto_norm`: operator-norm convergence of
  multiplication operators from `L∞`-norm convergence of symbols.
* `MeasureTheory.Lp.tendsto_multiplicationOperator_compactExhaustion`: strong operator convergence
  of indicator cutoffs along a compact exhaustion.
* `MeasureTheory.exists_seq_continuous_hasCompactSupport_tendsto_indicator`: simultaneous
  almost-everywhere and `Lᵖ` (`1 ≤ p < ∞`) approximation of a finite-measure indicator by
  `[0, 1]`-valued compactly supported continuous functions.
* `MeasureTheory.modShell`: the modulus shell `{g | Λ⁻¹ ≤ mod g ∧ mod g ≤ Λ}`.
* `MeasureTheory.isCompact_modShell`, `MeasureTheory.iUnion_modShell_nat`,
  `MeasureTheory.modShell_subset_interior_modShell`, `MeasureTheory.exists_modShell_cutoff`:
  compactness, exhaustion, interior nesting, and compactly supported `[0, 1]`-valued continuous
  cutoffs for modulus shells.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

/-! ### Extensions for complex `L∞` indicators and density of simple functions -/

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- The complex `L∞` indicator of a measure-zero set is zero. -/
theorem linftyIndicatorComplex_of_measure_eq_zero (hs : MeasurableSet s) (h : μ s = 0) :
    linftyIndicatorComplex μ s hs = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linftyIndicatorComplex μ hs, Lp.coeFn_zero ℂ ∞ μ,
    measure_eq_zero_iff_ae_notMem.1 h] with x hx h0 hxs
  rw [hx, h0, Set.indicator_of_notMem hxs, Pi.zero_apply]

end MeasureTheory

namespace MeasureTheory.SimpleFunc

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}

/-- A complex scalar multiple of a measurable indicator simple function maps in `L∞` to that scalar
multiple of `MeasureTheory.linftyIndicatorComplex`. -/
theorem toLpTop_piecewise_const_zero_complex (hs : MeasurableSet s) (c : ℂ) :
    SimpleFunc.toLpTop μ ℂ (SimpleFunc.piecewise s hs (SimpleFunc.const α c) 0) =
      c • linftyIndicatorComplex μ s hs := by
  refine Lp.ext ?_
  filter_upwards [SimpleFunc.coeFn_toLpTop (μ := μ) (𝕜 := ℂ)
      (SimpleFunc.piecewise s hs (SimpleFunc.const α c) 0),
    Lp.coeFn_smul c (linftyIndicatorComplex μ s hs),
    coeFn_linftyIndicatorComplex μ hs] with x hx hsmul hind
  rw [hx, hsmul, Pi.smul_apply, hind, smul_eq_mul]
  by_cases hxs : x ∈ s <;> simp [hxs]

/-- Simple functions with values in a proper Borel normed module are dense in `Lp E ∞ μ` for any
measure `μ`. -/
theorem denseRange_toLpTop_of_properSpace
    {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [MeasurableSpace E] [BorelSpace E] [ProperSpace E] :
    DenseRange (SimpleFunc.toLpTop μ 𝕜 : SimpleFunc α E →ₗ[𝕜] Lp E ∞ μ) := by
  classical
  intro φ
  set C := ‖φ‖
  have hφ := Lp.aestronglyMeasurable φ
  set f : α → E := fun x ↦ if ‖hφ.mk φ x‖ ≤ C then hφ.mk φ x else 0 with hf_def
  have hmeas_mk : Measurable (hφ.mk φ) := hφ.stronglyMeasurable_mk.measurable
  have hf : Measurable f :=
    Measurable.ite (measurableSet_le hmeas_mk.norm measurable_const) hmeas_mk measurable_const
  have hfC (x : α) : f x ∈ Metric.closedBall (0 : E) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [f]
    split_ifs with h
    · exact h
    · simpa only [norm_zero] using norm_nonneg φ
  have hφf : φ =ᵐ[μ] f := by
    filter_upwards [hφ.ae_eq_mk, Lp.ae_norm_le_norm_top φ] with x hmk hle
    have hnorm : ‖hφ.mk φ x‖ ≤ C := by simpa [hmk] using hle
    simp only [hf_def, hnorm, ↓reduceIte, hmk]
  have h₀ : (0 : E) ∈ Metric.closedBall 0 C := Metric.mem_closedBall_self (norm_nonneg φ)
  have hunif := tendstoUniformly_approxOn hf h₀ (isCompact_closedBall (0 : E) C).totallyBounded
    fun x ↦ subset_closure (hfC x)
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun n ↦ SimpleFunc.toLpTop μ 𝕜 (approxOn f hf _ 0 h₀ n)) ?_
    (Eventually.of_forall fun n ↦ Set.mem_range_self _)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 hunif (ε / 2) (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine (Lp.norm_top_le_of_ae_bound (by positivity) ?_).trans_lt (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub (SimpleFunc.toLpTop μ 𝕜 (approxOn f hf _ 0 h₀ n)) φ,
    SimpleFunc.coeFn_toLpTop (μ := μ) (𝕜 := 𝕜) (approxOn f hf _ 0 h₀ n), hφf] with x hsub hx hφx
  rw [hsub, Pi.sub_apply, hx, hφx, ← dist_eq_norm, dist_comm]
  exact (hN n hn x).le

end MeasureTheory.SimpleFunc

namespace LinearMap

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A continuous `ℂ`-linear map out of `Lp ℂ ∞ μ` into a `T2Space` is determined by its values on
the complex `L∞` indicators `MeasureTheory.linftyIndicatorComplex` of measurable sets. -/
theorem ext_linftyIndicatorComplex {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [T2Space E] {f g : Lp ℂ ∞ μ →ₗ[ℂ] E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s (hs : MeasurableSet s),
      f (linftyIndicatorComplex μ s hs) = g (linftyIndicatorComplex μ s hs)) :
    f = g := by
  have hsimple : f ∘ₗ SimpleFunc.toLpTop μ ℂ = g ∘ₗ SimpleFunc.toLpTop μ ℂ := by
    ext φ
    induction φ using SimpleFunc.induction with
    | const c hs => simp [SimpleFunc.toLpTop_piecewise_const_zero_complex, h]
    | add _ hφ hψ => simp_all
  exact LinearMap.coe_injective <|
    (SimpleFunc.denseRange_toLpTop_of_properSpace (μ := μ) (𝕜 := ℂ) (E := ℂ)).equalizer
      hf hg (congrArg DFunLike.coe hsimple)

end LinearMap

/-! ### Compactly supported continuous `L∞` symbols and multiplication-operator convergence -/

namespace MeasureTheory

section ContinuousCompactSupportLinfty

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  {μ : Measure α}

/-- Every compactly supported continuous complex-valued function lies in `L∞(μ)`. -/
theorem memLp_top_of_continuous_hasCompactSupport (μ : Measure α) {f : α → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) : MemLp f ∞ μ :=
  hfc.memLp_top_of_hasCompactSupport hfs μ

variable (μ) in
/-- Canonical embedding of a compactly supported continuous complex-valued function into
`Lp ℂ ∞ μ`. -/
def continuousCompactSupportToLinftyC {f : α → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Lp ℂ ∞ μ :=
  (memLp_top_of_continuous_hasCompactSupport μ hfc hfs).toLp f

/-- Definitional unfolding lemma for `MeasureTheory.continuousCompactSupportToLinftyC`. -/
theorem continuousCompactSupportToLinftyC_def {f : α → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    continuousCompactSupportToLinftyC μ hfc hfs =
      (memLp_top_of_continuous_hasCompactSupport μ hfc hfs).toLp f := by
  rfl

/-- The `L∞` class `MeasureTheory.continuousCompactSupportToLinftyC μ hfc hfs` agrees almost
everywhere with `f`. -/
theorem coeFn_continuousCompactSupportToLinftyC {f : α → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    continuousCompactSupportToLinftyC μ hfc hfs =ᵐ[μ] f := by
  rw [continuousCompactSupportToLinftyC_def]
  exact (memLp_top_of_continuous_hasCompactSupport μ hfc hfs).coeFn_toLp

/-- A uniform pointwise norm bound on a compactly supported continuous function bounds the `L∞` norm
of its `MeasureTheory.continuousCompactSupportToLinftyC` class. -/
theorem norm_continuousCompactSupportToLinftyC_le {f : α → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖continuousCompactSupportToLinftyC μ hfc hfs‖ ≤ C := by
  refine Lp.norm_top_le_of_ae_bound hC0 ?_
  filter_upwards [coeFn_continuousCompactSupportToLinftyC (μ := μ) hfc hfs] with x hx
  rw [hx]
  exact hC x

end ContinuousCompactSupportLinfty

namespace Lp

section MultiplicationConvergence

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Strong operator convergence of multiplication operators on `Lp ℂ 2 μ` from uniformly bounded
almost-everywhere convergence of symbols in `Lp ℂ ∞ μ`. -/
theorem tendsto_multiplicationOperator_of_ae_tendsto_of_bound
    {ρ : ℕ → Lp ℂ ∞ μ} {ρ₀ : Lp ℂ ∞ μ} {C : ℝ}
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖ρ n x‖ ≤ C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ρ n x) atTop (𝓝 (ρ₀ x))) :
    ∀ f : Lp ℂ 2 μ,
      Tendsto (fun n ↦ multiplicationOperator (ρ n) f) atTop (𝓝 (multiplicationOperator ρ₀ f)) := by
  intro f
  have hdiff_sq :
      Tendsto
        (fun n ↦
          ∫ x, ‖(multiplicationOperator (ρ n) f - multiplicationOperator ρ₀ f) x‖ ^ 2 ∂μ)
        atTop (𝓝 (∫ _x : α, (0 : ℝ) ∂μ)) := by
    have hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
      have := (integrable_norm_rpow_iff (Lp.aestronglyMeasurable f) (by norm_num)
        ENNReal.ofNat_ne_top).2 (Lp.memLp f)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ((max C 0 + ‖ρ₀‖) ^ 2) * ‖f x‖ ^ 2) ?_ (hf2.const_mul _) ?_ ?_
    · intro n
      exact ((Lp.aestronglyMeasurable _).norm.pow 2)
    · intro n
      filter_upwards [Lp.coeFn_sub (multiplicationOperator (ρ n) f) (multiplicationOperator ρ₀ f),
        multiplicationOperator_ae (ρ n) f, multiplicationOperator_ae ρ₀ f,
        hbound n, Lp.ae_norm_le_norm_top ρ₀] with x hsub h1 h2 hbn h0
      rw [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply, h1, h2,
        smul_eq_mul, smul_eq_mul, ← sub_mul, norm_mul, mul_pow]
      gcongr
      calc ‖ρ n x - ρ₀ x‖ ≤ ‖ρ n x‖ + ‖ρ₀ x‖ := norm_sub_le _ _
        _ ≤ max C 0 + ‖ρ₀‖ := add_le_add (hbn.trans (le_max_left C 0)) h0
    · filter_upwards [ae_all_iff.2 fun n ↦
          Lp.coeFn_sub (multiplicationOperator (ρ n) f) (multiplicationOperator ρ₀ f),
        ae_all_iff.2 fun n ↦ multiplicationOperator_ae (ρ n) f,
        multiplicationOperator_ae ρ₀ f, hae] with x hsub h1 h2 hx
      have hconv : Tendsto (fun n ↦ ‖(ρ n x - ρ₀ x) * f x‖ ^ 2) atTop (𝓝 0) := by
        have hsub0 : Tendsto (fun n ↦ ρ n x - ρ₀ x) atTop (𝓝 0) := by
          simpa only [sub_self] using hx.sub_const (ρ₀ x)
        have hmul0 : Tendsto (fun n ↦ (ρ n x - ρ₀ x) * f x) atTop (𝓝 0) := by
          simpa only [zero_mul] using hsub0.mul_const (f x)
        have hnorm0 : Tendsto (fun n ↦ ‖(ρ n x - ρ₀ x) * f x‖ ^ 2) atTop (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
          hmul0.norm.pow 2
        simpa using hnorm0
      refine hconv.congr fun n ↦ ?_
      rw [hsub n, Pi.sub_apply, h1 n, h2, smul_eq_mul, smul_eq_mul, ← sub_mul]
  have hnorm_sq :
      Tendsto (fun n ↦ ‖multiplicationOperator (ρ n) f - multiplicationOperator ρ₀ f‖ ^ 2)
        atTop (𝓝 0) := by
    simpa only [Lp.integral_norm_sq_eq_norm_sq, integral_zero] using hdiff_sq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt :
      Tendsto
        (fun n ↦
          Real.sqrt (‖multiplicationOperator (ρ n) f - multiplicationOperator ρ₀ f‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Operator-norm convergence of multiplication operators on `Lp E 2 μ` from `L∞`-norm convergence
of symbols. -/
theorem tendsto_multiplicationOperator_of_tendsto_norm {ι E : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ρ : ι → Lp ℂ ∞ μ} {ρ₀ : Lp ℂ ∞ μ} (hρ : Tendsto ρ l (𝓝 ρ₀)) :
    Tendsto (fun i ↦ multiplicationOperator (E := E) (ρ i)) l
      (𝓝 (multiplicationOperator (E := E) ρ₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hρ ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hρ
  have hsub :
      multiplicationOperator (E := E) (ρ i) - multiplicationOperator (E := E) ρ₀ =
        multiplicationOperator (E := E) (ρ i - ρ₀) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, multiplicationOperator_add]
    have hneg : multiplicationOperator (E := E) (-ρ₀) = -multiplicationOperator (E := E) ρ₀ := by
      rw [← neg_one_smul ℂ ρ₀, multiplicationOperator_smul, neg_one_smul]
    rw [hneg]
  rw [hsub]
  exact norm_multiplicationOperator_le (ρ i - ρ₀)

/-- Strong operator convergence of indicator multiplication operators truncated along a compact
exhaustion of a Hausdorff Borel space. -/
theorem tendsto_multiplicationOperator_compactExhaustion
    [TopologicalSpace α] [T2Space α] [BorelSpace α]
    (K : CompactExhaustion α) {E : Set α} (hE : MeasurableSet E) :
    ∀ f : Lp ℂ 2 μ,
      Tendsto
        (fun n ↦
          multiplicationOperator
            (linftyIndicatorComplex μ (E ∩ K n) (hE.inter (K.isCompact n).measurableSet)) f)
        atTop (𝓝 (multiplicationOperator (linftyIndicatorComplex μ E hE) f)) := by
  refine tendsto_multiplicationOperator_of_ae_tendsto_of_bound (C := 1) ?_ ?_
  · intro n
    filter_upwards [coeFn_linftyIndicatorComplex μ
      (hE.inter (K.isCompact n).measurableSet)] with x hx
    rw [hx]
    by_cases hmem : x ∈ E ∩ K n <;> simp [hmem]
  · filter_upwards [ae_all_iff.2 fun n ↦
        coeFn_linftyIndicatorComplex μ (hE.inter (K.isCompact n).measurableSet),
      coeFn_linftyIndicatorComplex μ hE] with x hKn hE_ae
    obtain ⟨N, hN⟩ := K.exists_mem x
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    rw [hKn n, hE_ae]
    have hxKn : x ∈ K n := K.subset hn hN
    by_cases hxE : x ∈ E <;> simp [hxE, hxKn]

end MultiplicationConvergence

end Lp

/-! ### Borel–Cantelli and Urysohn approximation of finite-measure indicators -/

section IndicatorApprox

variable {X : Type*} [TopologicalSpace X] [R1Space X] [WeaklyLocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]

/-- Given a measurable set `E` of finite measure for a regular Borel measure on a weakly locally
compact `R₁` space, there exists a sequence of `[0, 1]`-valued compactly supported continuous
functions converging to `1_E` both almost everywhere and in `Lᵖ` for every `1 ≤ p < ∞`. -/
theorem exists_seq_continuous_hasCompactSupport_tendsto_indicator
    {E : Set X} (hE : MeasurableSet E) (hμE : μ E < ∞) :
    ∃ f : ℕ → X → ℝ,
      (∀ n, Continuous (f n)) ∧
      (∀ n, HasCompactSupport (f n)) ∧
      (∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (E.indicator (fun _ ↦ (1 : ℝ)) x))) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
        Tendsto (fun n ↦ eLpNorm (fun x ↦ f n x - E.indicator (fun _ ↦ (1 : ℝ)) x) p μ)
          atTop (𝓝 0)) := by
  have hhalf_lt : (2 : ℝ≥0∞)⁻¹ < 1 := by norm_num
  have hhalf_ne (k : ℕ) : ((2 : ℝ≥0∞)⁻¹) ^ k ≠ 0 :=
    pow_ne_zero k (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hstep : ∀ n : ℕ, ∃ (K U : Set X) (g : C(X, ℝ)),
      K ⊆ E ∧ IsCompact K ∧ IsClosed K ∧ μ (E \ K) < ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) ∧
      E ⊆ U ∧ IsOpen U ∧ μ (U \ E) < ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) ∧
      Set.EqOn g 1 K ∧ Set.EqOn g 0 Uᶜ ∧ HasCompactSupport g ∧ ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    obtain ⟨K, hKE, hKc, hKcl, hKμ⟩ :=
      hE.exists_isCompact_isClosed_sdiff_lt hμE.ne (hhalf_ne (n + 2))
    obtain ⟨U, hEU, hUo, -, hUμ⟩ :=
      hE.exists_isOpen_sdiff_lt hμE.ne (hhalf_ne (n + 2))
    obtain ⟨g, hgK, hgU, hgs, hg01⟩ := exists_continuous_one_zero_of_isCompact hKc
      hUo.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 (hKE.trans hEU))
    exact ⟨K, U, g, hKE, hKc, hKcl, hKμ, hEU, hUo, hUμ, hgK, hgU, hgs, hg01⟩
  choose K U g hKE hKc hKcl hKμ hEU hUo hUμ hgK hgU hgs hg01 using hstep
  have hdiff_meas (n : ℕ) : MeasurableSet (U n \ K n) :=
    (hUo n).measurableSet.diff (hKcl n).measurableSet
  have hμ_diff (n : ℕ) : μ (U n \ K n) ≤ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
    have hsub : U n \ K n ⊆ U n \ E ∪ E \ K n := fun x hx ↦ by
      by_cases hxE : x ∈ E
      exacts [Or.inr ⟨hxE, hx.2⟩, Or.inl ⟨hx.1, hxE⟩]
    have hadd : ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) + ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
      rw [← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_mul]
    calc μ (U n \ K n) ≤ μ (U n \ E) + μ (E \ K n) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) + ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) :=
          add_le_add (hUμ n).le (hKμ n).le
      _ = ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := hadd
  have hsum_ne_top : ∑' n : ℕ, μ (U n \ K n) ≠ ∞ := by
    have hle : ∑' n : ℕ, μ (U n \ K n) ≤ ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) :=
      tsum_le_tsum hμ_diff
    have hgeom : ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) < ∞ := by
      rw [ENNReal.tsum_geometric_add_one]
      have hsub_ne : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ ≠ 0 := ne_of_gt (tsub_pos_of_lt hhalf_lt)
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by norm_num))
        (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hsub_ne))
    exact (hle.trans_lt hgeom).ne
  refine ⟨fun n x ↦ g n x, fun n ↦ (g n).continuous, hgs, fun n x ↦ hg01 n x, ?_, ?_⟩
  · filter_upwards [ae_eventually_notMem hsum_ne_top] with x hx
    refine tendsto_atTop_of_eventually_const (i₀ := ?_) ?_
    · exact (eventually_atTop.1 hx).choose
    · intro n hn
      have hnot : x ∉ U n \ K n := (eventually_atTop.1 hx).choose_spec n hn
      by_cases hxK : x ∈ K n
      · rw [hgK n hxK, Pi.one_apply, Set.indicator_of_mem (hKE n hxK)]
      · have hxU : x ∉ U n := fun hU' ↦ hnot ⟨hU', hxK⟩
        rw [hgU n hxU, Pi.zero_apply, Set.indicator_of_notMem fun hxE ↦ hxU (hEU n hxE)]
  · intro p hp1 hp_top
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hpow_pos : 0 < 1 / p.toReal := div_pos zero_lt_one (ENNReal.toReal_pos hp0 hp_top)
    have hbound (n : ℕ) :
        eLpNorm (fun x ↦ g n x - E.indicator (fun _ ↦ (1 : ℝ)) x) p μ ≤
          (((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) ^ (1 / p.toReal) := by
      have hmeas : AEStronglyMeasurable (fun x ↦ g n x - E.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
        (g n).continuous.aestronglyMeasurable.sub (aestronglyMeasurable_const.indicator hE)
      have hpt : ∀ x, ‖g n x - E.indicator (fun _ ↦ (1 : ℝ)) x‖ ≤
          ‖(U n \ K n).indicator (fun _ ↦ (1 : ℝ)) x‖ := by
        intro x
        have hg1 : |g n x - 1| ≤ 1 :=
          abs_sub_le_iff.2 ⟨by linarith [(hg01 n x).2], by linarith [(hg01 n x).1]⟩
        by_cases hxK : x ∈ K n
        · simp [hgK n hxK, hKE n hxK]
        by_cases hxU : x ∈ U n
        · rw [Set.indicator_of_mem (show x ∈ U n \ K n from ⟨hxU, hxK⟩),
            Real.norm_of_nonneg zero_le_one]
          by_cases hxE : x ∈ E
          · simpa [Set.indicator_of_mem hxE, Real.norm_eq_abs] using hg1
          · simpa [Set.indicator_of_notMem hxE, Real.norm_eq_abs,
              abs_of_nonneg (hg01 n x).1] using (hg01 n x).2
        · simp [hgU n hxU, Set.indicator_of_notMem fun hxE ↦ hxU (hEU n hxE)]
      calc eLpNorm (fun x ↦ g n x - E.indicator (fun _ ↦ (1 : ℝ)) x) p μ
          ≤ eLpNorm ((U n \ K n).indicator (fun _ ↦ (1 : ℝ))) p μ := eLpNorm_mono hmeas hpt
        _ ≤ ‖(1 : ℝ)‖ₑ * (μ (U n \ K n)) ^ (1 / p.toReal) :=
            eLpNorm_indicator_const_le (1 : ℝ) p (hdiff_meas n).nullMeasurableSet
        _ = (μ (U n \ K n)) ^ (1 / p.toReal) := by simp
        _ ≤ (((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) ^ (1 / p.toReal) :=
            ENNReal.rpow_le_rpow (hμ_diff n) hpow_pos.le
    have hbase : Tendsto (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hhalf_lt).comp (tendsto_add_atTop_nat 1)
    have hlim : Tendsto (fun n : ℕ ↦ (((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) ^ (1 / p.toReal)) atTop (𝓝 0) := by
      have hpow_lim :
          Tendsto (fun n : ℕ ↦ (((2 : ℝ≥0∞)⁻¹) ^ (n + 1)) ^ (1 / p.toReal))
            atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / p.toReal))) :=
        (ENNReal.continuous_rpow_const (y := 1 / p.toReal).tendsto 0).comp hbase
      simpa only [ENNReal.zero_rpow_of_pos hpow_pos] using hpow_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ bot_le) hbound

end IndicatorApprox

/-! ### Modulus shells and compactly supported continuous cutoffs -/

section ModShell

variable {G : Type*}

/-- The modulus shell `{g | Λ⁻¹ ≤ mod g ∧ mod g ≤ Λ}` associated with a real-valued modulus
function `mod : G → ℝ` and threshold `Λ`. -/
def modShell (mod : G → ℝ) (Λ : ℝ) : Set G :=
  {g : G | Λ⁻¹ ≤ mod g ∧ mod g ≤ Λ}

/-- Definitional unfolding lemma for `MeasureTheory.modShell`. -/
theorem modShell_def (mod : G → ℝ) (Λ : ℝ) :
    modShell mod Λ = {g : G | Λ⁻¹ ≤ mod g ∧ mod g ≤ Λ} := by
  rfl

/-- Membership characterization for `MeasureTheory.modShell`. -/
@[simp, grind =]
theorem mem_modShell_iff {mod : G → ℝ} {Λ : ℝ} {g : G} :
    g ∈ modShell mod Λ ↔ Λ⁻¹ ≤ mod g ∧ mod g ≤ Λ := by
  rfl

/-- Monotonicity of `MeasureTheory.modShell` in the threshold `Λ > 0`. -/
theorem modShell_mono {mod : G → ℝ} {Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁) (h : Λ₁ ≤ Λ₂) :
    modShell mod Λ₁ ⊆ modShell mod Λ₂ := by
  intro g hg
  rw [mem_modShell_iff] at hg ⊢
  exact ⟨(inv_anti₀ hΛ₁ h).trans hg.1, hg.2.trans h⟩

/-- The modulus shell `MeasureTheory.modShell mod Λ` is closed when `mod` is continuous. -/
theorem isClosed_modShell [TopologicalSpace G] {mod : G → ℝ} (hmod : Continuous mod) (Λ : ℝ) :
    IsClosed (modShell mod Λ) :=
  (isClosed_le continuous_const hmod).inter (isClosed_le hmod continuous_const)

/-- The modulus shell `MeasureTheory.modShell mod Λ` is Borel measurable when `mod` is
continuous. -/
theorem measurableSet_modShell [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {mod : G → ℝ} (hmod : Continuous mod) (Λ : ℝ) :
    MeasurableSet (modShell mod Λ) :=
  (isClosed_modShell hmod Λ).measurableSet

/-- If `mod : G → ℝ` is strictly positive and proper as a map into `(0, ∞)`, then every modulus
shell `MeasureTheory.modShell mod Λ` with `0 < Λ` is compact. -/
theorem isCompact_modShell [TopologicalSpace G] {mod : G → ℝ} (hpos : ∀ g, 0 < mod g)
    (hprop : IsProperMap (Set.codRestrict mod (Set.Ioi 0) hpos)) {Λ : ℝ} (hΛ : 0 < Λ) :
    IsCompact (modShell mod Λ) := by
  have hsub : Set.Icc Λ⁻¹ Λ ⊆ Set.range (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) := by
    rw [Subtype.range_coe_subtype]
    exact fun x hx ↦ (inv_pos.2 hΛ).trans_le hx.1
  have hK : IsCompact ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ⁻¹' Set.Icc Λ⁻¹ Λ) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc hsub
  have hpre :
      modShell mod Λ =
        (Set.codRestrict mod (Set.Ioi 0) hpos) ⁻¹'
          ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) ⁻¹' Set.Icc Λ⁻¹ Λ) := by
    ext g
    simp [mem_modShell_iff, Set.codRestrict]
  rw [hpre]
  exact hprop.isCompact_preimage hK

/-- For any strictly positive modulus `mod : G → ℝ`, the integer shells `modShell mod (n + 1)`
cover `G`. -/
theorem iUnion_modShell_nat {mod : G → ℝ} (hpos : ∀ g, 0 < mod g) :
    ⋃ n : ℕ, modShell mod ((n : ℝ) + 1) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, mem_modShell_iff]
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (mod g)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (mod g)⁻¹
  refine ⟨max n₁ n₂, ?_, ?_⟩
  · have hlt : (mod g)⁻¹ < ((max n₁ n₂ : ℕ) : ℝ) + 1 := by
      have hle : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
      linarith
    have hinv : (((max n₁ n₂ : ℕ) : ℝ) + 1)⁻¹ ≤ mod g := by
      rw [inv_le_comm₀ (by positivity) (hpos g)]
      exact hlt.le
    exact hinv
  · have hle : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left n₁ n₂
    linarith

/-- If `mod` is continuous, `1 ≤ Λ`, and `0 < ε`, then `modShell mod Λ` lies in the interior of
`modShell mod ((1 + ε) * Λ)`. -/
theorem modShell_subset_interior_modShell [TopologicalSpace G] {mod : G → ℝ}
    (hmod : Continuous mod) {Λ ε : ℝ} (hΛ : 1 ≤ Λ) (hε : 0 < ε) :
    modShell mod Λ ⊆ interior (modShell mod ((1 + ε) * Λ)) := by
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hlt : Λ < (1 + ε) * Λ := by nlinarith
  set U : Set G := {g : G | ((1 + ε) * Λ)⁻¹ < mod g ∧ mod g < (1 + ε) * Λ}
  have hUo : IsOpen U := (isOpen_lt continuous_const hmod).inter (isOpen_lt hmod continuous_const)
  have hsub : modShell mod Λ ⊆ U := by
    intro g hg
    rw [mem_modShell_iff] at hg
    exact ⟨(inv_strictAnti₀ hΛpos hlt).trans_le hg.1, hg.2.trans_lt hlt⟩
  have hUsub : U ⊆ modShell mod ((1 + ε) * Λ) := fun g hg ↦ ⟨hg.1.le, hg.2.le⟩
  exact hsub.trans (interior_maximal hUsub hUo)

/-- Given a continuous strictly positive modulus `mod : G → ℝ` that is proper into `(0, ∞)` on a
weakly locally compact `R₁` space, together with `1 ≤ Λ` and `0 < ε`, there exists a compactly
supported `[0, 1]`-valued continuous cutoff equal to `1` on `modShell mod Λ` and vanishing outside
`modShell mod ((1 + ε) * Λ)`. -/
theorem exists_modShell_cutoff [TopologicalSpace G] [WeaklyLocallyCompactSpace G] [R1Space G]
    {mod : G → ℝ} (hmod : Continuous mod) (hpos : ∀ g, 0 < mod g)
    (hprop : IsProperMap (Set.codRestrict mod (Set.Ioi 0) hpos))
    {Λ ε : ℝ} (hΛ : 1 ≤ Λ) (hε : 0 < ε) :
    ∃ ρ : G → ℝ,
      Continuous ρ ∧
      HasCompactSupport ρ ∧
      (∀ g, 0 ≤ ρ g ∧ ρ g ≤ 1) ∧
      Set.EqOn ρ 1 (modShell mod Λ) ∧
      (∀ g, g ∉ modShell mod ((1 + ε) * Λ) → ρ g = 0) := by
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hlt : Λ < (1 + ε) * Λ := by nlinarith
  set U : Set G := {g : G | ((1 + ε) * Λ)⁻¹ < mod g ∧ mod g < (1 + ε) * Λ}
  have hUo : IsOpen U := (isOpen_lt continuous_const hmod).inter (isOpen_lt hmod continuous_const)
  have hsub : modShell mod Λ ⊆ U := by
    intro g hg
    rw [mem_modShell_iff] at hg
    exact ⟨(inv_strictAnti₀ hΛpos hlt).trans_le hg.1, hg.2.trans_lt hlt⟩
  have hUsub : U ⊆ modShell mod ((1 + ε) * Λ) := fun g hg ↦ ⟨hg.1.le, hg.2.le⟩
  obtain ⟨ρ, hρ1, hρ0, hρs, hρ01⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_modShell hpos hprop hΛpos) hUo.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.2 hsub)
  refine ⟨ρ, ρ.continuous, hρs, fun g ↦ hρ01 g, hρ1, fun g hg ↦ ?_⟩
  exact hρ0 (fun hgU ↦ hg (hUsub hgU))

end ModShell

end MeasureTheory

end
