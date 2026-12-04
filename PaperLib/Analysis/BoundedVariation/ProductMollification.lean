module

public import PaperLib.Analysis.BoundedVariation.Weighted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.BoundedVariation.PolarDecomposition
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Test Vector Field Equivalence, Lipschitz Products, and Mollification Gradients in BV

Let `E` be a finite-dimensional real inner product space equipped with an additive Haar measure
`μ`, and let `Ω : Opens E` be an open set. This module establishes three core properties for
functions of locally bounded variation on `Ω`:

1. **Equivalence of `Lip_c(Ω, E)` and `C_c^∞(Ω, E)` test vector fields**:
   Defining `MeasureTheory.weightedTotalVariationLip μ Ω w u` as the supremum of
   `ENNReal.ofReal (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x) * u x ∂μ)` over compactly
   supported Lipschitz vector fields `φ` with `tsupport φ ⊆ Ω` and `‖φ x‖ₑ ≤ w x`, we prove
   that for any positive lower semicontinuous weight `w : E → ℝ≥0∞` and
   `LocallyIntegrableOn u Ω μ`, this coincides with the supremum over smooth test vector fields
   `φ ∈ 𝓓(Ω, E)` satisfying `‖φ x‖ₑ ≤ w x`
   (`MeasureTheory.weightedTotalVariationLip_eq_iSup_testFunction`). Specializing to `w = 1`
   identifies `TauCeti.totalVariationOn μ Ω u` with `weightedTotalVariationLip μ Ω 1 u`
   (`MeasureTheory.totalVariationOn_eq_iSup_lipschitzWith`), and extends the polar decomposition
   integration-by-parts formula to `Lip_c(Ω, E)` test vector fields
   (`MeasureTheory.integral_trace_fderiv_mul_eq_neg_integral_inner_polarDensity_lipschitzWith`).

2. **Product with a compactly supported Lipschitz function (Ambrosio–Fusco–Pallara
   Proposition 3.2(i))**:
   If `u` is locally integrable on `Ω` with locally finite variation and `ψ : E → ℝ` is
   `K`-Lipschitz with compact support inside `Ω`, then `ψ * u` belongs to `TauCeti.MemBV μ ⊤`,
   satisfies the exact distributional pairing identity
   `MeasureTheory.integral_divergenceCLM_mul_lipschitzWith_mul_eq`, and obeys
   `TauCeti.totalVariationOn μ ⊤ (fun x ↦ ψ x * u x) ≤ ∫⁻ x : Ω, ‖ψ x‖ₑ ∂|Du| +
   ∫⁻ x in Ω, ‖fderiv ℝ ψ x‖ₑ * ‖u x‖ₑ ∂μ < ∞`
   (`MeasureTheory.totalVariationOn_top_lipschitzWith_mul_le`,
   `MeasureTheory.totalVariationOn_top_lipschitzWith_mul_lt_top`).

3. **Gradient of a mollification (Ambrosio–Fusco–Pallara Proposition 3.2(ii))**:
   For `ρ ∈ C_c^∞(E)` and `u` locally BV on `Ω`, at every `x` with `x - tsupport ρ ⊆ Ω`, the
   convolution `ρ ⋆ ((Ω : Set E).indicator u)` is differentiable at `x` with
   `lineDeriv ℝ (ρ ⋆ ((Ω : Set E).indicator u)) x v = ∫ y : Ω, ρ (x - y) * ⟪v, σ_u y⟫ d|Du|(y)`
   and `∇ (ρ ⋆ ((Ω : Set E).indicator u)) x = ∫ y : Ω, ρ (x - y) • σ_u y d|Du|(y)`. For a
   compactly supported cutoff `ψ ∈ C_c^∞(Ω)` (or `Lip_c(Ω)`), the full-space product `ψ * u`
   satisfies the Leibniz-mollification identity and the pointwise gradient bound
   `‖∇ (ρ ⋆ (ψ * u)) x‖ₑ ≤ ∫⁻ y : Ω, ‖ρ (x - y)‖ₑ * ‖ψ y‖ₑ d|Du| +
   ∫⁻ y, ‖ρ (x - y)‖ₑ * ‖fderiv ℝ ψ y‖ₑ * ‖u y‖ₑ ∂μ`
   (`MeasureTheory.norm_gradient_convolution_contDiff_mul_le`).

## Main declarations

* `MeasureTheory.weightedTotalVariationLip`, `MeasureTheory.weightedTotalVariationLip_def`,
  `MeasureTheory.le_weightedTotalVariationLip`, `MeasureTheory.weightedTotalVariationLip_le_iff`.
* `MeasureTheory.weightedTotalVariationLip_eq_iSup_testFunction`,
  `MeasureTheory.weightedTotalVariationLip_const_one`,
  `MeasureTheory.totalVariationOn_eq_iSup_lipschitzWith`,
  `MeasureTheory.weightedTotalVariationLip_ofReal_eq_weightedTotalVariationOn`.
* `MeasureTheory.integral_trace_fderiv_mul_eq_neg_integral_inner_polarDensity_lipschitzWith`.
* `MeasureTheory.integral_divergenceCLM_mul_lipschitzWith_mul_eq`,
  `MeasureTheory.totalVariationOn_top_lipschitzWith_mul_le`,
  `MeasureTheory.totalVariationOn_top_lipschitzWith_mul_lt_top`,
  `MeasureTheory.memBV_top_lipschitzWith_mul`.
* `MeasureTheory.hasFDerivAt_convolution_indicator`,
  `MeasureTheory.fderiv_convolution_indicator_apply`,
  `MeasureTheory.lineDeriv_convolution_indicator_eq`,
  `MeasureTheory.gradient_convolution_indicator_eq`,
  `MeasureTheory.norm_gradient_convolution_indicator_le`.
* `MeasureTheory.fderiv_convolution_lipschitzWith_mul_apply`,
  `MeasureTheory.fderiv_convolution_contDiff_mul_apply`,
  `MeasureTheory.lineDeriv_convolution_contDiff_mul_eq`,
  `MeasureTheory.norm_gradient_convolution_lipschitzWith_mul_le`,
  `MeasureTheory.norm_gradient_convolution_contDiff_mul_le`.
* `MeasureTheory.totalVariationOn_top_trapezoid_mul_one_witness`.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace TestFunction ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution Distributions Gradient RealInnerProductSpace
open scoped Topology

/-! ### 1. Equivalence of `Lip_c` and `C_c^∞` test vector fields -/

section LipDefinition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The **weighted total variation** of `u : E → ℝ` on an open set `Ω` with extended-valued
weight `w : E → ℝ≥0∞` tested against compactly supported Lipschitz vector fields `φ : E → E`
supported inside `Ω` and satisfying `‖φ x‖ₑ ≤ w x` everywhere. -/
def weightedTotalVariationLip (μ : Measure E) (Ω : Opens E) (w : E → ℝ≥0∞)
    (u : E → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : E → E)
    (_ : (∃ K : ℝ≥0, LipschitzWith K φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      ∀ x, ‖φ x‖ₑ ≤ w x),
    ENNReal.ofReal (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ)

/-- The defining supremum of `MeasureTheory.weightedTotalVariationLip`. -/
theorem weightedTotalVariationLip_def (μ : Measure E) (Ω : Opens E) (w : E → ℝ≥0∞)
    (u : E → ℝ) :
    weightedTotalVariationLip μ Ω w u =
      ⨆ (φ : E → E)
        (_ : (∃ K : ℝ≥0, LipschitzWith K φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
          ∀ x, ‖φ x‖ₑ ≤ w x),
        ENNReal.ofReal (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ) :=
  (rfl)

/-- An admissible compactly supported Lipschitz test vector field bounds
`MeasureTheory.weightedTotalVariationLip` from below. -/
theorem le_weightedTotalVariationLip {μ : Measure E} {Ω : Opens E} {w : E → ℝ≥0∞} {u : E → ℝ}
    {φ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hc : HasCompactSupport φ)
    (hΩ : tsupport φ ⊆ Ω) (hw : ∀ x, ‖φ x‖ₑ ≤ w x) :
    ENNReal.ofReal (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ) ≤
      weightedTotalVariationLip μ Ω w u :=
  le_iSup₂ (f := fun (φ : E → E)
    (_ : (∃ K : ℝ≥0, LipschitzWith K φ) ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
      ∀ x, ‖φ x‖ₑ ≤ w x) ↦
    ENNReal.ofReal (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ))
    φ ⟨⟨K, hφ⟩, hc, hΩ, hw⟩

/-- Upper bounds on `MeasureTheory.weightedTotalVariationLip` are tested on compactly supported
Lipschitz vector fields bounded pointwise in extended norm by `w`. -/
theorem weightedTotalVariationLip_le_iff {μ : Measure E} {Ω : Opens E} {w : E → ℝ≥0∞}
    {u : E → ℝ} {c : ℝ≥0∞} :
    weightedTotalVariationLip μ Ω w u ≤ c ↔
      ∀ (φ : E → E) (K : ℝ≥0), LipschitzWith K φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∀ x, ‖φ x‖ₑ ≤ w x) →
        ENNReal.ofReal (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ) ≤ c := by
  refine iSup₂_le_iff.trans ⟨fun h φ K hK hc hΩ hw ↦ h φ ⟨⟨K, hK⟩, hc, hΩ, hw⟩, ?_⟩
  rintro h φ ⟨⟨K, hK⟩, hc, hΩ, hw⟩
  exact h φ K hK hc hΩ hw

/-- The Lipschitz-test weighted total variation of the zero function vanishes. -/
@[simp]
theorem weightedTotalVariationLip_zero (μ : Measure E) (Ω : Opens E) (w : E → ℝ≥0∞) :
    weightedTotalVariationLip μ Ω w 0 = 0 := by
  simp [weightedTotalVariationLip_def]

/-- Negating `u` leaves `MeasureTheory.weightedTotalVariationLip` unchanged. -/
@[simp]
theorem weightedTotalVariationLip_neg (μ : Measure E) (Ω : Opens E) (w : E → ℝ≥0∞)
    (u : E → ℝ) :
    weightedTotalVariationLip μ Ω w (-u) = weightedTotalVariationLip μ Ω w u := by
  have hts : ∀ ψ : E → E, tsupport (-ψ) = tsupport ψ := fun ψ ↦ by simp [tsupport]
  have hle : ∀ v : E → ℝ,
      weightedTotalVariationLip μ Ω w (-v) ≤ weightedTotalVariationLip μ Ω w v :=
    fun v ↦ weightedTotalVariationLip_le_iff.mpr fun φ K hK hc hΩ hw ↦ by
      have hneg :
          ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * (-v) x ∂μ =
            ∫ x, LinearMap.trace ℝ E (fderiv ℝ (-φ) x : E →ₗ[ℝ] E) * v x ∂μ := by
        simp [fderiv_neg]
      rw [hneg]
      exact le_weightedTotalVariationLip hK.neg hc.neg (by rwa [hts])
        fun x ↦ by simpa using hw x
  exact le_antisymm (hle u) (by simpa using hle (-u))

/-- Monotonicity of `MeasureTheory.weightedTotalVariationLip` in the weight. -/
theorem weightedTotalVariationLip_mono_weight {μ : Measure E} {Ω : Opens E}
    {w₁ w₂ : E → ℝ≥0∞} {u : E → ℝ} (hw : ∀ x, w₁ x ≤ w₂ x) :
    weightedTotalVariationLip μ Ω w₁ u ≤ weightedTotalVariationLip μ Ω w₂ u :=
  weightedTotalVariationLip_le_iff.mpr fun _ _ hK hc hΩ hφw ↦
    le_weightedTotalVariationLip hK hc hΩ fun x ↦ (hφw x).trans (hw x)

/-- Monotonicity of `MeasureTheory.weightedTotalVariationLip` in the open domain. -/
theorem weightedTotalVariationLip_mono_opens {μ : Measure E} {Ω' Ω : Opens E}
    {w : E → ℝ≥0∞} {u : E → ℝ} (h : Ω' ≤ Ω) :
    weightedTotalVariationLip μ Ω' w u ≤ weightedTotalVariationLip μ Ω w u :=
  weightedTotalVariationLip_le_iff.mpr fun _ _ hK hc hΩ' hw ↦
    le_weightedTotalVariationLip hK hc (hΩ'.trans h) hw

/-- Locality: `MeasureTheory.weightedTotalVariationLip` depends on `u` only `μ.restrict Ω`-a.e. -/
theorem weightedTotalVariationLip_congr_ae {μ : Measure E} {Ω : Opens E} {w : E → ℝ≥0∞}
    {u v : E → ℝ} (h : u =ᵐ[μ.restrict Ω] v) :
    weightedTotalVariationLip μ Ω w u = weightedTotalVariationLip μ Ω w v := by
  simp_rw [weightedTotalVariationLip_def]
  refine iSup_congr fun φ ↦ iSup_congr fun hφ ↦ congrArg ENNReal.ofReal ?_
  have hΩ (g : E → ℝ) :
      ∫ x in (Ω : Set E),
          LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * g x ∂μ =
        ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * g x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hnt : x ∉ tsupport φ := fun hm ↦ hx (hφ.2.2.1 hm)
      simp [fderiv_of_notMem_tsupport ℝ hnt]
  rw [← hΩ u, ← hΩ v]
  exact integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

end LipDefinition

section LipTestComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Every smooth test vector field `φ ∈ 𝓓(Ω, E)` bounded pointwise by `w` is an admissible
Lipschitz competitor. -/
theorem iSup_testFunction_le_weightedTotalVariationLip (μ : Measure E) (Ω : Opens E)
    (w : E → ℝ≥0∞) (u : E → ℝ) :
    (⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ₑ ≤ w x),
        ENNReal.ofReal (∫ x, TestFunction.divergenceCLM φ x * u x ∂μ)) ≤
      weightedTotalVariationLip μ Ω w u := by
  refine iSup₂_le fun φ hφ ↦ ?_
  obtain ⟨K, hK⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  simpa only [TestFunction.divergenceCLM_apply] using
    le_weightedTotalVariationLip (μ := μ) (Ω := Ω) (w := w) (u := u)
      hK φ.hasCompactSupport φ.tsupport_subset hφ

/-- Unconditionally, `TauCeti.totalVariationOn μ Ω u ≤ weightedTotalVariationLip μ Ω 1 u`. -/
theorem totalVariationOn_le_weightedTotalVariationLip_one (μ : Measure E) (Ω : Opens E)
    (u : E → ℝ) :
    TauCeti.totalVariationOn μ Ω u ≤ weightedTotalVariationLip μ Ω 1 u := by
  rw [TauCeti.totalVariationOn_def]
  refine (iSup₂_le fun φ hφ ↦ le_iSup₂_of_le φ (fun x ↦ ?_) le_rfl).trans
    (iSup_testFunction_le_weightedTotalVariationLip μ Ω 1 u)
  rw [Pi.one_apply, ← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (hφ x)

end LipTestComparison

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A continuous compactly supported function is globally bounded in norm by a nonnegative
constant. -/
private theorem exists_norm_le_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hc : HasCompactSupport f) (hcont : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM x hx).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Integrability of `g * u` on `E` when `u` is integrable on compact `K₀` and `g` is bounded,
measurable, and vanishes outside `K₀`. -/
private theorem integrable_mul_of_support_subset_compact {μ : Measure E} {K₀ : Set E}
    (hK₀ : IsCompact K₀) {u : E → ℝ} (hu : IntegrableOn u K₀ μ) {g : E → ℝ}
    (hgm : AEStronglyMeasurable g μ) (hg_supp : ∀ x ∉ K₀, g x = 0) {M : ℝ}
    (hgM : ∀ x, ‖g x‖ ≤ M) :
    Integrable (fun x ↦ g x * u x) μ := by
  have hind : K₀.indicator (fun x ↦ g x * u x) = fun x ↦ g x * u x := by
    ext x
    by_cases hx : x ∈ K₀
    · simp [hx]
    · simp [hx, hg_supp x hx]
  have hOn : IntegrableOn (fun x ↦ g x * u x) K₀ μ := by
    refine Integrable.mono' (hu.norm.const_mul M)
      (hgm.restrict.mul hu.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _)
  simpa only [hind] using hOn.integrable_indicator hK₀.measurableSet

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A positive lower semicontinuous `ℝ≥0∞`-valued function attains a positive `ℝ≥0` lower bound
on every compact set. -/
private theorem exists_nnreal_pos_le_of_isCompact_of_lowerSemicontinuous {w : E → ℝ≥0∞}
    (hw : LowerSemicontinuous w) (hwpos : ∀ x, 0 < w x) {K : Set E} (hK : IsCompact K) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ x ∈ K, (c : ℝ≥0∞) ≤ w x := by
  let U : ℕ → Set E := fun n ↦ {x | ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) < w x}
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ hw.isOpen_preimage _
  have hcov : K ⊆ ⋃ n, U n := fun x _ ↦ by
    obtain ⟨t, ht0, htw⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hwpos x)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp ht0))
    refine mem_iUnion.mpr ⟨n, lt_trans ?_ htw⟩
    have hn' : ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) < (t : ℝ) := by
      simpa [one_div] using hn
    exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hn')
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUo hcov
  refine ⟨(((s.sup id) + 1 : ℕ) : ℝ≥0)⁻¹, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨n, hns, hnx⟩ := mem_iUnion₂.1 (hs hx)
  have hns' : n ≤ s.sup id := Finset.le_sup (f := id) hns
  have hle : ((((s.sup id + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_le_coe]
    gcongr
  have hnx' : ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) < w x := by
    simpa [U] using hnx
  exact hle.trans hnx'.le

/-- Compact support of a normalized bump convolution lies inside `cthickening r₀ (tsupport f)`
whenever `ρ.rOut ≤ r₀`. -/
private theorem tsupport_normed_convolution_subset_cthickening {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] (ρ : ContDiffBump (0 : E)) {f : E → F}
    {r₀ : ℝ} (hρ : ρ.rOut ≤ r₀) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f) ⊆ cthickening r₀ (tsupport f) := by
  refine (ContDiffBump.tsupport_normed_convolution_subset ρ).trans ?_
  intro z hz
  obtain ⟨t, ht, y, hy, rfl⟩ := Set.mem_add.1 hz
  rw [mem_closedBall_zero_iff] at ht
  refine mem_cthickening_of_dist_le (t + y) y r₀ (tsupport f) hy ?_
  simpa [dist_eq_norm] using ht.trans hρ

/-- Mollifying a compactly supported `K`-Lipschitz vector field `φ` with `tsupport φ ⊆ K₀` by a
bump `ρ` of radius `≤ r₀` yields a test field `Φ ∈ 𝓓(Ω, E)` approximating `φ`, with divergence
equal to `ρ.normed μ ⋆ tr (fderiv ℝ φ)`. -/
private theorem exists_testFunction_convolution_lipschitz {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {φ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hc : HasCompactSupport φ)
    {r₀ : ℝ} (hK₀Ω : cthickening r₀ (tsupport φ) ⊆ Ω)
    (ρ : ContDiffBump (0 : E)) (hρ : ρ.rOut ≤ r₀) :
    ∃ Φ : 𝓓(Ω, E),
      (Φ : E → E) = ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ ∧
      tsupport (Φ : E → E) ⊆ cthickening r₀ (tsupport φ) ∧
      (∀ x, ‖Φ x‖ ≤ ‖φ x‖ + (K : ℝ) * ρ.rOut) ∧
      (∀ x, TestFunction.divergenceCLM Φ x =
        (ρ.normed μ ⋆[lsmul ℝ ℝ, μ]
          fun y ↦ LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E)) x) := by
  set g := ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ
  have hgs : tsupport g ⊆ cthickening r₀ (tsupport φ) :=
    tsupport_normed_convolution_subset_cthickening ρ hρ
  have hKc : IsCompact (cthickening r₀ (tsupport φ)) := hc.isCompact.cthickening
  let Φ : 𝓓(Ω, E) :=
    ⟨g, ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
        hφ.continuous.locallyIntegrable,
      hKc.of_isClosed_subset (isClosed_tsupport _) hgs, hgs.trans hK₀Ω⟩
  refine ⟨Φ, rfl, hgs, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hdist : dist (g x) (φ x) ≤ (K : ℝ) * ρ.rOut :=
      ρ.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable fun y hy ↦
        (hφ.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le K.coe_nonneg)
    rw [dist_eq_norm] at hdist
    have hΦx : Φ x = g x := rfl
    calc ‖Φ x‖ = ‖(g x - φ x) + φ x‖ := by rw [hΦx, sub_add_cancel]
      _ ≤ ‖g x - φ x‖ + ‖φ x‖ := norm_add_le _ _
      _ ≤ ‖φ x‖ + (K : ℝ) * ρ.rOut := by linarith
  · have hweak : TauCeti.HasWeakFDerivOn μ ⊤ φ (fderiv ℝ φ) :=
      hφ.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
    have hU : LocallyIntegrable (fderiv ℝ φ) μ :=
      locallyIntegrableOn_univ.1 hweak.locallyIntegrableOn_deriv
    have hfd : fderiv ℝ (Φ : E → E) x = (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ φ) x := by
      change fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] φ) x = _
      rw [← convolution_flip]
      rw [hweak.fderiv_convolution_right hφ.continuous.locallyIntegrable hU
        (ρ.normed μ) ρ.contDiff_normed ρ.hasCompactSupport_normed x fun _ _ ↦ trivial,
        convolution_flip]
    rw [TestFunction.divergenceCLM_apply, hfd, convolution_def, convolution_def]
    have hInt := ((ρ.hasCompactSupport_normed (μ := μ)).convolutionExists_left (lsmul ℝ ℝ)
      ρ.continuous_normed hU x).integrable
    rw [← TauCeti.traceCLM_apply (∫ t, lsmul ℝ ℝ (ρ.normed μ t) (fderiv ℝ φ (x - t)) ∂μ),
      ← (TauCeti.traceCLM ℝ E).integral_comp_comm hInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [TauCeti.traceCLM_apply]

/-- Sequence of smooth mollifications of a `Lip_c` vector field `φ` converging in `L¹`-pairing
against `u` and uniformly to `φ`. -/
private theorem exists_seq_testFunction_convolution_lipschitz {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    {φ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hc : HasCompactSupport φ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hK₀Ω : cthickening r₀ (tsupport φ) ⊆ Ω) :
    let ρ := ContDiffBump.shrinking (c := (0 : E)) hr₀
    ∃ Φ : ℕ → 𝓓(Ω, E),
      (∀ n, (Φ n : E → E) = (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] φ) ∧
      (∀ n, tsupport (Φ n : E → E) ⊆ cthickening r₀ (tsupport φ)) ∧
      (∀ n x, ‖Φ n x‖ ≤ ‖φ x‖ + (K : ℝ) * (ρ n).rOut) ∧
      Tendsto (fun n ↦ ∫ x, TestFunction.divergenceCLM (Φ n) x * u x ∂μ) atTop
        (𝓝 (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ)) := by
  classical
  intro ρ
  have hrn : ∀ n : ℕ, (ρ n).rOut ≤ r₀ := fun n ↦ by
    simpa [ρ] using div_le_self hr₀.le (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ n + 1)
  choose Φ hΦcoe hΦsupp hΦnorm hΦdiv using fun n ↦
    exists_testFunction_convolution_lipschitz (μ := μ) hφ hc hK₀Ω (ρ n) (hrn n)
  refine ⟨Φ, hΦcoe, hΦsupp, hΦnorm, ?_⟩
  set K₀ := cthickening r₀ (tsupport φ)
  have hK₀ : IsCompact K₀ := hc.isCompact.cthickening
  have huK₀ : IntegrableOn u K₀ μ := hu.integrableOn_compact_subset hK₀Ω hK₀
  set d : E → ℝ := fun y ↦ TauCeti.traceCLM ℝ E (fderiv ℝ φ y)
  have hd_eq : ∀ y, d y = LinearMap.trace ℝ E (fderiv ℝ φ y : E →ₗ[ℝ] E) := fun y ↦ by
    simp [d, TauCeti.traceCLM_apply]
  have hd_meas : AEStronglyMeasurable d μ :=
    (TauCeti.traceCLM ℝ E).continuous.comp_aestronglyMeasurable
      (measurable_fderiv ℝ φ).aestronglyMeasurable
  have hd_bound : ∀ y, ‖d y‖ ≤ ‖TauCeti.traceCLM ℝ E‖ * K := fun y ↦
    ((TauCeti.traceCLM ℝ E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hφ) (norm_nonneg _))
  have hd_int : LocallyIntegrable d μ :=
    (memLp_top_of_bound hd_meas (‖TauCeti.traceCLM ℝ E‖ * K)
      (Filter.Eventually.of_forall hd_bound)).locallyIntegrable le_top
  have hae : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ TestFunction.divergenceCLM (Φ n) x) atTop (𝓝 (d x)) := by
    have hρ0 : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
      ContDiffBump.tendsto_rOut_shrinking hr₀
    have hρrat : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn :=
      Filter.Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hr₀ n).le
    filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      hρ0 hρrat hd_int] with x hx
    simpa only [hΦdiv, ← hd_eq] using hx
  have hdom : Integrable
      (fun x ↦ K₀.indicator (fun y ↦ (‖TauCeti.traceCLM ℝ E‖ * K) * ‖u y‖) x) μ :=
    IntegrableOn.integrable_indicator (huK₀.norm.const_mul _) hK₀.measurableSet
  have hdiv_supp : ∀ n, ∀ x ∉ K₀, TestFunction.divergenceCLM (Φ n) x = 0 := fun n x hx ↦ by
    have hnt : x ∉ tsupport (Φ n : E → E) := fun hm ↦ hx (hΦsupp n hm)
    simp [TestFunction.divergenceCLM_apply, fderiv_of_notMem_tsupport ℝ hnt]
  have hdiv_bound : ∀ n x, ‖TestFunction.divergenceCLM (Φ n) x‖ ≤ ‖TauCeti.traceCLM ℝ E‖ * K :=
    fun n x ↦ by
      rw [hΦdiv n]
      simp_rw [← hd_eq]
      exact (ρ n).norm_normed_convolution_le hd_bound x
  have hlim : Tendsto (fun n ↦ ∫ x, TestFunction.divergenceCLM (Φ n) x * u x ∂μ) atTop
      (𝓝 (∫ x, d x * u x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
    · refine (integrable_mul_of_support_subset_compact hK₀ huK₀
        (TestFunction.divergenceCLM (Φ n)).continuous.aestronglyMeasurable
        (fun x hx ↦ hdiv_supp n x hx) (hdiv_bound n)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ K₀
      · rw [indicator_of_mem hx, norm_mul]
        exact mul_le_mul_of_nonneg_right (hdiv_bound n x) (norm_nonneg _)
      · simp [hx, hdiv_supp n x hx]
    · filter_upwards [hae] with x hx
      exact hx.mul_const (u x)
  simpa only [hd_eq] using hlim

end Helpers

section EquivalenceAndIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {w : E → ℝ≥0∞} {u : E → ℝ}

/-- **Equivalence of `Lip_c(Ω, E)` and `C_c^∞(Ω, E)` test vector fields.** For any lower
semicontinuous everywhere-positive weight `w : E → ℝ≥0∞` and any `u` locally integrable on `Ω`,
the weighted total variation tested against `Lip_c(Ω, E)` vector fields coincides with the
supremum over smooth test vector fields `φ ∈ 𝓓(Ω, E)` bounded pointwise by `w`. -/
theorem weightedTotalVariationLip_eq_iSup_testFunction (hw : LowerSemicontinuous w)
    (hwpos : ∀ x, 0 < w x) (hu : LocallyIntegrableOn u Ω μ) :
    weightedTotalVariationLip μ Ω w u =
      ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, ‖φ x‖ₑ ≤ w x),
        ENNReal.ofReal (∫ x, TestFunction.divergenceCLM φ x * u x ∂μ) := by
  refine le_antisymm ?_ (iSup_testFunction_le_weightedTotalVariationLip μ Ω w u)
  refine weightedTotalVariationLip_le_iff.mpr fun φ K hK hc hΩ hφw ↦ ?_
  obtain ⟨r₀, hr₀, hK₀Ω⟩ := hc.isCompact.exists_cthickening_subset_open Ω.isOpen hΩ
  set K₀ := cthickening r₀ (tsupport φ)
  have hK₀ : IsCompact K₀ := hc.isCompact.cthickening
  obtain ⟨c, hcpos, hcw⟩ := exists_nnreal_pos_le_of_isCompact_of_lowerSemicontinuous hw hwpos hK₀
  obtain ⟨Φ, _, hΦsupp, hΦnorm, hlim⟩ :=
    exists_seq_testFunction_convolution_lipschitz hu hK hc hr₀ hK₀Ω
  set RHS := ⨆ (ψ : 𝓓(Ω, E)) (_ : ∀ x, ‖ψ x‖ₑ ≤ w x),
    ENNReal.ofReal (∫ x, TestFunction.divergenceCLM ψ x * u x ∂μ)
  have hδ_bound : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ENNReal.ofReal ((1 - δ) *
        ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ) ≤ RHS := by
    intro δ hδ0 hδ1
    have hρ0 := ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) hr₀
    have hδc : 0 < δ * (c : ℝ) := mul_pos hδ0 hcpos
    have hev : ∀ᶠ n in atTop,
        (K : ℝ) * (ContDiffBump.shrinking (c := (0 : E)) hr₀ n).rOut ≤ δ * (c : ℝ) := by
      have hmul : Tendsto
          (fun n ↦ (K : ℝ) * (ContDiffBump.shrinking (c := (0 : E)) hr₀ n).rOut)
          atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hρ0
      exact hmul.eventually (ge_mem_nhds hδc)
    have hle : ∀ᶠ n in atTop,
        ENNReal.ofReal ((1 - δ) * ∫ x, TestFunction.divergenceCLM (Φ n) x * u x ∂μ) ≤ RHS := by
      filter_upwards [hev] with n hn
      let ψ : 𝓓(Ω, E) := (1 - δ) • Φ n
      have hψw : ∀ x, ‖ψ x‖ₑ ≤ w x := fun x ↦ by
        by_cases hx : x ∈ K₀
        · have hnorm_x : ‖ψ x‖ ≤ (1 - δ) * (‖φ x‖ + δ * (c : ℝ)) := by
            have h1 : ‖ψ x‖ = (1 - δ) * ‖Φ n x‖ := by
              simp [ψ, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδ1.le)]
            rw [h1]
            exact mul_le_mul_of_nonneg_left ((hΦnorm n x).trans (by linarith))
              (sub_nonneg.mpr hδ1.le)
          calc ‖ψ x‖ₑ = ENNReal.ofReal ‖ψ x‖ := (ofReal_norm (ψ x)).symm
            _ ≤ ENNReal.ofReal ((1 - δ) * (‖φ x‖ + δ * (c : ℝ))) :=
                ENNReal.ofReal_le_ofReal hnorm_x
            _ = ENNReal.ofReal (1 - δ) * (‖φ x‖ₑ + ENNReal.ofReal δ * (c : ℝ≥0∞)) := by
                rw [ENNReal.ofReal_mul (sub_nonneg.mpr hδ1.le),
                  ENNReal.ofReal_add (norm_nonneg _) hδc.le,
                  ENNReal.ofReal_mul hδ0.le, ofReal_norm, ENNReal.ofReal_coe_nnreal]
            _ ≤ ENNReal.ofReal (1 - δ) * (w x + ENNReal.ofReal δ * w x) := by
                gcongr; exacts [hφw x, hcw x hx]
            _ = (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 + δ)) * w x := by
                rw [ENNReal.ofReal_add zero_le_one hδ0.le, ENNReal.ofReal_one, ← one_mul (w x)]
                ring
            _ ≤ 1 * w x := by
                rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1.le)]
                gcongr
                rw [ENNReal.ofReal_le_one]
                nlinarith [sq_nonneg δ]
            _ = w x := one_mul _
        · have h0 : Φ n x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΦsupp n hm)
          simp [ψ, h0]
      have hdiv_smul :
          (1 - δ) * ∫ x, TestFunction.divergenceCLM (Φ n) x * u x ∂μ =
            ∫ x, TestFunction.divergenceCLM ψ x * u x ∂μ := by
        rw [← integral_const_mul]; congr 1 with x; simp [ψ, map_smul, smul_eq_mul, mul_assoc]
      rw [hdiv_smul]
      exact le_iSup₂ (f := fun (ψ : 𝓓(Ω, E)) (_ : ∀ x, ‖ψ x‖ₑ ≤ w x) ↦
        ENNReal.ofReal (∫ x, TestFunction.divergenceCLM ψ x * u x ∂μ)) ψ hψw
    exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul hlim))
      hle
  have hseq : ∀ k : ℕ, ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) *
      ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ) ≤ RHS :=
    fun k ↦ hδ_bound (1 / ((k : ℝ) + 2)) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 - 1 / ((k : ℝ) + 2)) *
      ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ)) atTop
      (𝓝 (ENNReal.ofReal (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul tendsto_const_nhds
  exact le_of_tendsto htend (Filter.Eventually.of_forall hseq)

/-- For `u` locally integrable on `Ω`, testing against `Lip_c(Ω, E)` vector fields with `‖φ‖ₑ ≤ 1`
recovers `TauCeti.totalVariationOn μ Ω u`. -/
theorem weightedTotalVariationLip_const_one (hu : LocallyIntegrableOn u Ω μ) :
    weightedTotalVariationLip μ Ω 1 u = TauCeti.totalVariationOn μ Ω u := by
  have hlsc : LowerSemicontinuous (1 : E → ℝ≥0∞) := lowerSemicontinuous_const
  rw [weightedTotalVariationLip_eq_iSup_testFunction hlsc
    (fun _ ↦ zero_lt_one) hu, TauCeti.totalVariationOn_def]
  refine iSup_congr fun φ ↦ ?_
  have hiff : (∀ x, ‖φ x‖ₑ ≤ (1 : E → ℝ≥0∞) x) ↔ ∀ x, ‖φ x‖ ≤ 1 := by
    refine forall_congr' fun x ↦ ?_
    rw [Pi.one_apply, ← ofReal_norm, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one]
  exact iSup_congr_Prop hiff fun _ ↦ rfl

/-- Characterization of `TauCeti.totalVariationOn μ Ω u` by compactly supported Lipschitz test
vector fields. -/
theorem totalVariationOn_eq_iSup_lipschitzWith (hu : LocallyIntegrableOn u Ω μ) :
    TauCeti.totalVariationOn μ Ω u = weightedTotalVariationLip μ Ω 1 u :=
  (weightedTotalVariationLip_const_one hu).symm

/-- Comparison with `TauCeti.weightedTotalVariationOn` from
`PaperLib.Analysis.BoundedVariation.Weighted`: for a positive lower semicontinuous weight
`f : E → ℝ` and `LocallyIntegrableOn u Ω μ`, the `Lip_c` weighted total variation for weight
`x ↦ ENNReal.ofReal (f x)` equals `TauCeti.weightedTotalVariationOn μ Ω f u`. -/
theorem weightedTotalVariationLip_ofReal_eq_weightedTotalVariationOn {f : E → ℝ}
    (hf : LowerSemicontinuous f) (hfpos : ∀ x, 0 < f x) (hu : LocallyIntegrableOn u Ω μ) :
    weightedTotalVariationLip μ Ω (fun x ↦ ENNReal.ofReal (f x)) u =
      TauCeti.weightedTotalVariationOn μ Ω f u := by
  have hwlsc : LowerSemicontinuous (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    by_cases hc : c = ⊤
    · subst hc; simp
    · have hpre : (fun x ↦ ENNReal.ofReal (f x)) ⁻¹' Ioi c =
          f ⁻¹' Ioi c.toReal := by
        ext x
        simp only [mem_preimage, mem_Ioi]
        constructor
        · intro hlt
          exact ENNReal.toReal_lt_of_lt_ofReal hlt
        · intro hlt
          calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc).symm
            _ < ENNReal.ofReal (f x) := (ENNReal.ofReal_lt_ofReal_iff (hfpos x)).mpr hlt
      rw [hpre]
      exact hf.isOpen_preimage c.toReal
  have hwpos : ∀ x, 0 < ENNReal.ofReal (f x) := fun x ↦ ENNReal.ofReal_pos.mpr (hfpos x)
  rw [weightedTotalVariationLip_eq_iSup_testFunction hwlsc hwpos hu,
    TauCeti.weightedTotalVariationOn_def]
  refine iSup_congr fun φ ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  refine forall_congr' fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (hfpos x).le]

/-- **Integration by parts against `Lip_c(Ω, E)` test vector fields.** For `u` locally integrable
on `Ω` with locally finite variation, the polar decomposition `Du = σ_u |Du|` represents the
distributional derivative against every compactly supported Lipschitz vector field `φ` with
`tsupport φ ⊆ Ω`. -/
theorem integral_trace_fderiv_mul_eq_neg_integral_inner_polarDensity_lipschitzWith
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    {φ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ) (hc : HasCompactSupport φ)
    (hΩ : tsupport φ ⊆ Ω) :
    ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) * u x ∂μ =
      -∫ x : Ω, ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫ ∂TauCeti.variationMeasure μ Ω u := by
  have hfin' : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞) :=
    fun K hK hKΩ ↦ let ⟨U, _, hKU, hUfin⟩ := hfin K hK hKΩ; ⟨U, hKU, hUfin⟩
  obtain ⟨r₀, hr₀, hK₀Ω⟩ := hc.isCompact.exists_cthickening_subset_open Ω.isOpen hΩ
  set K₀ := cthickening r₀ (tsupport φ)
  have hK₀ : IsCompact K₀ := hc.isCompact.cthickening
  obtain ⟨Φ, hΦcoe, hΦsupp, _, hlimL⟩ :=
    exists_seq_testFunction_convolution_lipschitz hu hφ hc hr₀ hK₀Ω
  have hpair (n : ℕ) :
      ∫ x, TestFunction.divergenceCLM (Φ n) x * u x ∂μ =
        -∫ x : Ω, ⟪Φ n x, TauCeti.polarDensity μ Ω u x⟫ ∂TauCeti.variationMeasure μ Ω u :=
    TauCeti.integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin' (Φ n)
  have hunif : TendstoUniformly (fun n ↦ (Φ n : E → E)) φ atTop := by
    have hEq : (fun n ↦ (Φ n : E → E)) =
        fun n ↦ (ContDiffBump.shrinking (c := (0 : E)) hr₀ n).normed μ ⋆[lsmul ℝ ℝ, μ] φ :=
      funext hΦcoe
    rw [hEq]
    exact ContDiffBump.tendstoUniformly_normed_convolution (μ := μ)
      (ContDiffBump.tendsto_rOut_shrinking hr₀) hφ.uniformContinuous
  have hlimR : Tendsto
      (fun n ↦ -∫ x : Ω, ⟪Φ n x, TauCeti.polarDensity μ Ω u x⟫ ∂TauCeti.variationMeasure μ Ω u)
      atTop
      (𝓝 (-∫ x : Ω, ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
        ∂TauCeti.variationMeasure μ Ω u)) := by
    refine Tendsto.neg (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
    set C := (TauCeti.variationMeasure μ Ω u).real (((↑) : Ω → E) ⁻¹' K₀)
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    set η := ε / (C + 1)
    have hη : 0 < η := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 hunif η hη] with n hn
    have hdist := TauCeti.dist_integral_inner_polarDensity_le (μ := μ) (u := u)
      (Φ n).continuous hφ.continuous hK₀ hK₀Ω (hΦsupp n) (self_subset_cthickening _)
      fun x ↦ (by rw [dist_comm]; exact (hn x).le)
    refine hdist.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  exact tendsto_nhds_unique (hlimL.congr fun n ↦ hpair n) hlimR

end EquivalenceAndIBP

/-! ### 2. Product with a compactly supported Lipschitz function (AFP Proposition 3.2(i)) -/

section LipschitzProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u ψ : E → ℝ} {K : ℝ≥0}

/-- **Exact pairing formula for the product of a locally BV function with a `Lip_c(Ω)` function.**
For `u` locally integrable with locally finite variation on `Ω`, `ψ` `K`-Lipschitz with compact
support inside `Ω`, and `φ ∈ 𝓓(⊤, E)`,
`∫ div φ * (ψ * u) dμ = -∫_Ω ψ ⟪φ, σ_u⟫ d|Du| - ∫ Dψ(φ) * u dμ`. -/
theorem integral_divergenceCLM_mul_lipschitzWith_mul_eq
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (φ : 𝓓(⊤, E)) :
    ∫ x, TestFunction.divergenceCLM φ x * (ψ x * u x) ∂μ =
      -∫ x : Ω, ψ x * ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
        ∂TauCeti.variationMeasure μ Ω u -
        ∫ x, fderiv ℝ ψ x (φ x) * u x ∂μ := by
  have hfin' : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞) :=
    fun K hK hKΩ ↦ let ⟨U, _, hKU, hUfin⟩ := hfin K hK hKΩ; ⟨U, hKU, hUfin⟩
  obtain ⟨r₀, hr₀, hK₀Ω⟩ := hψc.isCompact.exists_cthickening_subset_open Ω.isOpen hψΩ
  set K₀ := cthickening r₀ (tsupport ψ)
  have hK₀ : IsCompact K₀ := hψc.isCompact.cthickening
  have huK₀ : IntegrableOn u K₀ μ := hu.integrableOn_compact_subset hK₀Ω hK₀
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hr₀
  have hρ0 : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking hr₀
  have hρrat : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn :=
    Filter.Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hr₀ n).le
  let ψn : ℕ → E → ℝ := fun n ↦ (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] ψ
  have hψn_cd (n : ℕ) : ContDiff ℝ ∞ (ψn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed hψ.continuous.locallyIntegrable
  have hψn_supp (n : ℕ) : tsupport (ψn n) ⊆ K₀ := by
    have hrn : (ρ n).rOut ≤ r₀ := by
      simpa [ρ] using div_le_self hr₀.le (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ n + 1)
    exact tsupport_normed_convolution_subset_cthickening (ρ n) hrn
  have hψn_cpt (n : ℕ) : HasCompactSupport (ψn n) :=
    hK₀.of_isClosed_subset (isClosed_tsupport _) (hψn_supp n)
  let Φ : ℕ → 𝓓(Ω, E) := fun n ↦
    ⟨fun x ↦ ψn n x • φ x, (hψn_cd n).smul φ.contDiff, (hψn_cpt n).smul_right,
      (tsupport_smul_subset_left _ _).trans ((hψn_supp n).trans hK₀Ω)⟩
  have hΦ_coe (n : ℕ) (x : E) : Φ n x = ψn n x • φ x := rfl
  have hΦ_div (n : ℕ) (x : E) :
      TestFunction.divergenceCLM (Φ n) x =
        ψn n x * TestFunction.divergenceCLM φ x + fderiv ℝ (ψn n) x (φ x) := by
    rw [TestFunction.divergenceCLM_apply, TestFunction.divergenceCLM_apply]
    change LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ ψn n y • φ y) x : E →ₗ[ℝ] E) = _
    exact TauCeti.trace_fderiv_smul ((hψn_cd n).differentiable (by simp) x)
      (φ.contDiff.differentiable (by simp) x)
  obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_norm_le_of_hasCompactSupport hψc hψ.continuous
  have hMψ_n (n : ℕ) (x : E) : ‖ψn n x‖ ≤ Mψ :=
    (ρ n).norm_normed_convolution_le hMψ x
  obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_norm_le_of_hasCompactSupport φ.hasCompactSupport φ.continuous
  obtain ⟨Mdiv, hMdiv0, hMdiv⟩ := exists_norm_le_of_hasCompactSupport
    (TestFunction.divergenceCLM φ).hasCompactSupport (TestFunction.divergenceCLM φ).continuous
  have h1 (n : ℕ) : Integrable (fun x ↦ TestFunction.divergenceCLM φ x * (ψn n x * u x)) μ := by
    have heq : (fun x ↦ TestFunction.divergenceCLM φ x * (ψn n x * u x)) =
        fun x ↦ (TestFunction.divergenceCLM φ x * ψn n x) * u x := by ext x; ring
    rw [heq]
    exact integrable_mul_of_support_subset_compact hK₀ huK₀
      ((TestFunction.divergenceCLM φ).continuous.mul (hψn_cd n).continuous).aestronglyMeasurable
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψn_supp n hm)])
      (fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul (hMdiv x) (hMψ_n n x) (norm_nonneg _) hMdiv0)
  have h2 (n : ℕ) : Integrable (fun x ↦ fderiv ℝ (ψn n) x (φ x) * u x) μ :=
    integrable_mul_of_support_subset_compact hK₀ huK₀
      (((hψn_cd n).continuous_fderiv (by simp)).clm_apply φ.continuous).aestronglyMeasurable
      (fun x hx ↦ by
        have hnt : x ∉ tsupport (ψn n) := fun hm ↦ hx (hψn_supp n hm)
        simp [fderiv_of_notMem_tsupport ℝ hnt])
      (fun x ↦ ((fderiv ℝ (ψn n) x).le_opNorm (φ x)).trans (mul_le_mul
        (norm_fderiv_le_of_lipschitz ℝ (hψ.normed_convolution (ρ n))) (hMφ x)
        (norm_nonneg _) K.coe_nonneg))
  have hpair (n : ℕ) :
      ∫ x, TestFunction.divergenceCLM φ x * (ψn n x * u x) ∂μ =
        -∫ x : Ω, ψn n x * ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
          ∂TauCeti.variationMeasure μ Ω u -
          ∫ x, fderiv ℝ (ψn n) x (φ x) * u x ∂μ := by
    have hsum : ∫ x, TestFunction.divergenceCLM (Φ n) x * u x ∂μ =
        ∫ x, TestFunction.divergenceCLM φ x * (ψn n x * u x) ∂μ +
          ∫ x, fderiv ℝ (ψn n) x (φ x) * u x ∂μ := by
      rw [← integral_add (h1 n) (h2 n)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hΦ_div]
      ring
    have hibp := TauCeti.integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin'
      (Φ n)
    have hinner : ∫ x : Ω, ⟪Φ n x, TauCeti.polarDensity μ Ω u x⟫
        ∂TauCeti.variationMeasure μ Ω u =
        ∫ x : Ω, ψn n x * ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
          ∂TauCeti.variationMeasure μ Ω u := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hΦ_coe, real_inner_smul_left]
    linarith
  have hunif : TendstoUniformly ψn ψ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hρ0 hψ.uniformContinuous
  have hlim1 : Tendsto (fun n ↦ ∫ x, TestFunction.divergenceCLM φ x * (ψn n x * u x) ∂μ) atTop
      (𝓝 (∫ x, TestFunction.divergenceCLM φ x * (ψ x * u x) ∂μ)) := by
    have hdom : Integrable (fun x ↦ K₀.indicator (fun y ↦ Mdiv * Mψ * ‖u y‖) x) μ :=
      IntegrableOn.integrable_indicator (huK₀.norm.const_mul _) hK₀.measurableSet
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (h1 n).aestronglyMeasurable)
      hdom (fun n ↦ ?_) ?_
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ K₀
      · rw [indicator_of_mem hx, norm_mul, norm_mul]
        calc ‖TestFunction.divergenceCLM φ x‖ * (‖ψn n x‖ * ‖u x‖)
            ≤ Mdiv * (Mψ * ‖u x‖) := by
              gcongr
              · exact hMdiv x
              · exact hMψ_n n x
          _ = Mdiv * Mψ * ‖u x‖ := by ring
      · have h0 : ψn n x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψn_supp n hm)
        simp [hx, h0]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      exact tendsto_const_nhds.mul ((hunif.tendsto_at x).mul tendsto_const_nhds)
  have hlim2 : Tendsto
      (fun n ↦ ∫ x : Ω, ψn n x * ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
        ∂TauCeti.variationMeasure μ Ω u) atTop
      (𝓝 (∫ x : Ω, ψ x * ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
        ∂TauCeti.variationMeasure μ Ω u)) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    set C := (TauCeti.variationMeasure μ Ω u).real (((↑) : Ω → E) ⁻¹' K₀)
    have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
    set η := ε / ((Mφ + 1) * (C + 1))
    have hη : 0 < η := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 hunif η hη] with n hn
    have hdist := TauCeti.dist_integral_inner_polarDensity_le (μ := μ) (u := u)
      ((hψn_cd n).continuous.smul φ.continuous) (hψ.continuous.smul φ.continuous)
      hK₀ hK₀Ω ((tsupport_smul_subset_left _ _).trans (hψn_supp n))
      ((tsupport_smul_subset_left _ _).trans (self_subset_cthickening _))
      (ε := η * Mφ) fun x ↦ by
        change dist (ψn n x • φ x) (ψ x • φ x) ≤ η * Mφ
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact mul_le_mul (hn x).le (hMφ x) (norm_nonneg _) hη.le
    have heq (g : E → ℝ) :
        ∫ x : Ω, g x * ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
            ∂TauCeti.variationMeasure μ Ω u =
          ∫ x : Ω, ⟪(fun y ↦ g y • φ y) (x : E), TauCeti.polarDensity μ Ω u x⟫
            ∂TauCeti.variationMeasure μ Ω u :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [real_inner_smul_left])
    rw [heq (ψn n), heq ψ]
    change dist _ _ ≤ η * Mφ * C at hdist
    have hlt1 : η * Mφ * C < (η * (Mφ + 1)) * (C + 1) := by nlinarith [hMφ0, hC0, hη]
    have heqε : (η * (Mφ + 1)) * (C + 1) = ε := by dsimp [η]; field_simp
    exact hdist.trans_lt (hlt1.trans_eq heqε)
  have hlim3 : Tendsto (fun n ↦ ∫ x, fderiv ℝ (ψn n) x (φ x) * u x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ ψ x (φ x) * u x ∂μ)) := by
    let b := Module.finBasis ℝ E
    have hae_coord : ∀ i, ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ fderiv ℝ (ψn n) x (b i)) atTop (𝓝 (lineDeriv ℝ ψ x (b i))) := fun i ↦
      hψ.ae_tendsto_fderiv_normed_convolution_apply hρ0 hρrat (b i)
    have hae_diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ ψ x := hψ.ae_differentiableAt
    have hae_all : ∀ᵐ x ∂μ, DifferentiableAt ℝ ψ x ∧
        ∀ i, Tendsto (fun n ↦ fderiv ℝ (ψn n) x (b i)) atTop (𝓝 (lineDeriv ℝ ψ x (b i))) :=
      hae_diff.and (ae_all_iff.mpr hae_coord)
    have hdom : Integrable (fun x ↦ K₀.indicator (fun y ↦ (K : ℝ) * Mφ * ‖u y‖) x) μ :=
      IntegrableOn.integrable_indicator (huK₀.norm.const_mul _) hK₀.measurableSet
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ (h2 n).aestronglyMeasurable)
      hdom (fun n ↦ ?_) ?_
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ K₀
      · rw [indicator_of_mem hx, norm_mul]
        have h1 : ‖fderiv ℝ (ψn n) x (φ x)‖ ≤ (K : ℝ) * Mφ :=
          ((fderiv ℝ (ψn n) x).le_opNorm (φ x)).trans (mul_le_mul
            (norm_fderiv_le_of_lipschitz ℝ (hψ.normed_convolution (ρ n))) (hMφ x)
            (norm_nonneg _) K.coe_nonneg)
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      · have hnt : x ∉ tsupport (ψn n) := fun hm ↦ hx (hψn_supp n hm)
        simp [hx, fderiv_of_notMem_tsupport ℝ hnt]
    · filter_upwards [hae_all] with x ⟨hxd, hxi⟩
      have hexp (L : E →L[ℝ] ℝ) : L (φ x) = ∑ i, b.repr (φ x) i * L (b i) := by
        have hrepr : φ x = ∑ i, b.repr (φ x) i • b i := (b.sum_repr (φ x)).symm
        conv_lhs => rw [hrepr, map_sum]
        simp [map_smul, smul_eq_mul]
      have hconv : Tendsto (fun n ↦ fderiv ℝ (ψn n) x (φ x)) atTop
          (𝓝 (fderiv ℝ ψ x (φ x))) := by
        simp_rw [hexp (fderiv ℝ _ x)]
        have hsum_lim : ∀ s : Finset (Fin (Module.finrank ℝ E)),
            Tendsto (fun n ↦ ∑ i ∈ s, b.repr (φ x) i * fderiv ℝ (ψn n) x (b i)) atTop
              (𝓝 (∑ i ∈ s, b.repr (φ x) i * fderiv ℝ ψ x (b i))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            simp only [Finset.sum_insert hi]
            refine (tendsto_const_nhds.mul ?_).add ih
            rw [← hxd.lineDeriv_eq_fderiv]
            exact hxi i
        exact hsum_lim Finset.univ
      exact hconv.mul_const (u x)
  exact tendsto_nhds_unique (hlim1.congr fun n ↦ hpair n) (hlim2.neg.sub hlim3)

/-- **Ambrosio–Fusco–Pallara Proposition 3.2(i): Total variation of `ψ * u` on the whole space.**
For `u` locally integrable with locally finite variation on `Ω` and `ψ` `K`-Lipschitz with
compact support inside `Ω`,
`|D(ψ u)|(E) ≤ ∫_Ω |ψ| d|Du| + ∫_Ω ‖Dψ‖ |u| dμ`. -/
theorem totalVariationOn_top_lipschitzWith_mul_le
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    TauCeti.totalVariationOn μ ⊤ (fun x ↦ ψ x * u x) ≤
      (∫⁻ x : Ω, ‖ψ (x : E)‖ₑ ∂TauCeti.variationMeasure μ Ω u) +
        ∫⁻ x in Ω, ‖fderiv ℝ ψ x‖ₑ * ‖u x‖ₑ ∂μ := by
  have hfin' : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞) :=
    fun K hK hKΩ ↦ let ⟨U, _, hKU, hUfin⟩ := hfin K hK hKΩ; ⟨U, hKU, hUfin⟩
  refine TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  rw [integral_divergenceCLM_mul_lipschitzWith_mul_eq hu hfin hψ hψc hψΩ φ]
  have hbound : ENNReal.ofReal
      (-∫ x : Ω, ψ x * ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
          ∂TauCeti.variationMeasure μ Ω u -
        ∫ x, fderiv ℝ ψ x (φ x) * u x ∂μ) ≤
      ‖∫ x : Ω, ψ x * ⟪φ (x : E), TauCeti.polarDensity μ Ω u x⟫
          ∂TauCeti.variationMeasure μ Ω u‖ₑ +
        ‖∫ x, fderiv ℝ ψ x (φ x) * u x ∂μ‖ₑ := by
    refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
    rw [← Real.eNorm_eq_ofReal_abs, ← eNorm_neg, neg_sub, sub_neg_eq_add, add_comm]
    exact eNorm_add_le _ _
  refine hbound.trans (add_le_add ?_ ?_)
  · refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [TauCeti.ae_norm_polarDensity_eq_one hu hfin'] with x hx
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs ⟪_, _⟫]
    refine mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr ?_)
    exact (abs_real_inner_le_norm _ _).trans (by rw [hx, mul_one]; exact hφ x)
  · refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_indicator Ω.isOpen.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hx, eNorm_mul]
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (((fderiv ℝ ψ x).le_opNorm (φ x)).trans (mul_le_of_le_one_right (norm_nonneg _) (hφ x)))
    · have hnt : x ∉ tsupport ψ := fun hm ↦ hx (hψΩ hm)
      simp [fderiv_of_notMem_tsupport ℝ hnt]

/-- Finiteness of the product variation bound in Ambrosio–Fusco–Pallara Proposition 3.2(i). -/
theorem totalVariationOn_top_lipschitzWith_mul_lt_top
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    TauCeti.totalVariationOn μ ⊤ (fun x ↦ ψ x * u x) < (∞ : ℝ≥0∞) := by
  have := Ω.isOpen.locallyCompactSpace
  refine (totalVariationOn_top_lipschitzWith_mul_le hu hfin hψ hψc hψΩ).trans_lt
    (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · obtain ⟨M, _, hM⟩ := exists_norm_le_of_hasCompactSupport hψc hψ.continuous
    let KΩ : Set Ω := ((↑) : Ω → E) ⁻¹' tsupport ψ
    have hKΩ : IsCompact KΩ :=
      Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hψc.isCompact
        (by simpa using hψΩ)
    calc ∫⁻ x : Ω, ‖ψ (x : E)‖ₑ ∂TauCeti.variationMeasure μ Ω u
        ≤ ∫⁻ x : Ω, KΩ.indicator (fun _ ↦ ENNReal.ofReal M) x
            ∂TauCeti.variationMeasure μ Ω u := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ KΩ
          · rw [indicator_of_mem hx, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM x)
          · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (by simpa [KΩ] using hx)
            simp [h0]
      _ = ENNReal.ofReal M * TauCeti.variationMeasure μ Ω u KΩ :=
          lintegral_indicator_const hKΩ.measurableSet _
      _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKΩ.measure_lt_top
  · have huψ : IntegrableOn u (tsupport ψ) μ :=
      hu.integrableOn_compact_subset hψΩ hψc.isCompact
    calc ∫⁻ x in Ω, ‖fderiv ℝ ψ x‖ₑ * ‖u x‖ₑ ∂μ
        ≤ ∫⁻ x in tsupport ψ, (K : ℝ≥0∞) * ‖u x‖ₑ ∂μ := by
          rw [← lintegral_indicator Ω.isOpen.measurableSet,
            ← lintegral_indicator (isClosed_tsupport ψ).measurableSet]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ tsupport ψ
          · rw [indicator_of_mem (hψΩ hx), indicator_of_mem hx]
            gcongr
            rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hψ)
          · simp [fderiv_of_notMem_tsupport ℝ hx, hx]
      _ = (K : ℝ≥0∞) * ∫⁻ x in tsupport ψ, ‖u x‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.coe_lt_top huψ.2

/-- A locally BV function on `Ω` multiplied by a compactly supported Lipschitz function
`ψ ∈ Lip_c(Ω)` lies in `TauCeti.MemBV μ ⊤`. -/
theorem memBV_top_lipschitzWith_mul
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) :
    TauCeti.MemBV μ ⊤ (fun x ↦ ψ x * u x) := by
  rw [TauCeti.memBV_iff]
  refine ⟨?_, totalVariationOn_top_lipschitzWith_mul_lt_top hu hfin hψ hψc hψΩ⟩
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_hasCompactSupport hψc hψ.continuous
  have huψ : IntegrableOn u (tsupport ψ) μ := hu.integrableOn_compact_subset hψΩ hψc.isCompact
  rw [Opens.coe_top, integrableOn_univ]
  exact integrable_mul_of_support_subset_compact hψc.isCompact huψ
    hψ.continuous.aestronglyMeasurable
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport hx) hM

end LipschitzProduct

/-! ### 3. Gradient of a mollification (AFP Proposition 3.2(ii)) -/

section MollificationGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {u ρ ψ : E → ℝ} {K : ℝ≥0}

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Helper: on a small ball around `x`, `ρ ⋆ ((Ω : Set E).indicator u)` agrees identically with
`ρ ⋆ (K₁.indicator u)` for a compact set `K₁ ⊆ Ω`, whenever `∀ t ∈ tsupport ρ, x - t ∈ Ω`. -/
private theorem exists_compact_indicator_convolution_eventuallyEq
    (hρc : HasCompactSupport ρ) {x : E} (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) :
    ∃ K₁ : Set E, IsCompact K₁ ∧ K₁ ⊆ Ω ∧
      ((fun t ↦ x - t) '' tsupport ρ) ⊆ K₁ ∧
      (ρ ⋆[lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) =ᶠ[𝓝 x]
        (ρ ⋆[lsmul ℝ ℝ, μ] (K₁.indicator u)) := by
  set K₀ := (fun t ↦ x - t) '' tsupport ρ
  have hK₀ : IsCompact K₀ := hρc.isCompact.image (continuous_const.sub continuous_id)
  have hK₀Ω : K₀ ⊆ Ω := by
    rintro y ⟨t, ht, rfl⟩
    exact hx t ht
  obtain ⟨δ, hδ, hK₁Ω⟩ := hK₀.exists_cthickening_subset_open Ω.isOpen hK₀Ω
  set K₁ := cthickening δ K₀
  refine ⟨K₁, hK₀.cthickening, hK₁Ω, self_subset_cthickening K₀, ?_⟩
  filter_upwards [ball_mem_nhds x hδ] with z hz
  simp only [convolution_def]
  congr 1 with t
  by_cases ht : t ∈ tsupport ρ
  · have hmem : z - t ∈ K₁ := by
      refine mem_cthickening_of_dist_le (z - t) (x - t) δ K₀ ⟨t, ht, rfl⟩ ?_
      rw [dist_eq_norm, show (z - t) - (x - t) = z - x by abel, ← dist_eq_norm]
      exact (mem_ball.mp hz).le
    rw [indicator_of_mem (hK₁Ω hmem), indicator_of_mem hmem]
  · simp [image_eq_zero_of_notMem_tsupport ht]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Helper constructing the continuous linear functional
`v ↦ ∫_Ω ρ(x - y) ⟪v, σ_u y⟫ d|Du|(y)`. -/
private noncomputable def polarConvolutionFDeriv (μ : Measure E) (Ω : Opens E) (u : E → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) : E →L[ℝ] ℝ :=
  let hint : ∀ z : E, Integrable (fun y : Ω ↦ ρ (x - y) * ⟪z,
      TauCeti.polarDensity μ Ω u y⟫) (TauCeti.variationMeasure μ Ω u) := fun z ↦ by
    let η : 𝓓(Ω, E) :=
      ⟨fun y ↦ ρ (x - y) • z, ((hρ.comp (contDiff_const.sub contDiff_id)).smul contDiff_const),
        (hρc.comp_homeomorph (Homeomorph.subLeft x)).smul_right,
        fun y hy ↦ by
          have hy' := tsupport_smul_subset_left (fun s ↦ ρ (x - s)) (fun _ ↦ z) hy
          have hy'' := tsupport_comp_subset_preimage ρ (f := (x - ·)) (by fun_prop) hy'
          simpa using hx _ hy''⟩
    have hInt := TauCeti.integrable_inner_polarDensity (μ := μ) (Ω := Ω) (u := u)
      η.continuous η.hasCompactSupport η.tsupport_subset
    refine hInt.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hηy : η y = ρ (x - y) • z := rfl
    rw [hηy, real_inner_smul_left]
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ y : Ω, ρ (x - y) * ⟪v, TauCeti.polarDensity μ Ω u y⟫
        ∂TauCeti.variationMeasure μ Ω u
      map_add' := fun v w ↦ by
        rw [← integral_add (hint v) (hint w)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp [inner_add_left, mul_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, real_inner_smul_left, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        ring }
  ContinuousLinearMap.mk L (LinearMap.continuous_of_finiteDimensional L)

omit [μ.IsAddHaarMeasure] in
private theorem polarConvolutionFDeriv_apply (μ : Measure E) (Ω : Opens E) (u : E → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) (v : E) :
    polarConvolutionFDeriv μ Ω u hρ hρc hx v =
      ∫ y : Ω, ρ (x - y) * ⟪v, TauCeti.polarDensity μ Ω u y⟫
        ∂TauCeti.variationMeasure μ Ω u :=
  rfl

private theorem hasFDerivAt_convolution_indicator_aux
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) :
    HasFDerivAt (ρ ⋆[lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u))
      (polarConvolutionFDeriv μ Ω u hρ hρc hx) x := by
  have hfin' : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞) :=
    fun K hK hKΩ ↦ let ⟨U, _, hKU, hUfin⟩ := hfin K hK hKΩ; ⟨U, hKU, hUfin⟩
  obtain ⟨K₁, hK₁, hK₁Ω, hK₀K₁, hev⟩ :=
    exists_compact_indicator_convolution_eventuallyEq (μ := μ) (u := u) hρc hx
  have huK₁ : Integrable (K₁.indicator u) μ :=
    (hu.integrableOn_compact_subset hK₁Ω hK₁).integrable_indicator hK₁.measurableSet
  have hd := hρc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip huK₁.locallyIntegrable
    (hρ.of_le (by simp)) x
  rw [convolution_flip] at hd
  refine (hd.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hfd : ((K₁.indicator u ⋆[((lsmul ℝ ℝ).flip).precompR E, μ] fderiv ℝ ρ) x) v =
      ∫ y, fderiv ℝ ρ (x - y) v * K₁.indicator u y ∂μ := by
    have h1 := hρc.fderiv_convolution_right_apply (lsmul ℝ ℝ).flip huK₁.locallyIntegrable
      (hρ.of_le (by simp)) x v
    have h2 : fderiv ℝ (K₁.indicator u ⋆[(lsmul ℝ ℝ).flip, μ] ρ) x v =
        ((K₁.indicator u ⋆[((lsmul ℝ ℝ).flip).precompR E, μ] fderiv ℝ ρ) x) v := by
      have hd' := hρc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip huK₁.locallyIntegrable
        (hρ.of_le (by simp)) x
      rw [hd'.fderiv]
    rw [← h2, h1, convolution_def]
    simp only [ContinuousLinearMap.flip_apply, lsmul_apply, smul_eq_mul]
  rw [hfd]
  let η : 𝓓(Ω, ℝ) :=
    ⟨fun y ↦ ρ (x - y), hρ.comp (contDiff_const.sub contDiff_id),
      hρc.comp_homeomorph (Homeomorph.subLeft x), fun y hy ↦ by
        have hy' := tsupport_comp_subset_preimage ρ (f := (x - ·)) (by fun_prop) hy
        simpa using hx _ hy'⟩
  have hη : (η : E → ℝ) = fun y ↦ ρ (x - y) := TestFunction.coe_mk
  have hline (y : E) : lineDeriv ℝ (η : E → ℝ) y v = -fderiv ℝ ρ (x - y) v := by
    have hdη : HasFDerivAt (η : E → ℝ) (-(fderiv ℝ ρ (x - y))) y := by
      rw [hη]
      simpa [Function.comp_def] using ((hρ.differentiable (by simp) (x - y)).hasFDerivAt.comp
        y ((hasFDerivAt_id y).const_sub x))
    exact (hdη.hasLineDerivAt v).lineDeriv
  have heq_u : ∫ y, fderiv ℝ ρ (x - y) v * K₁.indicator u y ∂μ =
      -∫ y, lineDeriv ℝ (η : E → ℝ) y v * u y ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hline, neg_mul, neg_neg]
    by_cases hy : y ∈ K₁
    · simp [hy]
    · have hnt : x - y ∉ tsupport ρ := fun hm ↦ hy (hK₀K₁ ⟨x - y, hm, by simp⟩)
      simp [hy, fderiv_of_notMem_tsupport ℝ hnt]
  rw [heq_u, TauCeti.integral_lineDeriv_mul_eq_neg_integral_mul_inner_polarDensity hu hfin' η v,
    neg_neg, polarConvolutionFDeriv_apply]
  rfl

/-- **Differentiability and Fréchet derivative of `ρ ⋆ (1_Ω u)`** at any `x` satisfying
`∀ t ∈ tsupport ρ, x - t ∈ Ω` (Ambrosio–Fusco–Pallara Proposition 3.2(ii)). -/
theorem hasFDerivAt_convolution_indicator
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) :
    HasFDerivAt (ρ ⋆[lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u))
      (fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) x) x :=
  (hasFDerivAt_convolution_indicator_aux hu hfin hρ hρc hx).differentiableAt.hasFDerivAt

/-- **Directional derivative of `ρ ⋆ (1_Ω u)`** (Ambrosio–Fusco–Pallara Proposition 3.2(ii)):
for `x` with `∀ t ∈ tsupport ρ, x - t ∈ Ω`,
`fderiv ℝ (ρ ⋆ ((Ω : Set E).indicator u)) x v = ∫ y : Ω, ρ (x - y) * ⟪v, σ_u y⟫ d|Du|(y)`. -/
theorem fderiv_convolution_indicator_apply
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) (v : E) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) x v =
      ∫ y : Ω, ρ (x - y) * ⟪v, TauCeti.polarDensity μ Ω u y⟫ ∂TauCeti.variationMeasure μ Ω u := by
  rw [(hasFDerivAt_convolution_indicator_aux hu hfin hρ hρc hx).fderiv,
    polarConvolutionFDeriv_apply]

/-- **Line derivative of `ρ ⋆ (1_Ω u)`** (Ambrosio–Fusco–Pallara Proposition 3.2(ii)). -/
theorem lineDeriv_convolution_indicator_eq
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) (v : E) :
    lineDeriv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) x v =
      ∫ y : Ω, ρ (x - y) * ⟪v, TauCeti.polarDensity μ Ω u y⟫ ∂TauCeti.variationMeasure μ Ω u := by
  rw [(hasFDerivAt_convolution_indicator hu hfin hρ hρc hx).differentiableAt.lineDeriv_eq_fderiv,
    fderiv_convolution_indicator_apply hu hfin hρ hρc hx v]

/-- **Vector-valued gradient formula for `ρ ⋆ (1_Ω u)`**:
`∇ (ρ ⋆ (1_Ω u)) x = ∫ y : Ω, ρ (x - y) • σ_u y d|Du|(y)`. -/
theorem gradient_convolution_indicator_eq
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) :
    ∇ (ρ ⋆[lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) x =
      ∫ y : Ω, ρ (x - y) • TauCeti.polarDensity μ Ω u y ∂TauCeti.variationMeasure μ Ω u := by
  have hfin' : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞) :=
    fun K hK hKΩ ↦ let ⟨U, _, hKU, hUfin⟩ := hfin K hK hKΩ; ⟨U, hKU, hUfin⟩
  let K₀ := (fun t ↦ x - t) '' tsupport ρ
  have hK₀ : IsCompact K₀ := hρc.isCompact.image (continuous_const.sub continuous_id)
  have hK₀' : IsCompact (((↑) : Ω → E) ⁻¹' K₀) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK₀
      fun y ⟨t, ht, he⟩ ↦ ⟨⟨y, he ▸ hx t ht⟩, rfl⟩
  obtain ⟨Mρ, _, hMρ⟩ := exists_norm_le_of_hasCompactSupport hρc hρ.continuous
  have hint : Integrable (fun y : Ω ↦ ρ (x - y) • TauCeti.polarDensity μ Ω u y)
      (TauCeti.variationMeasure μ Ω u) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := ((↑) : Ω → E) ⁻¹' K₀)
      fun y hy ↦ by
        by_contra hny; exact hny ⟨x - y, subset_tsupport _ (fun h0 ↦ hy (by simp [h0])), by simp⟩]
    refine Measure.integrableOn_of_bounded hK₀'.measure_lt_top.ne
      (((hρ.continuous.comp
          (continuous_const.sub continuous_subtype_val)).aestronglyMeasurable).smul
        TauCeti.measurable_polarDensity.aestronglyMeasurable) (M := Mρ) ?_
    filter_upwards [ae_restrict_of_ae (TauCeti.ae_norm_polarDensity_eq_one hu hfin')] with y hy
    rw [norm_smul, Real.norm_eq_abs, hy, mul_one]
    simpa [Real.norm_eq_abs] using hMρ (x - y)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, fderiv_convolution_indicator_apply hu hfin hρ hρc hx v]
  conv_rhs =>
    rw [real_inner_comm, ← innerSL_apply_apply ℝ v, ← (innerSL ℝ v).integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; simp [innerSL_apply_apply])

/-- **Pointwise gradient norm bound for `ρ ⋆ (1_Ω u)`**:
`‖∇ (ρ ⋆ (1_Ω u)) x‖ₑ ≤ ∫⁻ y : Ω, ‖ρ (x - y)‖ₑ ∂|Du|(y)`. -/
theorem norm_gradient_convolution_indicator_le
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ t ∈ tsupport ρ, x - t ∈ (Ω : Set E)) :
    ‖∇ (ρ ⋆[lsmul ℝ ℝ, μ] ((Ω : Set E).indicator u)) x‖ₑ ≤
      ∫⁻ y : Ω, ‖ρ (x - y)‖ₑ ∂TauCeti.variationMeasure μ Ω u := by
  rw [gradient_convolution_indicator_eq hu hfin hρ hρc hx]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [TauCeti.ae_norm_polarDensity_eq_one hu fun K hK hKΩ ↦
      let ⟨U, _, hKU, hUf⟩ := hfin K hK hKΩ; ⟨U, hKU, hUf⟩] with y hy
  rw [eNorm_smul, ← ofReal_norm (TauCeti.polarDensity μ Ω u y), hy, ENNReal.ofReal_one, mul_one]

/-- **Directional derivative of `ρ ⋆ (ψ * u)` for a `Lip_c(Ω)` cutoff `ψ`**
(Ambrosio–Fusco–Pallara Proposition 3.2(ii)):
`fderiv ℝ (ρ ⋆ (ψ * u)) x v = ∫_Ω ρ(x - y) ψ(y) ⟪v, σ_u y⟫ d|Du|(y) +`
`∫ ρ(x - y) Dψ(y)(v) u(y) dμ`. -/
theorem fderiv_convolution_lipschitzWith_mul_apply
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (x v : E) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ y * u y) x v =
      (∫ y : Ω, ρ (x - y) * ψ y * ⟪v, TauCeti.polarDensity μ Ω u y⟫
        ∂TauCeti.variationMeasure μ Ω u) +
        ∫ y, ρ (x - y) * fderiv ℝ ψ y v * u y ∂μ := by
  obtain ⟨Mψ, _, hMψ⟩ := exists_norm_le_of_hasCompactSupport hψc hψ.continuous
  have huψ : Integrable (fun y ↦ ψ y * u y) μ :=
    integrable_mul_of_support_subset_compact hψc.isCompact
      (hu.integrableOn_compact_subset hψΩ hψc.isCompact) hψ.continuous.aestronglyMeasurable
      (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy) hMψ
  have h1 := hρc.fderiv_convolution_right_apply (lsmul ℝ ℝ).flip huψ.locallyIntegrable
    (hρ.of_le (by simp)) x v
  have hfd : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ y * u y) x v =
      ∫ y, fderiv ℝ ρ (x - y) v * (ψ y * u y) ∂μ := by
    rw [← convolution_flip, h1, convolution_def]
    simp only [ContinuousLinearMap.flip_apply, lsmul_apply, smul_eq_mul]
  rw [hfd]
  let η : 𝓓(⊤, ℝ) :=
    ⟨fun y ↦ ρ (x - y), hρ.comp (contDiff_const.sub contDiff_id),
      hρc.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
  let φ : 𝓓(⊤, E) := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) η
  have hη : (η : E → ℝ) = fun y ↦ ρ (x - y) := TestFunction.coe_mk
  have hφ_coe : (φ : E → E) = fun y ↦ ρ (x - y) • v := by
    ext y
    simp [φ, TestFunction.postcompCLM_apply, hη]
  have hφ_div (y : E) : TestFunction.divergenceCLM φ y = -fderiv ℝ ρ (x - y) v := by
    rw [show φ = TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ v) η from rfl,
      TestFunction.divergenceCLM_postcompCLM_toSpanSingleton, TestFunction.lineDerivOp_apply]
    have hdη : HasFDerivAt (η : E → ℝ) (-(fderiv ℝ ρ (x - y))) y := by
      rw [hη]
      simpa [Function.comp_def] using ((hρ.differentiable (by simp) (x - y)).hasFDerivAt.comp
        y ((hasFDerivAt_id y).const_sub x))
    exact (hdη.hasLineDerivAt v).lineDeriv
  have hneg : ∫ y, fderiv ℝ ρ (x - y) v * (ψ y * u y) ∂μ =
      -∫ y, TestFunction.divergenceCLM φ y * (ψ y * u y) ∂μ := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by dsimp only; rw [hφ_div]; ring)
  rw [hneg, integral_divergenceCLM_mul_lipschitzWith_mul_eq hu hfin hψ hψc hψΩ φ]
  have heq1 :
      ∫ y : Ω, ψ y * ⟪φ (y : E), TauCeti.polarDensity μ Ω u y⟫ ∂TauCeti.variationMeasure μ Ω u =
        ∫ y : Ω, ρ (x - y) * ψ y * ⟪v, TauCeti.polarDensity μ Ω u y⟫
          ∂TauCeti.variationMeasure μ Ω u :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [congrFun hφ_coe (y : E), real_inner_smul_left]; ring)
  have heq2 : ∫ y, fderiv ℝ ψ y (φ y) * u y ∂μ = ∫ y, ρ (x - y) * fderiv ℝ ψ y v * u y ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [congrFun hφ_coe y, (fderiv ℝ ψ y).map_smul, smul_eq_mul])
  rw [heq1, heq2]; ring

/-- **Gradient norm bound for `ρ ⋆ (ψ * u)` with a `Lip_c(Ω)` cutoff `ψ`** (Ambrosio–Fusco–Pallara
Proposition 3.2(ii)):
`‖∇ (ρ ⋆ (ψ * u)) x‖ₑ ≤ ∫⁻_Ω ‖ρ(x - y)‖ₑ ‖ψ y‖ₑ d|Du|(y) + ∫ ‖ρ(x - y)‖ₑ ‖Dψ(y)‖ₑ ‖u(y)‖ₑ dμ`. -/
theorem norm_gradient_convolution_lipschitzWith_mul_le
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hψ : LipschitzWith K ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (x : E) :
    ‖∇ (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ y * u y) x‖ₑ ≤
      (∫⁻ y : Ω, ‖ρ (x - y)‖ₑ * ‖ψ (y : E)‖ₑ ∂TauCeti.variationMeasure μ Ω u) +
        ∫⁻ y, ‖ρ (x - y)‖ₑ * ‖fderiv ℝ ψ y‖ₑ * ‖u y‖ₑ ∂μ := by
  set g := ∇ (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ y * u y) x
  by_cases hg : g = 0
  · simp [hg]
  · set v : E := ‖g‖⁻¹ • g
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
    have hgv : ‖g‖ = fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ y * u y) x v := by
      rw [← inner_gradient_left]
      change ‖g‖ = ⟪g, ‖g‖⁻¹ • g⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀
        (norm_ne_zero_iff.mpr hg)]
    rw [← ofReal_norm g, hgv,
      fderiv_convolution_lipschitzWith_mul_apply hu hfin hρ hρc hψ hψc hψΩ x v]
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · refine (Real.ofReal_le_eNorm _).trans
        ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_))
      filter_upwards [TauCeti.ae_norm_polarDensity_eq_one hu fun K hK hKΩ ↦
          let ⟨U, _, hKU, hUf⟩ := hfin K hK hKΩ; ⟨U, hKU, hUf⟩] with y hy
      rw [eNorm_mul, eNorm_mul, mul_assoc]
      gcongr
      refine mul_le_of_le_one_right' ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hv, hy, mul_one])
    · refine (Real.ofReal_le_eNorm _).trans
        ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_))
      rw [eNorm_mul, eNorm_mul]
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal
        (((fderiv ℝ ψ y).le_opNorm v).trans_eq (by rw [hv, mul_one]))

/-- **Directional derivative of `ρ ⋆ (ψ * u)` for a `C_c^∞(Ω)` cutoff `ψ`**
(Ambrosio–Fusco–Pallara Proposition 3.2(ii)). -/
theorem fderiv_convolution_contDiff_mul_apply
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (x v : E) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ y * u y) x v =
      (∫ y : Ω, ρ (x - y) * ψ y * ⟪v, TauCeti.polarDensity μ Ω u y⟫
        ∂TauCeti.variationMeasure μ Ω u) +
        ∫ y, ρ (x - y) * fderiv ℝ ψ y v * u y ∂μ := by
  obtain ⟨_, hK⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
  exact fderiv_convolution_lipschitzWith_mul_apply hu hfin hρ hρc hK hψc hψΩ x v

/-- **Line derivative of `ρ ⋆ (ψ * u)` for a `C_c^∞(Ω)` cutoff `ψ`**
(Ambrosio–Fusco–Pallara Proposition 3.2(ii)). -/
theorem lineDeriv_convolution_contDiff_mul_eq
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (x v : E) :
    lineDeriv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ y * u y) x v =
      (∫ y : Ω, ρ (x - y) * ψ y * ⟪v, TauCeti.polarDensity μ Ω u y⟫
        ∂TauCeti.variationMeasure μ Ω u) +
        ∫ y, ρ (x - y) * fderiv ℝ ψ y v * u y ∂μ := by
  obtain ⟨Mψ, _, hMψ⟩ := exists_norm_le_of_hasCompactSupport hψc hψ.continuous
  have huψ : Integrable (fun y ↦ ψ y * u y) μ :=
    integrable_mul_of_support_subset_compact hψc.isCompact
      (hu.integrableOn_compact_subset hψΩ hψc.isCompact) hψ.continuous.aestronglyMeasurable
      (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy) hMψ
  have hd := hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hρ.of_le (by simp))
    huψ.locallyIntegrable x
  rw [hd.differentiableAt.lineDeriv_eq_fderiv]
  exact fderiv_convolution_contDiff_mul_apply hu hfin hρ hρc hψ hψc hψΩ x v

/-- **Gradient norm bound for `ρ ⋆ (ψ * u)` with a `C_c^∞(Ω)` cutoff `ψ`**
(Ambrosio–Fusco–Pallara Proposition 3.2(ii)). -/
theorem norm_gradient_convolution_contDiff_mul_le
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U ≤ Ω, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn μ U u ≠ (∞ : ℝ≥0∞))
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (x : E) :
    ‖∇ (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ ψ y * u y) x‖ₑ ≤
      (∫⁻ y : Ω, ‖ρ (x - y)‖ₑ * ‖ψ (y : E)‖ₑ ∂TauCeti.variationMeasure μ Ω u) +
        ∫⁻ y, ‖ρ (x - y)‖ₑ * ‖fderiv ℝ ψ y‖ₑ * ‖u y‖ₑ ∂μ := by
  obtain ⟨_, hK⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
  exact norm_gradient_convolution_lipschitzWith_mul_le hu hfin hρ hρc hK hψc hψΩ x

end MollificationGradient

/-! ### 4. Non-vacuity and sharpness witness -/

section SharpnessWitness

/-- Non-vacuity and sharpness witness for
`MeasureTheory.totalVariationOn_top_lipschitzWith_mul_le`: on `ℝ` with `u ≡ 1` and the
`1`-Lipschitz trapezoid `ψ x = max 0 (min 1 (2 - |x|))`, equality holds in the product variation
bound with both sides equal to `2`. -/
theorem totalVariationOn_top_trapezoid_mul_one_witness :
    let ψ : ℝ → ℝ := fun x ↦ max 0 (min 1 (2 - |x|))
    TauCeti.totalVariationOn volume (⊤ : Opens ℝ) (fun x ↦ ψ x * (1 : ℝ)) = 2 ∧
      (∫⁻ x : (⊤ : Opens ℝ), ‖ψ (x : ℝ)‖ₑ
          ∂TauCeti.variationMeasure volume (⊤ : Opens ℝ) (fun _ : ℝ ↦ (1 : ℝ))) +
        ∫⁻ x in ((⊤ : Opens ℝ) : Set ℝ), ‖fderiv ℝ ψ x‖ₑ * ‖(1 : ℝ)‖ₑ ∂volume = 2 := by
  intro ψ
  let u : ℝ → ℝ := fun _ ↦ 1
  have hlip_sub : ∀ c : ℝ, LipschitzWith 1 (fun x : ℝ ↦ max 0 (min 1 (c - |x|))) := fun c ↦
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      calc |(c - |x|) - (c - |y|)| = |(|y| - |x|)| := by ring_nf
        _ ≤ |y - x| := abs_abs_sub_abs_le_abs_sub y x
        _ = |x - y| := abs_sub_comm y x).const_min 1 |>.const_max 0
  have hzero_out : ∀ c x : ℝ, c < |x| → max 0 (min 1 (c - |x|)) = 0 := fun c x hx ↦ by
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hsupp_sub : ∀ c : ℝ, HasCompactSupport (fun x : ℝ ↦ max 0 (min 1 (c - |x|))) := fun c ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -c) (b := c)) fun x hx ↦ by
      by_contra hnx
      exact hx (hzero_out c x (lt_abs.mpr (by
        rcases not_and_or.mp hnx with h | h <;> [right; left] <;> linarith)))
  have hconst : ∀ {f : ℝ → ℝ} {c : ℝ} {s : Set ℝ} {x : ℝ}, IsOpen s → x ∈ s →
      (∀ y ∈ s, f y = c) → fderiv ℝ f x = 0 := fun hs hx hsc ↦ by
    simpa using (Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hsc).fderiv_eq
  have hψ : LipschitzWith 1 ψ := hlip_sub 2
  have hψc : HasCompactSupport ψ := hsupp_sub 2
  have hu : LocallyIntegrableOn u (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _
  have hfin : ∀ K, IsCompact K → K ⊆ ((⊤ : Opens ℝ) : Set ℝ) →
      ∃ U ≤ (⊤ : Opens ℝ), K ⊆ (U : Set ℝ) ∧ TauCeti.totalVariationOn volume U u ≠ (∞ : ℝ≥0∞) :=
    fun K _ _ ↦ ⟨⊤, le_rfl, subset_univ K, by simp [u, TauCeti.totalVariationOn_const]⟩
  have h_le := totalVariationOn_top_lipschitzWith_mul_le hu hfin hψ hψc (subset_univ _)
  have hvar0 : TauCeti.variationMeasure volume (⊤ : Opens ℝ) u = 0 :=
    Measure.measure_univ_eq_zero.mp (by
      rw [TauCeti.variationMeasure_univ hu fun K hK hKΩ ↦
          let ⟨U, _, hKU, hUf⟩ := hfin K hK hKΩ; ⟨U, hKU, hUf⟩, TauCeti.totalVariationOn_const])
  have h_rhs_le :
      (∫⁻ x : (⊤ : Opens ℝ), ‖ψ (x : ℝ)‖ₑ ∂TauCeti.variationMeasure volume (⊤ : Opens ℝ) u) +
        ∫⁻ x in ((⊤ : Opens ℝ) : Set ℝ), ‖fderiv ℝ ψ x‖ₑ * ‖(1 : ℝ)‖ₑ ∂volume ≤ 2 := by
    rw [hvar0, lintegral_zero_measure, zero_add, Opens.coe_top, Measure.restrict_univ]
    set S : Set ℝ := Icc (-2) (-1) ∪ Icc 1 2
    have hpt : ∀ x, ‖fderiv ℝ ψ x‖ₑ * ‖(1 : ℝ)‖ₑ ≤ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      intro x
      rw [eNorm_one, mul_one]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by simpa using norm_fderiv_le_of_lipschitz ℝ hψ)
      · have hzero : fderiv ℝ ψ x = 0 := by
          simp only [S, mem_union, mem_Icc, not_or, not_and_or, not_le] at hx
          rcases hx.1 with hlt2 | hgt1
          · exact hconst isOpen_Iio hlt2 fun y hy ↦
              hzero_out 2 y (lt_abs.mpr (Or.inr (by linarith [mem_Iio.mp hy])))
          · rcases hx.2 with hlt1 | hgt2
            · exact hconst isOpen_Ioo ⟨hgt1, hlt1⟩ fun y hy ↦ by
                have := abs_lt.mpr hy
                dsimp [ψ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
            · exact hconst isOpen_Ioi hgt2 fun y hy ↦ hzero_out 2 y (lt_abs.mpr (Or.inl hy))
        simp [hzero]
    calc ∫⁻ x, ‖fderiv ℝ ψ x‖ₑ * ‖(1 : ℝ)‖ₑ ∂volume
        ≤ ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume := lintegral_mono hpt
      _ = volume S := lintegral_indicator_one (measurableSet_Icc.union measurableSet_Icc)
      _ ≤ volume (Icc (-2 : ℝ) (-1)) + volume (Icc (1 : ℝ) 2) := measure_union_le _ _
      _ = 2 := by rw [Real.volume_Icc, Real.volume_Icc]; norm_num
  have h_lhs_ge :
      (2 : ℝ≥0∞) ≤ TauCeti.totalVariationOn volume (⊤ : Opens ℝ) (fun x ↦ ψ x * (1 : ℝ)) := by
    let f1 : ℝ → ℝ := fun x ↦ max 0 (min 1 (3 - |x|))
    let f2 : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
    let φ : ℝ → ℝ := fun x ↦ f1 x * f2 x
    have hf1_abs : ∀ x, |f1 x| ≤ 1 := fun x ↦ abs_le.mpr
      ⟨by linarith [le_max_left (0 : ℝ) (min 1 (3 - |x|))], max_le zero_le_one (min_le_left _ _)⟩
    have hf2_abs : ∀ x, |f2 x| ≤ 1 := fun x ↦ abs_le.mpr
      ⟨by linarith [le_max_left (-1 : ℝ) (min 1 x)], max_le (by norm_num) (min_le_left _ _)⟩
    have hφ_lip : LipschitzWith 2 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
      have h1 := (hlip_sub 3).dist_le_mul x y
      have h2 := ((LipschitzWith.id.const_min 1).const_max (-1)).dist_le_mul x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1 h2
      calc |f1 x * f2 x - f1 y * f2 y|
          = |f1 x * (f2 x - f2 y) + (f1 x - f1 y) * f2 y| := by ring_nf
        _ ≤ |f1 x| * |f2 x - f2 y| + |f1 x - f1 y| * |f2 y| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ 1 * |x - y| + |x - y| * 1 := add_le_add
            (mul_le_mul (hf1_abs x) h2 (abs_nonneg _) zero_le_one)
            (mul_le_mul h1 (hf2_abs y) (abs_nonneg _) (abs_nonneg _))
        _ = 2 * |x - y| := by ring
    have hφw : ∀ x, ‖φ x‖ₑ ≤ (1 : ℝ → ℝ≥0∞) x := fun x ↦ by
      rw [Pi.one_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one, abs_mul]
      exact (mul_le_mul (hf1_abs x) (hf2_abs x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hf1_one : ∀ y, |y| < 2 → f1 y = 1 := fun y hy ↦ by
      dsimp [f1]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have h_ae :
        (fun x ↦ LinearMap.trace ℝ ℝ (fderiv ℝ φ x : ℝ →ₗ[ℝ] ℝ) * (ψ x * (1 : ℝ))) =ᵐ[volume]
          (Ioo (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      have hfin_set : ({(-2 : ℝ), -1, 1, 2} : Set ℝ).Finite := by simp
      filter_upwards [compl_mem_ae_iff.mpr (hfin_set.measure_zero volume)] with x hx
      have hx' : x ≠ -2 ∧ x ≠ -1 ∧ x ≠ 1 ∧ x ≠ 2 := by simpa using hx
      by_cases h1 : x ∈ Ioo (-1 : ℝ) 1
      · have hφ_ev : φ =ᶠ[𝓝 x] id :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h1) fun y hy ↦ by
            have := abs_lt.mpr hy
            simp [φ, hf1_one y (by linarith), f2, min_eq_right hy.2.le, max_eq_right hy.1.le]
        have hψx : ψ x = 1 := by
          have := abs_lt.mpr h1
          dsimp [ψ]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [hφ_ev.fderiv_eq, fderiv_id,
          show (ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ) = LinearMap.id from rfl,
          LinearMap.trace_id, Module.finrank_self, Nat.cast_one, hψx, mul_one, mul_one,
          indicator_of_mem h1]
      · rw [indicator_of_notMem h1]
        rcases lt_or_gt_of_ne hx'.1 with hlt2 | hgt2
        · have h0 : ψ x = 0 := hzero_out 2 x (lt_abs.mpr (Or.inr (by linarith))); simp [h0]
        · rcases lt_or_gt_of_ne hx'.2.2.2 with hlt2' | hgt2'
          · rcases lt_or_gt_of_ne hx'.2.1 with hm1 | hp1
            · have hfd : fderiv ℝ φ x = 0 :=
                  hconst (c := -1) isOpen_Ioo ⟨hgt2, hm1⟩ fun y hy ↦ by
                have hf2y : f2 y = -1 := by
                  dsimp [f2]
                  rw [min_eq_right (by linarith [hy.2]), max_eq_left (by linarith [hy.2])]
                simp [φ, hf1_one y (abs_lt.mpr ⟨hy.1, by linarith [hy.2]⟩), hf2y]
              simp [hfd]
            · have hp1' : 1 < x := (lt_or_gt_of_ne hx'.2.2.1).resolve_left fun h ↦ h1 ⟨hp1, h⟩
              have hfd : fderiv ℝ φ x = 0 :=
                  hconst (c := 1) isOpen_Ioo ⟨hp1', hlt2'⟩ fun y hy ↦ by
                have hf2y : f2 y = 1 := by
                  dsimp [f2]; rw [min_eq_left hy.1.le, max_eq_right (by norm_num)]
                simp [φ, hf1_one y (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩), hf2y]
              simp [hfd]
          · have h0 : ψ x = 0 := hzero_out 2 x (lt_abs.mpr (Or.inl hgt2')); simp [h0]
    have hint_eq :
        ∫ x, LinearMap.trace ℝ ℝ (fderiv ℝ φ x : ℝ →ₗ[ℝ] ℝ) * (ψ x * (1 : ℝ)) ∂volume = 2 := by
      rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioo, setIntegral_const,
        smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo]; norm_num
    calc (2 : ℝ≥0∞) = ENNReal.ofReal (∫ x, LinearMap.trace ℝ ℝ (fderiv ℝ φ x : ℝ →ₗ[ℝ] ℝ) *
          (ψ x * (1 : ℝ)) ∂volume) := by rw [hint_eq]; norm_num
      _ ≤ weightedTotalVariationLip volume (⊤ : Opens ℝ) 1 (fun x ↦ ψ x * (1 : ℝ)) :=
          le_weightedTotalVariationLip hφ_lip (hsupp_sub 3).mul_right (subset_univ _) hφw
      _ = TauCeti.totalVariationOn volume (⊤ : Opens ℝ) (fun x ↦ ψ x * (1 : ℝ)) :=
          (totalVariationOn_eq_iSup_lipschitzWith
            ((hψ.continuous.mul continuous_const).locallyIntegrable.locallyIntegrableOn _)).symm
  exact ⟨le_antisymm (h_le.trans h_rhs_le) h_lhs_ge, le_antisymm h_rhs_le (h_lhs_ge.trans h_le)⟩

end SharpnessWitness

end MeasureTheory
