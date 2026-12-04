module

public import PaperLib.Statistics.KernelMethod.RKHSInterop.AronszajnKernelBridge
public import PaperLib.Analysis.PositiveDefinite.CompactAbelianMercer
public import PaperLib.Analysis.PositiveDefinite.MercerEigenfamily
public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import PaperLib.Analysis.PositiveDefinite.KernelMeanEmbedding
public import PaperLib.Analysis.PositiveDefinite.CharacteristicKernel

/-!
# Mercer Spectral Feature Maps, Kanagawa–Driscoll GP Variance Duality, and Characteristic MMD

This module develops the cross-stack interoperability bridges connecting Mercer spectral expansions,
Gaussian-process posterior predictive variance, worst-case reproducing kernel Hilbert space (RKHS)
approximation error, and kernel maximum mean discrepancy (MMD):

1. **Universal RKHS-to-feature-space isometry and Mercer `ℓ²` feature maps**: constructs the unique
   linear isometry `rkhsFeatureIsometry : H →ₗᵢ[𝕜] E` sending `RKHS.kerFun H x 1 ↦ Φ x` for any
   complete feature realization `⟪Φ x, Φ y⟫_𝕜 = K x y`, builds the Mercer sequence-space feature map
   `mercerFeatureMap : X → lp (fun _ : ι ↦ ℝ) 2` with coordinates `√(ν i) * φ i x`, and bridges both
   compact-abelian Pontryagin Mercer expansions (`CompactAbelianMercer`) and compact-space Mercer
   eigenfamilies (`MercerEigenfamily`) into `ℓ²` and `IsCovarianceKernel`.
2. **Exact Kanagawa–Driscoll Gaussian-process variance / RKHS worst-case error duality**:
   - In the noisy / ridge-regularized regime (`lam ≠ 0`), proves that for every linear predictor
     weight vector `u : ι → ℝ`, the squared worst-case error `rkhsRegWorstCaseErrorSq H Z lam u x`
     over the joint unit ball `{ (f, ξ) | ‖f‖² + ‖ξ‖² ≤ 1 }` equals
     `‖kerFun H x 1 - ∑ i, u i • kerFun H (Z i) 1‖² + lam² ‖u‖₂²`, decomposes quadratically around
     `ProbabilityTheory.gpDualWeights`, and attains its strict global minimum over `u : ι → ℝ` at
     the Gaussian-process posterior variance `ProbabilityTheory.gpRegVar k Z lam x`
     (`gpPosteriorVariance_eq_rkhsWorstCaseError`).
   - In the noiseless interpolation regime, proves that the squared worst-case interpolation error
     `rkhsInterpWorstCaseErrorSq H Z x` over the RKHS unit ball equals the squared worst-case
     evaluation `rkhsNullDesignWorstCaseSq H Z x` over unit-ball functions vanishing on `Z`, and
     equals `gpInterpVar k Z x = k(x, x) - k_Z(x)ᵀ K_{ZZ}⁻¹ k_Z(x)` whenever `K_{ZZ}` is positive
     definite.
3. **Energy-style signed-measure quadratic form, RKHS unit-ball IPM, and characteristic metricity**:
   identifies `RKHS.mmd H P Q ^ 2` with `MeasureTheory.SignedMeasure.kernelQuadForm k` on
   `P.toSignedMeasure - Q.toSignedMeasure`, proves the exact equivalence
   `mmd_metric_iff_characteristicKernel` between MMD metricity on `ProbabilityMeasure X` and
   `MeasureTheory.SignedMeasure.IsCharacteristicKernel k`, and packages the induced metric space
   `characteristicMMDMetricSpace`.

All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.RKHS.RKHSInterop.rkhsFeatureIsometry`, `PaperLib.RKHS.RKHSInterop.mercerFeatureMap`,
  `PaperLib.RKHS.RKHSInterop.mercerRKHSIsometry`,
  `PaperLib.RKHS.RKHSInterop.compactAbelianMercer_rkhsIsometry`,
  `PaperLib.RKHS.RKHSInterop.mercerEigenfamily_rkhsIsometry`.
* `PaperLib.RKHS.RKHSInterop.rkhsRegWorstCaseErrorSq`,
  `PaperLib.RKHS.RKHSInterop.gpPosteriorVariance_eq_rkhsWorstCaseError`,
  `PaperLib.RKHS.RKHSInterop.gpInterpVar`,
  `PaperLib.RKHS.RKHSInterop.rkhsInterpWorstCaseErrorSq`,
  `PaperLib.RKHS.RKHSInterop.rkhsNullDesignWorstCaseSq`,
  `PaperLib.RKHS.RKHSInterop.gpInterpVar_eq_rkhsInterpWorstCaseErrorSq`.
* `PaperLib.RKHS.RKHSInterop.mmd_sq_eq_signedMeasure_kernelQuadForm`,
  `PaperLib.RKHS.RKHSInterop.mmd_ipm_energy_duality`,
  `PaperLib.RKHS.RKHSInterop.mmd_metric_iff_characteristicKernel`,
  `PaperLib.RKHS.RKHSInterop.characteristicMMDMetricSpace`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace PaperLib.RKHS.RKHSInterop

/-! ### 1. Universal RKHS feature-map isometry and Mercer `ℓ²` feature embeddings -/

section MercerFeatureBridge

private lemma kerFun_one_span_dense {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] :
    (Submodule.span 𝕜 (Set.range fun x : X ↦ RKHS.kerFun H x 1)).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← RKHS.kerFun_dense (H := H)]
  apply Submodule.topologicalClosure_mono
  rw [Submodule.span_le]
  rintro _ ⟨x, v, rfl⟩
  have hv : RKHS.kerFun H x v = v • RKHS.kerFun H x 1 := by
    simpa using (RKHS.kerFun H x).map_smul v (1 : 𝕜)
  rw [hv]
  exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)

/-- **Universal feature-space linear isometry out of a scalar RKHS.**
Given any complete scalar RKHS `H` over `𝕜` with kernel `K` (`RKHS.kernel H x y 1 = K x y`) and any
complete inner-product space `E` equipped with a feature map `Φ : X → E` satisfying
`⟪Φ x, Φ y⟫_𝕜 = K x y`, there is a canonical linear isometry `H →ₗᵢ[𝕜] E` mapping each kernel
section `RKHS.kerFun H x 1` to `Φ x`. -/
def rkhsFeatureIsometry {𝕜 X H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {K : X → X → 𝕜} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y)
    (Φ : X → E) (hΦ : ∀ x y : X, ⟪Φ x, Φ y⟫_𝕜 = K x y) :
    H →ₗᵢ[𝕜] E :=
  let hpsd : Matrix.PosSemidef K := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1
  let hinner : ∀ x y : X, ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_𝕜 = K x y :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2
  let eH : hpsd.KolmogorovSpace ≃ₗᵢ[𝕜] H :=
    hpsd.kolmogorovEquiv (fun x : X ↦ RKHS.kerFun H x 1) hinner kerFun_one_span_dense
  (hpsd.kolmogorovIsometry Φ hΦ).comp eH.symm.toLinearIsometry

/-- `rkhsFeatureIsometry` maps each scalar kernel section `RKHS.kerFun H x 1` to `Φ x`. -/
@[simp, grind =]
theorem rkhsFeatureIsometry_kerFun_one {𝕜 X H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {K : X → X → 𝕜} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y)
    (Φ : X → E) (hΦ : ∀ x y : X, ⟪Φ x, Φ y⟫_𝕜 = K x y) (x : X) :
    rkhsFeatureIsometry hker Φ hΦ (RKHS.kerFun H x 1) = Φ x := by
  let hpsd : Matrix.PosSemidef K := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1
  let hinner : ∀ a b : X, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_𝕜 = K a b :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).2
  let eH : hpsd.KolmogorovSpace ≃ₗᵢ[𝕜] H :=
    hpsd.kolmogorovEquiv (fun a : X ↦ RKHS.kerFun H a 1) hinner kerFun_one_span_dense
  have heH : eH (hpsd.kolmogorovFeature x) = RKHS.kerFun H x 1 :=
    hpsd.kolmogorovEquiv_apply (fun a : X ↦ RKHS.kerFun H a 1) hinner kerFun_one_span_dense x
  have hsymm : eH.symm (RKHS.kerFun H x 1) = hpsd.kolmogorovFeature x := by
    rw [← heH, eH.symm_apply_apply]
  change hpsd.kolmogorovIsometry Φ hΦ (eH.symm (RKHS.kerFun H x 1)) = Φ x
  rw [hsymm, hpsd.kolmogorovIsometry_apply]

/-- Uniqueness of `rkhsFeatureIsometry`: any linear isometry `T : H →ₗᵢ[𝕜] E` sending
`RKHS.kerFun H x 1` to `Φ x` for all `x : X` equals `rkhsFeatureIsometry hker Φ hΦ`. -/
theorem rkhsFeatureIsometry_unique {𝕜 X H E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {K : X → X → 𝕜} (hker : ∀ x y : X, RKHS.kernel H x y 1 = K x y)
    (Φ : X → E) (hΦ : ∀ x y : X, ⟪Φ x, Φ y⟫_𝕜 = K x y)
    (T : H →ₗᵢ[𝕜] E) (hT : ∀ x : X, T (RKHS.kerFun H x 1) = Φ x) :
    T = rkhsFeatureIsometry hker Φ hΦ := by
  let S : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range fun x : X ↦ RKHS.kerFun H x 1)
  let L₁ : H →L[𝕜] E := T.toContinuousLinearMap
  let L₂ : H →L[𝕜] E := (rkhsFeatureIsometry hker Φ hΦ).toContinuousLinearMap
  have heq_on : Set.EqOn L₁ L₂ (S : Set H) := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨x, rfl⟩
      change T (RKHS.kerFun H x 1) = rkhsFeatureIsometry hker Φ hΦ (RKHS.kerFun H x 1)
      rw [hT x, rkhsFeatureIsometry_kerFun_one]
    · exact map_zero L₁ |>.trans (map_zero L₂).symm
    · intro a b _ _ ha hb
      rw [map_add, map_add, ha, hb]
    · intro c a _ ha
      rw [map_smul, map_smul, ha]
  have hd : Dense (S : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact kerFun_one_span_dense
  have hfn := Continuous.ext_on hd L₁.continuous L₂.continuous heq_on
  ext f
  exact congrFun hfn f

/-- Every pointwise Mercer expansion `HasSum (fun i ↦ ν i * (φ i x * φ i y)) (k x y)` with `ν i ≥ 0`
induces a square-summable feature vector `i ↦ √(ν i) * φ i x` in `ℓ²(ι)`. -/
theorem memℓp_mercerFeature {ι X : Type*} {ν : ι → ℝ} (hν : ∀ i : ι, 0 ≤ ν i)
    {φ : ι → X → ℝ} {k : X → X → ℝ}
    (hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (k x y)) (x : X) :
    Memℓp (fun i : ι ↦ Real.sqrt (ν i) * φ i x) 2 := by
  apply memℓp_gen
  have hsum : Summable (fun i : ι ↦ ν i * (φ i x * φ i x)) := (hmercer x x).summable
  refine hsum.congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two]
  rw [sq_abs, mul_pow, Real.sq_sqrt (hν i), sq]

/-- Canonical Mercer `ℓ²(ι)` feature map `x ↦ (√(ν i) * φ i x)_{i ∈ ι}` associated with a
pointwise Mercer expansion `k(x, y) = ∑' i, ν i * (φ i x * φ i y)`. -/
def mercerFeatureMap {ι X : Type*} {ν : ι → ℝ} (hν : ∀ i : ι, 0 ≤ ν i)
    {φ : ι → X → ℝ} {k : X → X → ℝ}
    (hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (k x y)) (x : X) :
    lp (fun _ : ι ↦ ℝ) 2 :=
  ⟨fun i : ι ↦ Real.sqrt (ν i) * φ i x, memℓp_mercerFeature hν hmercer x⟩

/-- Coordinate evaluation of `mercerFeatureMap`. -/
@[simp, grind =]
theorem mercerFeatureMap_apply {ι X : Type*} {ν : ι → ℝ} (hν : ∀ i : ι, 0 ≤ ν i)
    {φ : ι → X → ℝ} {k : X → X → ℝ}
    (hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (k x y))
    (x : X) (i : ι) :
    mercerFeatureMap hν hmercer x i = Real.sqrt (ν i) * φ i x := by
  rw [mercerFeatureMap]

/-- The `ℓ²(ι)` inner product of `mercerFeatureMap` recovers the kernel `k(x, y)`. -/
theorem inner_mercerFeatureMap_eq_kernel {ι X : Type*} {ν : ι → ℝ} (hν : ∀ i : ι, 0 ≤ ν i)
    {φ : ι → X → ℝ} {k : X → X → ℝ}
    (hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (k x y)) (x y : X) :
    ⟪mercerFeatureMap hν hmercer x, mercerFeatureMap hν hmercer y⟫_ℝ = k x y := by
  rw [lp.inner_eq_tsum]
  have hterm : (fun i : ι ↦ ⟪mercerFeatureMap hν hmercer x i,
      mercerFeatureMap hν hmercer y i⟫_ℝ) =
      fun i : ι ↦ ν i * (φ i x * φ i y) := by
    ext i
    rw [mercerFeatureMap_apply, mercerFeatureMap_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    calc (Real.sqrt (ν i) * φ i y) * (Real.sqrt (ν i) * φ i x)
        = (Real.sqrt (ν i) * Real.sqrt (ν i)) * (φ i x * φ i y) := by ring
      _ = ν i * (φ i x * φ i y) := by rw [Real.mul_self_sqrt (hν i)]
  rw [hterm, (hmercer x y).tsum_eq]

/-- Squared `ℓ²(ι)` norm of `mercerFeatureMap` at `x` equals `k(x, x)`. -/
theorem norm_mercerFeatureMap_sq {ι X : Type*} {ν : ι → ℝ} (hν : ∀ i : ι, 0 ≤ ν i)
    {φ : ι → X → ℝ} {k : X → X → ℝ}
    (hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (k x y)) (x : X) :
    ‖mercerFeatureMap hν hmercer x‖ ^ 2 = k x x := by
  rw [← real_inner_self_eq_norm_sq, inner_mercerFeatureMap_eq_kernel]

/-- Any kernel admitting a nonnegative pointwise Mercer expansion is a Gaussian-process covariance
kernel. -/
theorem isCovarianceKernel_of_mercerHasSum {ι X : Type*} {ν : ι → ℝ} (hν : ∀ i : ι, 0 ≤ ν i)
    {φ : ι → X → ℝ} {k : X → X → ℝ}
    (hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (k x y)) :
    ProbabilityTheory.IsCovarianceKernel k := by
  rw [isCovarianceKernel_iff_posSemidef]
  exact TauCeti.posSemidef_of_inner_eq (inner_mercerFeatureMap_eq_kernel hν hmercer)

/-- Canonical linear isometry `H →ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2` embedding any real scalar RKHS `H`
with reproducing kernel `k` into `ℓ²(ι)` along a Mercer spectral expansion of `k`. -/
def mercerRKHSIsometry {ι X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    {ν : ι → ℝ} (hν : ∀ i : ι, 0 ≤ ν i) {φ : ι → X → ℝ}
    (hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (k x y)) :
    H →ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  rkhsFeatureIsometry hker (mercerFeatureMap hν hmercer)
    (inner_mercerFeatureMap_eq_kernel hν hmercer)

/-- `mercerRKHSIsometry` maps each kernel section `RKHS.kerFun H x 1` to the Mercer `ℓ²(ι)`
feature vector `mercerFeatureMap hν hmercer x`. -/
@[simp, grind =]
theorem mercerRKHSIsometry_kerFun_one {ι X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    {ν : ι → ℝ} (hν : ∀ i : ι, 0 ≤ ν i) {φ : ι → X → ℝ}
    (hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (k x y)) (x : X) :
    mercerRKHSIsometry hker hν hmercer (RKHS.kerFun H x 1) = mercerFeatureMap hν hmercer x :=
  rkhsFeatureIsometry_kerFun_one hker _ _ x

/-- **Compact-abelian Pontryagin–Mercer RKHS isometry bridge**: on a second-countable compact
abelian topological group `G` with normalized Haar probability measure `μ`, any continuous
translation-invariant positive-semidefinite kernel `k : G → G → ℝ` embeds its scalar RKHS `H`
isometrically into `ℓ²(PontryaginDual.RealCharIndex G)` via `compactAbelianEigenvalue μ k` and
`PontryaginDual.realCharFun`. -/
theorem compactAbelianMercer_rkhsIsometry {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H G ℝ] {k : G → G → ℝ} (hk_cont : Continuous (Function.uncurry k))
    (hk_psd : Matrix.PosSemidef k) (hk_trans : ∀ x y z : G, k (x + z) (y + z) = k x y)
    (hker : ∀ x y : G, RKHS.kernel H x y 1 = k x y) :
    ∃ T : H →ₗᵢ[ℝ] lp (fun _ : PontryaginDual.RealCharIndex G ↦ ℝ) 2,
      ∀ x : G, ∀ i : PontryaginDual.RealCharIndex G,
        T (RKHS.kerFun H x 1) i =
          Real.sqrt (MeasureTheory.compactAbelianEigenvalue μ k i) *
            PontryaginDual.realCharFun i x := by
  have hν : ∀ i : PontryaginDual.RealCharIndex G,
      0 ≤ MeasureTheory.compactAbelianEigenvalue μ k i :=
    MeasureTheory.compactAbelianEigenvalue_nonneg μ hk_cont hk_psd hk_trans
  have hmercer : ∀ x y : G,
      HasSum (fun i : PontryaginDual.RealCharIndex G ↦
        MeasureTheory.compactAbelianEigenvalue μ k i *
          (PontryaginDual.realCharFun i x * PontryaginDual.realCharFun i y)) (k x y) := by
    intro x y
    simpa [mul_assoc] using
      MeasureTheory.hasSum_compactAbelian_mercer μ hk_cont hk_psd hk_trans x y
  refine ⟨mercerRKHSIsometry hker hν hmercer, fun x i ↦ ?_⟩
  rw [mercerRKHSIsometry_kerFun_one, mercerFeatureMap_apply]

/-- **General compact-metric Mercer eigenfamily RKHS isometry bridge**: for any continuous positive
semidefinite kernel `K : C(X × X, ℝ)` on a compact metric space `(X, μ)` with open-positive finite
Borel measure `μ`, its countable Mercer eigenfamily embeds any scalar RKHS `H` of `K`
isometrically into `ℓ²(ι)`. -/
theorem mercerEigenfamily_rkhsIsometry.{u, v} {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {K : C(X × X, ℝ)}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = K (x, y)) :
    ∃ (ι : Type u) (_ : Countable ι) (ν : ι → ℝ) (φ : ι → C(X, ℝ))
      (T : H →ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2),
      (∀ i : ι, 0 < ν i) ∧
      Orthonormal ℝ (fun i : ι ↦ (φ i).toLp 2 μ ℝ) ∧
      (∀ x : X, ∀ i : ι, T (RKHS.kerFun H x 1) i = Real.sqrt (ν i) * φ i x) := by
  have hpsd_curry : Matrix.PosSemidef (fun x y : X ↦ K (x, y)) :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1
  have hK_psd : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef :=
    fun _ x ↦ hpsd_curry.submatrix x
  obtain ⟨ι, hcnt, ν, φ, hν_pos, horth, _, _, _, _, _, hhasSum⟩ :=
    MeasureTheory.exists_countable_mercer_expansion (μ := μ) hK_psd
  have hν_nonneg : ∀ i : ι, 0 ≤ ν i := fun i ↦ (hν_pos i).le
  have hmercer : ∀ x y : X, HasSum (fun i : ι ↦ ν i * (φ i x * φ i y)) (K (x, y)) := by
    intro x y
    simpa [mul_assoc] using hhasSum x y
  refine ⟨ι, hcnt, ν, φ, mercerRKHSIsometry hker hν_nonneg hmercer, hν_pos, horth, fun x i ↦ ?_⟩
  rw [mercerRKHSIsometry_kerFun_one, mercerFeatureMap_apply]

end MercerFeatureBridge

/-! ### 2. Kanagawa–Driscoll duality: GP posterior variance vs worst-case RKHS error -/

section KanagawaDriscollDuality

variable {X ι : Type*}

section RegularizedErrorNorm

variable [Fintype ι]

/-- Squared worst-case regularized linear prediction error at `x : X` for candidate weights
`u : ι → ℝ` and noise level `lam : ℝ`, taken over the joint RKHS-and-noise unit ball
`{ (f, ξ) : H × EuclideanSpace ℝ ι | ‖f‖ ^ 2 + ‖ξ‖ ^ 2 ≤ 1 }`. -/
def rkhsRegWorstCaseErrorSq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (Z : ι → X) (lam : ℝ) (u : ι → ℝ) (x : X) : ℝ :=
  sSup ((fun p : H × EuclideanSpace ℝ ι ↦
    (p.1 x - ∑ i : ι, u i * p.1 (Z i) - lam * ∑ i : ι, u i * p.2 i) ^ 2) ''
      {p : H × EuclideanSpace ℝ ι | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1})

/-- Unfolding formula for `rkhsRegWorstCaseErrorSq`. -/
theorem rkhsRegWorstCaseErrorSq_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (Z : ι → X) (lam : ℝ) (u : ι → ℝ) (x : X) :
    rkhsRegWorstCaseErrorSq H Z lam u x =
      sSup ((fun p : H × EuclideanSpace ℝ ι ↦
        (p.1 x - ∑ i : ι, u i * p.1 (Z i) - lam * ∑ i : ι, u i * p.2 i) ^ 2) ''
          {p : H × EuclideanSpace ℝ ι | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1}) := by
  rw [rkhsRegWorstCaseErrorSq]

private lemma linearError_eq_inner_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (Z : ι → X) (lam : ℝ) (u : ι → ℝ) (x : X) (p : H × EuclideanSpace ℝ ι) :
    p.1 x - ∑ i : ι, u i * p.1 (Z i) - lam * ∑ i : ι, u i * p.2 i =
      ⟪RKHS.kerFun H x 1 - ∑ i : ι, u i • RKHS.kerFun H (Z i) 1, p.1⟫_ℝ +
        ⟪WithLp.toLp 2 (fun i : ι ↦ -lam * u i), p.2⟫_ℝ := by
  have h1 : p.1 x = ⟪RKHS.kerFun H x 1, p.1⟫_ℝ :=
    (reproducingProperty_eval_apply p.1 x).symm
  have h2 : (∑ i : ι, u i * p.1 (Z i)) =
      ⟪∑ i : ι, u i • RKHS.kerFun H (Z i) 1, p.1⟫_ℝ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, reproducingProperty_eval_apply]
  have h3 : -lam * ∑ i : ι, u i * p.2 i =
      ⟪WithLp.toLp 2 (fun i : ι ↦ -lam * u i), p.2⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [inner_sub_left, ← h1, ← h2, sub_eq_add_neg (p.1 x - _), neg_mul_eq_neg_mul, h3]

private lemma sq_linearError_le_of_unitBall {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (Z : ι → X) (lam : ℝ) (u : ι → ℝ) (x : X) {p : H × EuclideanSpace ℝ ι}
    (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1) :
    (p.1 x - ∑ i : ι, u i * p.1 (Z i) - lam * ∑ i : ι, u i * p.2 i) ^ 2 ≤
      ‖RKHS.kerFun H x 1 - ∑ i : ι, u i • RKHS.kerFun H (Z i) 1‖ ^ 2 +
        lam ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
  set r : H := RKHS.kerFun H x 1 - ∑ i : ι, u i • RKHS.kerFun H (Z i) 1
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i : ι ↦ -lam * u i)
  have hv_norm : ‖v‖ ^ 2 = lam ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
    have hv_eq : v = (-lam) • WithLp.toLp 2 u := by
      ext i
      simp [v]
    rw [hv_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  rw [linearError_eq_inner_sum Z lam u x p, ← hv_norm]
  have hcs1 : |⟪r, p.1⟫_ℝ| ≤ ‖r‖ * ‖p.1‖ := abs_real_inner_le_norm r p.1
  have hcs2 : |⟪v, p.2⟫_ℝ| ≤ ‖v‖ * ‖p.2‖ := abs_real_inner_le_norm v p.2
  have habs : |⟪r, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ| ≤ ‖r‖ * ‖p.1‖ + ‖v‖ * ‖p.2‖ :=
    (abs_add_le _ _).trans (add_le_add hcs1 hcs2)
  have hsq1 : (⟪r, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ) ^ 2 ≤ (‖r‖ * ‖p.1‖ + ‖v‖ * ‖p.2‖) ^ 2 := by
    rw [← sq_abs (⟪r, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs_two : (‖r‖ * ‖p.1‖ + ‖v‖ * ‖p.2‖) ^ 2 ≤
      (‖r‖ ^ 2 + ‖v‖ ^ 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    nlinarith [sq_nonneg (‖r‖ * ‖p.2‖ - ‖v‖ * ‖p.1‖)]
  have hnonneg : 0 ≤ ‖r‖ ^ 2 + ‖v‖ ^ 2 := by positivity
  calc (⟪r, p.1⟫_ℝ + ⟪v, p.2⟫_ℝ) ^ 2
      ≤ (‖r‖ * ‖p.1‖ + ‖v‖ * ‖p.2‖) ^ 2 := hsq1
    _ ≤ (‖r‖ ^ 2 + ‖v‖ ^ 2) * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := hcs_two
    _ ≤ (‖r‖ ^ 2 + ‖v‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left hp hnonneg
    _ = ‖r‖ ^ 2 + ‖v‖ ^ 2 := mul_one _

/-- The supremum set defining `rkhsRegWorstCaseErrorSq` is bounded above in `ℝ`. -/
theorem bddAbove_rkhsRegWorstCaseErrorSq_image {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (Z : ι → X) (lam : ℝ) (u : ι → ℝ) (x : X) :
    BddAbove ((fun p : H × EuclideanSpace ℝ ι ↦
      (p.1 x - ∑ i : ι, u i * p.1 (Z i) - lam * ∑ i : ι, u i * p.2 i) ^ 2) ''
        {p : H × EuclideanSpace ℝ ι | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1}) := by
  refine ⟨‖RKHS.kerFun H x 1 - ∑ i : ι, u i • RKHS.kerFun H (Z i) 1‖ ^ 2 +
    lam ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact sq_linearError_le_of_unitBall Z lam u x hp

/-- Exact Hilbert-norm evaluation of `rkhsRegWorstCaseErrorSq` for any weight vector `u : ι → ℝ`:
`rkhsRegWorstCaseErrorSq H Z lam u x = ‖kerFun H x 1 - ∑ i, u i • kerFun H (Z i) 1‖² + lam² ‖u‖₂²`.
-/
theorem rkhsRegWorstCaseErrorSq_eq_norm_sq_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (Z : ι → X) (lam : ℝ) (u : ι → ℝ) (x : X) :
    rkhsRegWorstCaseErrorSq H Z lam u x =
      ‖RKHS.kerFun H x 1 - ∑ i : ι, u i • RKHS.kerFun H (Z i) 1‖ ^ 2 +
        lam ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
  let r : H := RKHS.kerFun H x 1 - ∑ i : ι, u i • RKHS.kerFun H (Z i) 1
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i : ι ↦ -lam * u i)
  have hv_norm : ‖v‖ ^ 2 = lam ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
    have hv_eq : v = (-lam) • WithLp.toLp 2 u := by ext i; simp [v]
    rw [hv_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  let M : ℝ := ‖r‖ ^ 2 + lam ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2
  rw [rkhsRegWorstCaseErrorSq_def]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · by_cases hM : M = 0
    · refine ⟨(0, 0), by simp, ?_⟩
      dsimp only
      rw [linearError_eq_inner_sum Z lam u x (0, 0)]
      change (⟪r, 0⟫_ℝ + ⟪v, 0⟫_ℝ) ^ 2 = M
      rw [hM]
      simp
    · have hM_pos : 0 < M := lt_of_le_of_ne (by positivity) (Ne.symm hM)
      let c : ℝ := Real.sqrt M
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hM_pos
      have hc_sq : c ^ 2 = M := Real.sq_sqrt hM_pos.le
      let p₀ : H × EuclideanSpace ℝ ι := (c⁻¹ • r, c⁻¹ • v)
      refine ⟨p₀, ?_, ?_⟩
      · change ‖c⁻¹ • r‖ ^ 2 + ‖c⁻¹ • v‖ ^ 2 ≤ 1
        have hsum_M : ‖r‖ ^ 2 + ‖v‖ ^ 2 = c ^ 2 := by
          rw [hv_norm, hc_sq]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← mul_add,
          hsum_M, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne')]
      · dsimp only
        rw [linearError_eq_inner_sum Z lam u x p₀]
        change (⟪r, c⁻¹ • r⟫_ℝ + ⟪v, c⁻¹ • v⟫_ℝ) ^ 2 = M
        have hsum_M : ‖r‖ ^ 2 + ‖v‖ ^ 2 = c ^ 2 := by
          rw [hv_norm, hc_sq]
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, ← mul_add, hsum_M, sq c,
          inv_mul_cancel_left₀ hc_pos.ne', hc_sq]
  · rintro _ ⟨p, hp, rfl⟩
    exact sq_linearError_le_of_unitBall Z lam u x hp

/-- The range of `u ↦ rkhsRegWorstCaseErrorSq H Z lam u x` is bounded below in `ℝ`. -/
theorem bddBelow_range_rkhsRegWorstCaseErrorSq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (Z : ι → X) (lam : ℝ) (x : X) :
    BddBelow (Set.range fun u : ι → ℝ ↦ rkhsRegWorstCaseErrorSq H Z lam u x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [rkhsRegWorstCaseErrorSq_eq_norm_sq_add]
  positivity

end RegularizedErrorNorm

section RegularizedDuality

variable [Fintype ι] [DecidableEq ι]

/-- Exact quadratic excess decomposition of `rkhsRegWorstCaseErrorSq` around the Gaussian-process
dual weight vector `w = ProbabilityTheory.gpDualWeights k Z lam x` (`lam ≠ 0`). -/
theorem rkhsRegWorstCaseErrorSq_eq_gpRegVar_add_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : ∀ a b : X, RKHS.kernel H a b 1 = k a b) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (u : ι → ℝ) (x : X) :
    let w := ProbabilityTheory.gpDualWeights k Z lam x
    rkhsRegWorstCaseErrorSq H Z lam u x =
      ProbabilityTheory.gpRegVar k Z lam x +
        (u - w) ⬝ᵥ (ProbabilityTheory.regKernelGram k Z lam *ᵥ (u - w)) := by
  intro w
  have hk_pos := TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk
  have hk_inner : ∀ a b : X, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k a b := hk_pos.2
  have hk_symm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using hk_pos.1.isHermitian.apply b a
  have hvar := ProbabilityTheory.gpRegVar_eq_norm_sq_add_rkhs hk Z hlam x
  dsimp only at hvar
  rw [rkhsRegWorstCaseErrorSq_eq_norm_sq_add, hvar]
  have hexpand : ∀ a : ι → ℝ,
      ‖RKHS.kerFun H x 1 - ∑ i : ι, a i • RKHS.kerFun H (Z i) 1‖ ^ 2 +
        lam ^ 2 * ‖WithLp.toLp 2 a‖ ^ 2 =
      k x x - 2 * (a ⬝ᵥ ProbabilityTheory.kernelVec k Z x) +
        a ⬝ᵥ (ProbabilityTheory.regKernelGram k Z lam *ᵥ a) := by
    intro a
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp only [inner_sub_left, inner_sub_right, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, hk_inner, Finset.sum_sub_distrib, Real.norm_eq_abs, sq_abs]
    have hs1 : (∑ i : ι, a i * k x (Z i)) = a ⬝ᵥ ProbabilityTheory.kernelVec k Z x := by
      simp [dotProduct, ProbabilityTheory.kernelVec_apply, hk_symm x]
    have hs2 : (∑ i : ι, a i * k (Z i) x) = a ⬝ᵥ ProbabilityTheory.kernelVec k Z x := by
      simp [dotProduct, ProbabilityTheory.kernelVec_apply]
    have hs3 : (∑ i : ι, ∑ j : ι, a i * (a j * k (Z j) (Z i))) + lam ^ 2 * ∑ i : ι, a i ^ 2 =
        a ⬝ᵥ (ProbabilityTheory.regKernelGram k Z lam *ᵥ a) := by
      rw [ProbabilityTheory.regKernelGram_def, ProbabilityTheory.nuggetMatrix_def,
        Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      congr 1
      · rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, ProbabilityTheory.kernelGram_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      · simp [dotProduct, sq]
    linarith [hs1, hs2, hs3]
  rw [hexpand u, hexpand w]
  set A := ProbabilityTheory.regKernelGram k Z lam
  have hAw : A *ᵥ w = ProbabilityTheory.kernelVec k Z x :=
    ProbabilityTheory.regKernelGram_mulVec_gpDualWeights hk_pos.1 Z hlam x
  have hAsymm : Aᵀ = A := (ProbabilityTheory.isSymm_regKernelGram hk_symm Z lam).eq
  have hquad_diff : (u - w) ⬝ᵥ (A *ᵥ (u - w)) =
      u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ ProbabilityTheory.kernelVec k Z x) +
        w ⬝ᵥ ProbabilityTheory.kernelVec k Z x := by
    have hwu : w ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ w) := by
      calc w ⬝ᵥ (A *ᵥ u) = (w ᵥ* A) ⬝ᵥ u := Matrix.dotProduct_mulVec w A u
        _ = (Aᵀ *ᵥ w) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
        _ = u ⬝ᵥ (A *ᵥ w) := by rw [hAsymm, dotProduct_comm]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hwu, hAw]
    ring
  have hwAw : w ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ ProbabilityTheory.kernelVec k Z x := by rw [hAw]
  linarith [hquad_diff, hwAw]

/-- **Kanagawa–Driscoll Gaussian-process variance and RKHS worst-case error duality.**
For any complete real scalar RKHS `H` with reproducing kernel `k`, finite design `Z : ι → X`,
noise parameter `lam ≠ 0`, and query point `x : X`:
1. `ProbabilityTheory.gpRegVar k Z lam x` equals `rkhsRegWorstCaseErrorSq` evaluated at the GP dual
   weights `ProbabilityTheory.gpDualWeights k Z lam x`;
2. `ProbabilityTheory.gpRegVar k Z lam x` is the least element (`IsLeast` and `sInf`) of
   `rkhsRegWorstCaseErrorSq H Z lam u x` over all linear predictor weight vectors `u : ι → ℝ`. -/
theorem gpPosteriorVariance_eq_rkhsWorstCaseError {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : ∀ a b : X, RKHS.kernel H a b 1 = k a b) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (x : X) :
    ProbabilityTheory.gpRegVar k Z lam x =
        rkhsRegWorstCaseErrorSq H Z lam (ProbabilityTheory.gpDualWeights k Z lam x) x ∧
      IsLeast (Set.range fun u : ι → ℝ ↦ rkhsRegWorstCaseErrorSq H Z lam u x)
        (ProbabilityTheory.gpRegVar k Z lam x) ∧
      ProbabilityTheory.gpRegVar k Z lam x =
        sInf (Set.range fun u : ι → ℝ ↦ rkhsRegWorstCaseErrorSq H Z lam u x) := by
  have hk_psd : Matrix.PosSemidef k := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1
  have hreg_pd : (ProbabilityTheory.regKernelGram k Z lam).PosDef :=
    ProbabilityTheory.posDef_regKernelGram hk_psd Z hlam
  set w := ProbabilityTheory.gpDualWeights k Z lam x
  have hat_w : rkhsRegWorstCaseErrorSq H Z lam w x = ProbabilityTheory.gpRegVar k Z lam x := by
    have hq := rkhsRegWorstCaseErrorSq_eq_gpRegVar_add_quad hk Z hlam w x
    dsimp only at hq
    simpa [w] using hq
  have hisLeast : IsLeast (Set.range fun u : ι → ℝ ↦ rkhsRegWorstCaseErrorSq H Z lam u x)
      (ProbabilityTheory.gpRegVar k Z lam x) := by
    refine ⟨⟨w, hat_w⟩, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hq := rkhsRegWorstCaseErrorSq_eq_gpRegVar_add_quad hk Z hlam u x
    dsimp only at hq
    have hnonneg : 0 ≤ (u - w) ⬝ᵥ (ProbabilityTheory.regKernelGram k Z lam *ᵥ (u - w)) := by
      simpa using hreg_pd.posSemidef.dotProduct_mulVec_nonneg (u - w)
    linarith
  exact ⟨hat_w.symm, hisLeast, hisLeast.csInf_eq.symm⟩

/-- Strict uniqueness of the optimal linear predictor weights in Kanagawa–Driscoll duality:
`rkhsRegWorstCaseErrorSq H Z lam u x = gpRegVar k Z lam x` if and only if
`u = gpDualWeights k Z lam x`. -/
theorem rkhsRegWorstCaseErrorSq_eq_gpRegVar_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk : ∀ a b : X, RKHS.kernel H a b 1 = k a b) (Z : ι → X) {lam : ℝ} (hlam : lam ≠ 0)
    (u : ι → ℝ) (x : X) :
    rkhsRegWorstCaseErrorSq H Z lam u x = ProbabilityTheory.gpRegVar k Z lam x ↔
      u = ProbabilityTheory.gpDualWeights k Z lam x := by
  have hk_psd : Matrix.PosSemidef k := (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk).1
  have hreg_pd : (ProbabilityTheory.regKernelGram k Z lam).PosDef :=
    ProbabilityTheory.posDef_regKernelGram hk_psd Z hlam
  set w := ProbabilityTheory.gpDualWeights k Z lam x
  have hq := rkhsRegWorstCaseErrorSq_eq_gpRegVar_add_quad hk Z hlam u x
  dsimp only at hq
  rw [hq]
  constructor
  · intro heq
    have hzero : (u - w) ⬝ᵥ (ProbabilityTheory.regKernelGram k Z lam *ᵥ (u - w)) = 0 := by
      linarith
    have hsub_zero : u - w = 0 := by
      by_contra hne
      have hpos : 0 < star (u - w) ⬝ᵥ (ProbabilityTheory.regKernelGram k Z lam *ᵥ (u - w)) :=
        hreg_pd.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      linarith
    exact sub_eq_zero.mp hsub_zero
  · rintro rfl
    simp [w]

end RegularizedDuality

section NoiselessInterpolationDuality

/-- Noiseless Gaussian-process interpolation posterior variance
`k(x, x) - k_Z(x)ᵀ K_{ZZ}⁻¹ k_Z(x)` on a finite design `Z : ι → X`. -/
def gpInterpVar [Fintype ι] [DecidableEq ι] (k : X → X → ℝ) (Z : ι → X) (x : X) : ℝ :=
  k x x - ProbabilityTheory.kernelVec k Z x ⬝ᵥ
    ((ProbabilityTheory.kernelGram k Z Z)⁻¹ *ᵥ ProbabilityTheory.kernelVec k Z x)

/-- Unfolding formula for `gpInterpVar`. -/
theorem gpInterpVar_def [Fintype ι] [DecidableEq ι] (k : X → X → ℝ) (Z : ι → X) (x : X) :
    gpInterpVar k Z x =
      k x x - ProbabilityTheory.kernelVec k Z x ⬝ᵥ
        ((ProbabilityTheory.kernelGram k Z Z)⁻¹ *ᵥ ProbabilityTheory.kernelVec k Z x) := by
  rw [gpInterpVar]

/-- Squared worst-case minimum-norm RKHS interpolation error
`sup_{‖f‖ ≤ 1} (f(x) - (sampleProj H Z f)(x))²` on a finite design `Z : ι → X`. -/
def rkhsInterpWorstCaseErrorSq [Finite ι] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (Z : ι → X) (x : X) : ℝ :=
  sSup ((fun f : H ↦ (f x - RKHS.sampleProj H Z f x) ^ 2) '' Metric.closedBall (0 : H) 1)

/-- Unfolding formula for `rkhsInterpWorstCaseErrorSq`. -/
theorem rkhsInterpWorstCaseErrorSq_def [Finite ι] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (Z : ι → X) (x : X) :
    rkhsInterpWorstCaseErrorSq H Z x =
      sSup ((fun f : H ↦ (f x - RKHS.sampleProj H Z f x) ^ 2) '' Metric.closedBall (0 : H) 1) := by
  rw [rkhsInterpWorstCaseErrorSq]

/-- Squared worst-case evaluation `sup_{‖f‖ ≤ 1, f|_{Z} = 0} f(x)²` over unit-ball RKHS functions
vanishing on the design `Z : ι → X`. -/
def rkhsNullDesignWorstCaseSq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (Z : ι → X) (x : X) : ℝ :=
  sSup ((fun f : H ↦ (f x) ^ 2) '' {f : H | ‖f‖ ≤ 1 ∧ ∀ i : ι, f (Z i) = 0})

/-- Unfolding formula for `rkhsNullDesignWorstCaseSq`. -/
theorem rkhsNullDesignWorstCaseSq_def (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] (Z : ι → X) (x : X) :
    rkhsNullDesignWorstCaseSq H Z x =
      sSup ((fun f : H ↦ (f x) ^ 2) '' {f : H | ‖f‖ ≤ 1 ∧ ∀ i : ι, f (Z i) = 0}) := by
  rw [rkhsNullDesignWorstCaseSq]

private lemma interp_residual_inner_eq [Finite ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (Z : ι → X) (x : X) (f : H) :
    f x - RKHS.sampleProj H Z f x =
      ⟪RKHS.kerFun H x 1 - RKHS.sampleProj H Z (RKHS.kerFun H x 1), f⟫_ℝ := by
  rw [← reproducingProperty_eval_apply f x,
    ← reproducingProperty_eval_apply (RKHS.sampleProj H Z f) x,
    RKHS.sampleProj_def, RKHS.sampleProj_def, inner_sub_left]
  congr 1
  exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_starProjection (RKHS.sampleSubspace H Z))
    (RKHS.kerFun H x 1) f).symm

/-- `BddAbove` certificate for `rkhsInterpWorstCaseErrorSq`. -/
theorem bddAbove_rkhsInterpWorstCaseErrorSq_image [Finite ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (Z : ι → X) (x : X) :
    BddAbove ((fun f : H ↦ (f x - RKHS.sampleProj H Z f x) ^ 2) ''
      Metric.closedBall (0 : H) 1) := by
  let r : H := RKHS.kerFun H x 1 - RKHS.sampleProj H Z (RKHS.kerFun H x 1)
  refine ⟨‖r‖ ^ 2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  have hnorm : ‖f‖ ≤ 1 := by simpa using hf
  rw [interp_residual_inner_eq Z x f, ← sq_abs]
  have hcs : |⟪r, f⟫_ℝ| ≤ ‖r‖ :=
    (abs_real_inner_le_norm r f).trans (mul_le_of_le_one_right (norm_nonneg r) hnorm)
  exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- `BddAbove` certificate for `rkhsNullDesignWorstCaseSq`. -/
theorem bddAbove_rkhsNullDesignWorstCaseSq_image {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (Z : ι → X) (x : X) :
    BddAbove ((fun f : H ↦ (f x) ^ 2) '' {f : H | ‖f‖ ≤ 1 ∧ ∀ i : ι, f (Z i) = 0}) := by
  refine ⟨‖RKHS.kerFun H x 1‖ ^ 2, ?_⟩
  rintro _ ⟨f, ⟨hf, _⟩, rfl⟩
  dsimp only
  rw [← reproducingProperty_eval_apply f x, ← sq_abs]
  have hcs : |⟪RKHS.kerFun H x 1, f⟫_ℝ| ≤ ‖RKHS.kerFun H x 1‖ :=
    (abs_real_inner_le_norm _ f).trans (mul_le_of_le_one_right (norm_nonneg _) hf)
  exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- Exact projection-residual norm formula for `rkhsInterpWorstCaseErrorSq`:
`rkhsInterpWorstCaseErrorSq H Z x = ‖kerFun H x 1 - sampleProj H Z (kerFun H x 1)‖²`. -/
theorem rkhsInterpWorstCaseErrorSq_eq_norm_sub_sampleProj_sq [Finite ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (Z : ι → X) (x : X) :
    rkhsInterpWorstCaseErrorSq H Z x =
      ‖RKHS.kerFun H x 1 - RKHS.sampleProj H Z (RKHS.kerFun H x 1)‖ ^ 2 := by
  set r : H := RKHS.kerFun H x 1 - RKHS.sampleProj H Z (RKHS.kerFun H x 1)
  rw [rkhsInterpWorstCaseErrorSq_def]
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · by_cases hr : r = 0
    · refine ⟨(0 : H), by simp, ?_⟩
      dsimp only
      rw [interp_residual_inner_eq Z x (0 : H)]
      simp [hr]
    · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
      let f₀ : H := ‖r‖⁻¹ • r
      have hf₀_ball : f₀ ∈ Metric.closedBall (0 : H) 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right, f₀, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_norm, inv_mul_cancel₀ hr_pos.ne', le_refl]
      refine ⟨f₀, hf₀_ball, ?_⟩
      dsimp only
      rw [interp_residual_inner_eq Z x f₀]
      change ⟪r, ‖r‖⁻¹ • r⟫_ℝ ^ 2 = ‖r‖ ^ 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq ‖r‖,
        inv_mul_cancel_left₀ hr_pos.ne', ← sq]
  · rintro _ ⟨f, hf, rfl⟩
    dsimp only
    have hnorm : ‖f‖ ≤ 1 := by simpa using hf
    rw [interp_residual_inner_eq Z x f, ← sq_abs]
    have hcs : |⟪r, f⟫_ℝ| ≤ ‖r‖ :=
      (abs_real_inner_le_norm r f).trans (mul_le_of_le_one_right (norm_nonneg r) hnorm)
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

private lemma sampleProj_eq_zero_of_forall_apply_eq_zero [Finite ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {Z : ι → X} {f : H} (hf_null : ∀ i : ι, f (Z i) = 0) :
    RKHS.sampleProj H Z f = 0 := by
  have hmem_orth : f ∈ (RKHS.sampleSubspace H Z)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro g hg
    rw [RKHS.sampleSubspace_def] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩
      rw [reproducingProperty_eval_apply, hf_null i]
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [real_inner_smul_left, ha, mul_zero]
  rw [RKHS.sampleProj_def, Submodule.starProjection_apply_eq_zero_iff]
  exact hmem_orth

/-- Equivalence of worst-case minimum-norm interpolation error and worst-case null-design
unit-ball evaluation: `rkhsInterpWorstCaseErrorSq H Z x = rkhsNullDesignWorstCaseSq H Z x`. -/
theorem rkhsInterpWorstCaseErrorSq_eq_nullDesign [Finite ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (Z : ι → X) (x : X) :
    rkhsInterpWorstCaseErrorSq H Z x = rkhsNullDesignWorstCaseSq H Z x := by
  set r : H := RKHS.kerFun H x 1 - RKHS.sampleProj H Z (RKHS.kerFun H x 1)
  have hr_null : ∀ i : ι, r (Z i) = 0 := fun i ↦ by
    simp [r, RKHS.sampleProj_apply_sample]
  rw [rkhsInterpWorstCaseErrorSq_eq_norm_sub_sampleProj_sq, rkhsNullDesignWorstCaseSq_def]
  change ‖r‖ ^ 2 = sSup ((fun f : H ↦ (f x) ^ 2) '' {f : H | ‖f‖ ≤ 1 ∧ ∀ i : ι, f (Z i) = 0})
  symm
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · by_cases hr : r = 0
    · refine ⟨(0 : H), ⟨by simp, fun _ ↦ by simp⟩, ?_⟩
      simp [hr]
    · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
      let f₀ : H := ‖r‖⁻¹ • r
      have hf₀_norm : ‖f₀‖ ≤ 1 := by
        simp only [f₀, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hr_pos.ne', le_refl]
      have hf₀_null : ∀ i : ι, f₀ (Z i) = 0 := fun i ↦ by
        simp [f₀, hr_null i]
      refine ⟨f₀, ⟨hf₀_norm, hf₀_null⟩, ?_⟩
      dsimp only
      have hproj_f₀ : RKHS.sampleProj H Z f₀ = 0 :=
        sampleProj_eq_zero_of_forall_apply_eq_zero hf₀_null
      have heval : f₀ x = ⟪r, f₀⟫_ℝ := by
        have h := interp_residual_inner_eq Z x f₀
        simpa [hproj_f₀] using h
      rw [heval]
      change ⟪r, ‖r‖⁻¹ • r⟫_ℝ ^ 2 = ‖r‖ ^ 2
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq ‖r‖,
        inv_mul_cancel_left₀ hr_pos.ne', ← sq]
  · rintro _ ⟨f, ⟨hf_norm, hf_null⟩, rfl⟩
    dsimp only
    have hproj_zero : RKHS.sampleProj H Z f = 0 :=
      sampleProj_eq_zero_of_forall_apply_eq_zero hf_null
    have heq : f x = ⟪r, f⟫_ℝ := by
      have h := interp_residual_inner_eq Z x f
      simpa [hproj_zero] using h
    rw [heq, ← sq_abs]
    have hcs : |⟪r, f⟫_ℝ| ≤ ‖r‖ :=
      (abs_real_inner_le_norm r f).trans (mul_le_of_le_one_right (norm_nonneg r) hf_norm)
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- **Noiseless Kanagawa–Driscoll interpolation duality**: when the design Gram matrix
`K_{ZZ} = ProbabilityTheory.kernelGram k Z Z` is positive definite, the noiseless Gaussian-process
interpolation variance `gpInterpVar k Z x` equals both `rkhsInterpWorstCaseErrorSq H Z x` and
`rkhsNullDesignWorstCaseSq H Z x`. -/
theorem gpInterpVar_eq_rkhsInterpWorstCaseErrorSq [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hk : ∀ a b : X, RKHS.kernel H a b 1 = k a b)
    {Z : ι → X} (hGram : (ProbabilityTheory.kernelGram k Z Z).PosDef) (x : X) :
    gpInterpVar k Z x = rkhsInterpWorstCaseErrorSq H Z x ∧
      gpInterpVar k Z x = rkhsNullDesignWorstCaseSq H Z x := by
  have hk_pos := TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hk
  have hk_inner : ∀ a b : X, ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k a b := hk_pos.2
  have hk_symm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using hk_pos.1.isHermitian.apply b a
  let w₀ : ι → ℝ := (ProbabilityTheory.kernelGram k Z Z)⁻¹ *ᵥ ProbabilityTheory.kernelVec k Z x
  let g : H := ∑ i : ι, w₀ i • RKHS.kerFun H (Z i) 1
  have hKw₀ : ProbabilityTheory.kernelGram k Z Z *ᵥ w₀ = ProbabilityTheory.kernelVec k Z x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGram.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hg_mem : g ∈ RKHS.sampleSubspace H Z := by
    rw [RKHS.sampleSubspace_def]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (w₀ i) (Submodule.subset_span ⟨i, rfl⟩)
  have horth : RKHS.kerFun H x 1 - g ∈ (RKHS.sampleSubspace H Z)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro h hh
    rw [RKHS.sampleSubspace_def] at hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨j, rfl⟩
      rw [inner_sub_right, hk_inner, inner_sum]
      have hgj : (∑ i : ι, ⟪RKHS.kerFun H (Z j) 1, w₀ i • RKHS.kerFun H (Z i) 1⟫_ℝ) =
          (ProbabilityTheory.kernelGram k Z Z *ᵥ w₀) j := by
        simp only [real_inner_smul_right, hk_inner, Matrix.mulVec, dotProduct,
          ProbabilityTheory.kernelGram_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hgj, hKw₀, ProbabilityTheory.kernelVec_apply, sub_self]
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [real_inner_smul_left, ha, mul_zero]
  have hg_proj : RKHS.sampleProj H Z (RKHS.kerFun H x 1) = g := by
    rw [RKHS.sampleProj_def]
    have hzero : (RKHS.sampleSubspace H Z).starProjection (RKHS.kerFun H x 1 - g) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (RKHS.sampleSubspace H Z)).mpr horth
    have hg_fix : (RKHS.sampleSubspace H Z).starProjection g = g :=
      Submodule.starProjection_eq_self_iff.mpr hg_mem
    rw [map_sub, hg_fix, sub_eq_zero] at hzero
    exact hzero
  have hnorm_sq : ‖RKHS.kerFun H x 1 - g‖ ^ 2 = gpInterpVar k Z x := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [g, inner_sub_left, inner_sub_right, inner_sum, sum_inner, real_inner_smul_left,
      real_inner_smul_right, hk_inner, Finset.sum_sub_distrib]
    have hs1 : (∑ i : ι, w₀ i * k x (Z i)) = ProbabilityTheory.kernelVec k Z x ⬝ᵥ w₀ := by
      simp [dotProduct, ProbabilityTheory.kernelVec_apply, hk_symm x, mul_comm]
    have hs2 : (∑ i : ι, w₀ i * k (Z i) x) = ProbabilityTheory.kernelVec k Z x ⬝ᵥ w₀ := by
      simp [dotProduct, ProbabilityTheory.kernelVec_apply, mul_comm]
    have hs3 : (∑ i : ι, ∑ j : ι, w₀ i * (w₀ j * k (Z j) (Z i))) =
        ProbabilityTheory.kernelVec k Z x ⬝ᵥ w₀ := by
      have hmat : (∑ i : ι, ∑ j : ι, w₀ i * (w₀ j * k (Z j) (Z i))) =
          w₀ ⬝ᵥ (ProbabilityTheory.kernelGram k Z Z *ᵥ w₀) := by
        rw [Finset.sum_comm]
        simp only [dotProduct, Matrix.mulVec, ProbabilityTheory.kernelGram_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmat, hKw₀, dotProduct_comm]
    rw [gpInterpVar_def]
    dsimp only [w₀] at hs1 hs2 hs3
    linarith [hs1, hs2, hs3]
  have heq1 : gpInterpVar k Z x = rkhsInterpWorstCaseErrorSq H Z x := by
    rw [rkhsInterpWorstCaseErrorSq_eq_norm_sub_sampleProj_sq, hg_proj, hnorm_sq]
  exact ⟨heq1, heq1.trans (rkhsInterpWorstCaseErrorSq_eq_nullDesign Z x)⟩

end NoiselessInterpolationDuality

end KanagawaDriscollDuality

/-! ### 3. Energy-style kernel MMD, RKHS unit-ball IPM, and characteristic metricity -/

section CharacteristicMMDBridge

variable {X : Type*} [MeasurableSpace X]

private lemma integrable_featureMap_of_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (RKHS.featureMap H) μ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hμ : μ = 0 := Subsingleton.elim _ _
    rw [hμ]
    exact integrable_zero_measure
  · have hsm' : StronglyMeasurable (RKHS.featureMap H) := by
      have heq : RKHS.featureMap H = fun x : X ↦ RKHS.kerFun H x 1 := by
        ext x : 1
        exact RKHS.featureMap_def (H := H) x
      rwa [heq]
    refine Integrable.of_bound hsm'.aestronglyMeasurable (Real.sqrt C) ?_
    filter_upwards with x
    have hsq : ‖RKHS.featureMap H x‖ ^ 2 ≤ C := by
      rw [RKHS.norm_featureMap_sq, hker x x]
      exact (le_abs_self _).trans (hbdd x x)
    exact Real.le_sqrt_of_sq_le hsq

/-- Compatibility between `SignedMeasure.rkhsMeanEmbed` and `RKHS.meanEmbedding` via the Jordan
decomposition of a signed measure `s`:
`SignedMeasure.rkhsMeanEmbed H s = RKHS.meanEmbedding H j.posPart - RKHS.meanEmbedding H j.negPart`.
-/
theorem rkhsMeanEmbed_eq_sub_meanEmbedding {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (s : SignedMeasure X) :
    MeasureTheory.SignedMeasure.rkhsMeanEmbed H s =
      RKHS.meanEmbedding H s.toJordanDecomposition.posPart -
        RKHS.meanEmbedding H s.toJordanDecomposition.negPart := by
  have hf : (fun x : X ↦ RKHS.kerFun H x 1) = RKHS.featureMap H := by
    ext x : 1
    exact (RKHS.featureMap_def (H := H) x).symm
  rw [MeasureTheory.SignedMeasure.rkhsMeanEmbed_def]
  dsimp only
  rw [hf, ← RKHS.meanEmbedding_def, ← RKHS.meanEmbedding_def]

/-- **Energy–MMD quadratic-form identity**: for any bounded measurable scalar RKHS `H` with
reproducing kernel `k` and any finite measures `P, Q` on `X`, the squared RKHS MMD equals the
signed-measure kernel quadratic form on `P.toSignedMeasure - Q.toSignedMeasure`. -/
theorem mmd_sq_eq_signedMeasure_kernelQuadForm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    RKHS.mmd H P Q ^ 2 =
      MeasureTheory.SignedMeasure.kernelQuadForm k (P.toSignedMeasure - Q.toSignedMeasure) := by
  have hintP := integrable_featureMap_of_bounded hker hsm hbdd P
  have hintQ := integrable_featureMap_of_bounded hker hsm hbdd Q
  have hmmd := RKHS.mmd_sq_eq_double_integral hintP hintQ
  simp_rw [hker] at hmmd
  have hquad := MeasureTheory.SignedMeasure.kernelQuadForm_toSignedMeasure_sub hmeas hbdd P Q
  have hsymm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    simpa using (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq hker).1.isHermitian.apply b a
  have hPP : (∫ y, ∫ x, k x y ∂P ∂P) = ∫ x, ∫ x', k x x' ∂P ∂P := by
    simp_rw [hsymm]
  have hQQ : (∫ y, ∫ x, k x y ∂Q ∂Q) = ∫ x, ∫ x', k x x' ∂Q ∂Q := by
    simp_rw [hsymm]
  have hPQ1 : (∫ y, ∫ x, k x y ∂P ∂Q) = ∫ x, ∫ x', k x x' ∂P ∂Q := by
    simp_rw [hsymm]
  have hPQ2 : (∫ y, ∫ x, k x y ∂P ∂Q) = ∫ x, ∫ y, k x y ∂Q ∂P := by
    have h1 := RKHS.inner_meanEmbedding_eq_double_integral hintP hintQ
    have h2 := RKHS.inner_meanEmbedding_eq_double_integral hintQ hintP
    simp_rw [hker] at h1 h2
    calc (∫ y, ∫ x, k x y ∂P ∂Q)
        = ⟪RKHS.meanEmbedding H P, RKHS.meanEmbedding H Q⟫_ℝ := h1.symm
      _ = ⟪RKHS.meanEmbedding H Q, RKHS.meanEmbedding H P⟫_ℝ := real_inner_comm _ _
      _ = ∫ x, ∫ y, k y x ∂Q ∂P := h2
      _ = ∫ x, ∫ y, k x y ∂Q ∂P := by simp_rw [hsymm]
  linarith [hmmd, hquad, hPP, hQQ, hPQ1, hPQ2]

/-- **Dual IPM–energy equivalence for kernel MMD**: for finite measures `P, Q`, `RKHS.mmd H P Q`
simultaneously equals the RKHS unit-ball integral probability metric supremum and the square root
of the signed-measure energy quadratic form
`kernelQuadForm k (P.toSignedMeasure - Q.toSignedMeasure)`. -/
theorem mmd_ipm_energy_duality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C)
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    RKHS.mmd H P Q =
        sSup ((fun f : H ↦ |∫ x, f x ∂P - ∫ x, f x ∂Q|) '' Metric.closedBall 0 1) ∧
      RKHS.mmd H P Q =
        Real.sqrt (MeasureTheory.SignedMeasure.kernelQuadForm k
          (P.toSignedMeasure - Q.toSignedMeasure)) := by
  have hintP := integrable_featureMap_of_bounded hker hsm hbdd P
  have hintQ := integrable_featureMap_of_bounded hker hsm hbdd Q
  refine ⟨RKHS.mmd_eq_sSup_unitBall hintP hintQ, ?_⟩
  rw [← mmd_sq_eq_signedMeasure_kernelQuadForm hker hmeas hsm hbdd P Q,
    Real.sqrt_sq (RKHS.mmd_nonneg (H := H) P Q)]

/-- **Metricity of kernel MMD on `ProbabilityMeasure X` iff `k` is characteristic.**
For any bounded measurable scalar RKHS `H` with reproducing kernel `k`, `RKHS.mmd H` separates all
distinct measurable probability measures (`RKHS.mmd H P Q = 0 ↔ P = Q` for all
`P, Q : ProbabilityMeasure X`) if and only if
`MeasureTheory.SignedMeasure.IsCharacteristicKernel k`. -/
theorem mmd_metric_iff_characteristicKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C) :
    (∀ P Q : ProbabilityMeasure X, RKHS.mmd H (P : Measure X) (Q : Measure X) = 0 ↔ P = Q) ↔
      MeasureTheory.SignedMeasure.IsCharacteristicKernel k := by
  constructor
  · intro hsep
    rw [MeasureTheory.SignedMeasure.isCharacteristicKernel_def]
    intro s hs_zero hs_ne
    set j := s.toJordanDecomposition
    have hs_decomp : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
      s.toSignedMeasure_toJordanDecomposition
    have hmass_real : j.posPart.real Set.univ = j.negPart.real Set.univ := by
      have h0 : s Set.univ = 0 := (MeasureTheory.SignedMeasure.isZeroMass_iff s).mp hs_zero
      rw [← hs_decomp] at h0
      simp only [sub_apply, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at h0
      linarith
    have hmass_eq : j.posPart Set.univ = j.negPart Set.univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top j.posPart Set.univ)
        (measure_ne_top j.negPart Set.univ)).mp hmass_real
    set c : ℝ≥0∞ := j.posPart Set.univ
    have hc_ne_top : c ≠ ⊤ := measure_ne_top j.posPart Set.univ
    have hc_ne_zero : c ≠ 0 := by
      intro hc0
      have hp0 : j.posPart = 0 := Measure.measure_univ_eq_zero.mp hc0
      have hn0 : j.negPart = 0 := Measure.measure_univ_eq_zero.mp (hmass_eq.symm.trans hc0)
      have hsm_eq : j.posPart.toSignedMeasure = j.negPart.toSignedMeasure := by
        ext E _
        simp [hp0, hn0]
      exact hs_ne (hs_decomp.symm.trans (sub_eq_zero.mpr hsm_eq))
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc_ne_zero hc_ne_top
    set P₀ : Measure X := c⁻¹ • j.posPart with hP₀_def
    set Q₀ : Measure X := c⁻¹ • j.negPart with hQ₀_def
    have hP₀_prob : IsProbabilityMeasure P₀ :=
      ⟨by simp [hP₀_def, c, ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top]⟩
    have hQ₀_prob : IsProbabilityMeasure Q₀ :=
      ⟨by simp [hQ₀_def, ← hmass_eq, c, ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top]⟩
    let P : ProbabilityMeasure X := ⟨P₀, hP₀_prob⟩
    let Q : ProbabilityMeasure X := ⟨Q₀, hQ₀_prob⟩
    have hpos_recover : j.posPart = c • P₀ := by
      rw [hP₀_def, smul_smul, ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, one_smul]
    have hneg_recover : j.negPart = c • Q₀ := by
      rw [hQ₀_def, smul_smul, ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, one_smul]
    have hPQ_ne : P ≠ Q := by
      intro hPQ
      have hPQ₀ : P₀ = Q₀ := congrArg ProbabilityMeasure.toMeasure hPQ
      have hpos_eq_neg : j.posPart = j.negPart := by
        rw [hpos_recover, hneg_recover, hPQ₀]
      have hsm_eq : j.posPart.toSignedMeasure = j.negPart.toSignedMeasure := by
        ext E _
        simp [hpos_eq_neg]
      exact hs_ne (hs_decomp.symm.trans (sub_eq_zero.mpr hsm_eq))
    have hmmd_ne : RKHS.mmd H P₀ Q₀ ≠ 0 := fun h0 ↦ hPQ_ne ((hsep P Q).mp h0)
    have hmmd_pos : 0 < RKHS.mmd H P₀ Q₀ :=
      lt_of_le_of_ne (RKHS.mmd_nonneg (H := H) P₀ Q₀) hmmd_ne.symm
    have hembed : MeasureTheory.SignedMeasure.rkhsMeanEmbed H s =
        c.toReal • (RKHS.meanEmbedding H P₀ - RKHS.meanEmbedding H Q₀) := by
      have hsub := rkhsMeanEmbed_eq_sub_meanEmbedding (H := H) s
      change MeasureTheory.SignedMeasure.rkhsMeanEmbed H s =
        RKHS.meanEmbedding H j.posPart - RKHS.meanEmbedding H j.negPart at hsub
      have hpos_emb : RKHS.meanEmbedding H j.posPart = c.toReal • RKHS.meanEmbedding H P₀ := by
        rw [hpos_recover, RKHS.meanEmbedding_smul_measure]
      have hneg_emb : RKHS.meanEmbedding H j.negPart = c.toReal • RKHS.meanEmbedding H Q₀ := by
        rw [hneg_recover, RKHS.meanEmbedding_smul_measure]
      rw [hsub, hpos_emb, hneg_emb, ← smul_sub]
    have hnorm : ‖MeasureTheory.SignedMeasure.rkhsMeanEmbed H s‖ =
        c.toReal * RKHS.mmd H P₀ Q₀ := by
      rw [hembed, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, ← RKHS.mmd_def]
    rw [MeasureTheory.SignedMeasure.kernelQuadForm_eq_norm_rkhsMeanEmbed_sq hker hsm hbdd s,
      hnorm]
    positivity
  · intro hchar P Q
    constructor
    · intro hmmd0
      by_contra hPQ
      have hs_ne : (P : Measure X).toSignedMeasure - (Q : Measure X).toSignedMeasure ≠ 0 := by
        intro hsub0
        have heq_sm : (P : Measure X).toSignedMeasure = (Q : Measure X).toSignedMeasure :=
          sub_eq_zero.mp hsub0
        have heq_m : (P : Measure X) = (Q : Measure X) := by
          ext E hE
          have hE' : (P : Measure X).toSignedMeasure E = (Q : Measure X).toSignedMeasure E := by
            rw [heq_sm]
          simp only [Measure.toSignedMeasure_apply, hE, ↓reduceIte, measureReal_def] at hE'
          exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ E) (measure_ne_top _ E)).mp hE'
        exact hPQ (Subtype.ext heq_m)
      have hs_zero := MeasureTheory.SignedMeasure.isZeroMass_sub_of_probMeasure P Q
      have hpos := (MeasureTheory.SignedMeasure.isCharacteristicKernel_def k).mp hchar
        ((P : Measure X).toSignedMeasure - (Q : Measure X).toSignedMeasure) hs_zero hs_ne
      rw [← mmd_sq_eq_signedMeasure_kernelQuadForm hker hmeas hsm hbdd (P : Measure X)
        (Q : Measure X), hmmd0] at hpos
      norm_num at hpos
    · rintro rfl
      exact RKHS.mmd_self (H := H) (P : Measure X)

/-- Explicit `MetricSpace (ProbabilityMeasure X)` induced by `RKHS.mmd H` whenever `k` is a
bounded measurable characteristic kernel. -/
@[instance_reducible]
def characteristicMMDMetricSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C)
    (hchar : MeasureTheory.SignedMeasure.IsCharacteristicKernel k) :
    MetricSpace (ProbabilityMeasure X) where
  dist P Q := RKHS.mmd H (P : Measure X) (Q : Measure X)
  dist_self P := RKHS.mmd_self (H := H) (P : Measure X)
  dist_comm P Q := RKHS.mmd_comm (H := H) (P : Measure X) (Q : Measure X)
  dist_triangle P Q R := RKHS.mmd_triangle (H := H) (P : Measure X) (Q : Measure X) (R : Measure X)
  eq_of_dist_eq_zero {P Q} h0 :=
    ((mmd_metric_iff_characteristicKernel hker hmeas hsm hbdd).mpr hchar P Q).mp h0

/-- Distance formula for `characteristicMMDMetricSpace`. -/
theorem characteristicMMDMetricSpace_dist_eq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ x y : X, RKHS.kernel H x y 1 = k x y)
    (hmeas : Measurable (Function.uncurry k))
    (hsm : StronglyMeasurable fun x : X ↦ RKHS.kerFun H x 1)
    {C : ℝ} (hbdd : ∀ x y : X, |k x y| ≤ C)
    (hchar : MeasureTheory.SignedMeasure.IsCharacteristicKernel k)
    (P Q : ProbabilityMeasure X) :
    @Dist.dist (ProbabilityMeasure X)
      (characteristicMMDMetricSpace H hker hmeas hsm hbdd hchar).toDist P Q =
      RKHS.mmd H (P : Measure X) (Q : Measure X) := by
  rw [characteristicMMDMetricSpace]
  rfl

end CharacteristicMMDBridge

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `Fin 2` -/

section FinTwoWitnesses

private lemma stronglyMeasurable_finTwo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Fin 2 → E) :
    StronglyMeasurable g := by
  have heq : g = fun x : Fin 2 ↦
      (if x = 0 then (1 : ℝ) else 0) • g 0 + (if x = 1 then (1 : ℝ) else 0) • g 1 := by
    ext x
    fin_cases x <;> simp
  rw [heq]
  have hm0 : Measurable (fun x : Fin 2 ↦ if x = 0 then (1 : ℝ) else 0) :=
    measurable_of_finite _
  have hm1 : Measurable (fun x : Fin 2 ↦ if x = 1 then (1 : ℝ) else 0) :=
    measurable_of_finite _
  exact (hm0.stronglyMeasurable.smul_const (g 0)).add (hm1.stronglyMeasurable.smul_const (g 1))

/-- Non-vacuity witness on `Fin 2` with the discrete measurable space: for the Kronecker kernel
`K(i, j) = δ_{i j}`, Kanagawa–Driscoll regularized duality holds on the singleton design
`Z = fun _ : Fin 1 ↦ 0` at `x = 0`, `lam = 1`, at the unobserved point `x = 1` both the noiseless
interpolation variance and worst-case RKHS error equal `1`, and `K` is characteristic. -/
private theorem kanagawa_driscoll_and_mmd_finTwo_nonvacuity :
    let K : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ),
      (∀ i j : Fin 2, RKHS.kernel H i j 1 = K i j) ∧
      ProbabilityTheory.gpRegVar K (fun _ : Fin 1 ↦ (0 : Fin 2)) 1 0 =
        rkhsRegWorstCaseErrorSq H (fun _ : Fin 1 ↦ (0 : Fin 2)) 1
          (ProbabilityTheory.gpDualWeights K (fun _ : Fin 1 ↦ (0 : Fin 2)) 1 0) 0 ∧
      gpInterpVar K (fun _ : Fin 1 ↦ (0 : Fin 2)) 1 = 1 ∧
      rkhsInterpWorstCaseErrorSq H (fun _ : Fin 1 ↦ (0 : Fin 2)) 1 = 1 ∧
      MeasureTheory.SignedMeasure.IsCharacteristicKernel K := by
  classical
  intro K
  have hK_eq : K = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; simp [K, Matrix.one_apply]
  have hcov : ProbabilityTheory.IsCovarianceKernel K :=
    (isCovarianceKernel_iff_posSemidef K).mpr (hK_eq ▸ Matrix.PosSemidef.one)
  obtain ⟨H, hN, hIP, hC, hR, _, hker, _⟩ := gpKernel_to_aronszajnRKHS hcov
  let Z : Fin 1 → Fin 2 := fun _ ↦ 0
  have hGram1 : ProbabilityTheory.kernelGram K Z Z = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j; simp [ProbabilityTheory.kernelGram_apply, Z, K]
  have hGram_pd : (ProbabilityTheory.kernelGram K Z Z).PosDef := by
    rw [hGram1]
    exact Matrix.PosDef.one
  have hvec1 : ProbabilityTheory.kernelVec K Z 1 = 0 := by
    ext i
    fin_cases i
    simp [ProbabilityTheory.kernelVec_apply, Z, K]
  have hinterp_val : gpInterpVar K Z 1 = 1 := by
    rw [gpInterpVar_def, hvec1]
    simp [K]
  have hinterp_eq := (gpInterpVar_eq_rkhsInterpWorstCaseErrorSq hker hGram_pd 1).1
  refine ⟨H, hN, hIP, hC, hR, hker,
    (gpPosteriorVariance_eq_rkhsWorstCaseError hker Z one_ne_zero 0).1,
    hinterp_val, hinterp_eq.symm.trans hinterp_val, ?_⟩
  rw [MeasureTheory.SignedMeasure.isCharacteristicKernel_def]
  intro s _ hs_ne
  set j := s.toJordanDecomposition
  have hquad_sum : MeasureTheory.SignedMeasure.kernelQuadForm K s =
      (s {0}) ^ 2 + (s {1}) ^ 2 := by
    have hsm : StronglyMeasurable (fun x : Fin 2 ↦ RKHS.kerFun H x 1) :=
      stronglyMeasurable_finTwo _
    have hbdd : ∀ x y : Fin 2, |K x y| ≤ 1 := fun x y ↦ by
      fin_cases x <;> fin_cases y <;> simp [K]
    rw [MeasureTheory.SignedMeasure.kernelQuadForm_eq_norm_rkhsMeanEmbed_sq hker hsm hbdd s]
    have hdirac_decomp : ∀ μ : Measure (Fin 2), [IsFiniteMeasure μ] →
        RKHS.meanEmbedding H μ =
          (μ.real {0}) • RKHS.featureMap H 0 + (μ.real {1}) • RKHS.featureMap H 1 := by
      intro μ _
      rw [RKHS.meanEmbedding_def, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    rw [rkhsMeanEmbed_eq_sub_meanEmbedding s, hdirac_decomp j.posPart, hdirac_decomp j.negPart]
    have hsub : ((j.posPart.real {0}) • RKHS.featureMap H 0 +
        (j.posPart.real {1}) • RKHS.featureMap H 1) -
        ((j.negPart.real {0}) • RKHS.featureMap H 0 +
          (j.negPart.real {1}) • RKHS.featureMap H 1) =
        (s {0}) • RKHS.featureMap H 0 + (s {1}) • RKHS.featureMap H 1 := by
      have hs_eq : j.posPart.toSignedMeasure - j.negPart.toSignedMeasure = s :=
        s.toSignedMeasure_toJordanDecomposition
      have heval : ∀ i : Fin 2, j.posPart.real {i} - j.negPart.real {i} = s {i} := fun i ↦ by
        rw [← hs_eq]
        simp [sub_apply, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton i)]
      rw [add_sub_add_comm, ← sub_smul, ← sub_smul, heval 0, heval 1]
    rw [hsub, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      RKHS.featureMap_inner_featureMap, hker]
    simp [K, sq]
  rw [hquad_sum]
  by_contra hle
  push Not at hle
  have h0 : s {0} = 0 := by nlinarith [sq_nonneg (s {0}), sq_nonneg (s {1})]
  have h1 : s {1} = 0 := by nlinarith [sq_nonneg (s {0}), sq_nonneg (s {1})]
  apply hs_ne
  ext E hE
  have hE_cases : E = ∅ ∨ E = {0} ∨ E = {1} ∨ E = Set.univ := by
    have hsub : E = (if (0 : Fin 2) ∈ E then {0} else ∅) ∪
        (if (1 : Fin 2) ∈ E then {1} else ∅) := by
      ext x
      fin_cases x <;> simp
    by_cases ha0 : (0 : Fin 2) ∈ E <;> by_cases ha1 : (1 : Fin 2) ∈ E
    · right; right; right
      ext x; fin_cases x <;> simp [ha0, ha1]
    · right; left
      simpa [ha0, ha1] using hsub
    · right; right; left
      simpa [ha0, ha1] using hsub
    · left
      simpa [ha0, ha1] using hsub
  rcases hE_cases with rfl | rfl | rfl | rfl
  · simp
  · simp [h0]
  · simp [h1]
  · have huniv : (Set.univ : Set (Fin 2)) = {0} ∪ {1} := by ext x; fin_cases x <;> simp
    rw [huniv, s.of_union (by simp) (measurableSet_singleton 0) (measurableSet_singleton 1),
      h0, h1, add_zero]
    simp

/-- Sharpness witness on `Fin 2`: the constant covariance kernel `K(i, j) = 1` is positive
semidefinite yet fails `IsCharacteristicKernel` and fails to separate `δ_0` and `δ_1` under
`RKHS.mmd` (`RKHS.mmd H δ_0 δ_1 = 0` while `δ_0 ≠ δ_1`). -/
theorem constKernel_not_characteristic_mmd_finTwo :
    let K : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    ProbabilityTheory.IsCovarianceKernel K ∧
      ¬ MeasureTheory.SignedMeasure.IsCharacteristicKernel K ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H (Fin 2) ℝ),
        (∀ i j : Fin 2, RKHS.kernel H i j 1 = K i j) ∧
        RKHS.mmd H (Measure.dirac (0 : Fin 2)) (Measure.dirac (1 : Fin 2)) = 0 ∧
        (Measure.dirac (0 : Fin 2) : Measure (Fin 2)) ≠ Measure.dirac (1 : Fin 2) := by
  intro K
  have hcov : ProbabilityTheory.IsCovarianceKernel K :=
    ProbabilityTheory.isCovarianceKernel_const zero_le_one
  obtain ⟨H, hN, hIP, hC, hR, _, hker, _⟩ := gpKernel_to_aronszajnRKHS hcov
  have hmeas : Measurable (Function.uncurry K) := measurable_const
  have hsm : StronglyMeasurable fun x : Fin 2 ↦ RKHS.kerFun H x 1 :=
    stronglyMeasurable_finTwo _
  have hbdd : ∀ x y : Fin 2, |K x y| ≤ 1 := fun _ _ ↦ by simp [K]
  have hmmd0 : RKHS.mmd H (Measure.dirac (0 : Fin 2)) (Measure.dirac (1 : Fin 2)) = 0 := by
    have hsq : RKHS.mmd H (Measure.dirac (0 : Fin 2)) (Measure.dirac (1 : Fin 2)) ^ 2 = 0 := by
      have hint0 : Integrable (RKHS.featureMap H) (Measure.dirac (0 : Fin 2)) :=
        integrable_featureMap_of_bounded hker hsm hbdd _
      have hint1 : Integrable (RKHS.featureMap H) (Measure.dirac (1 : Fin 2)) :=
        integrable_featureMap_of_bounded hker hsm hbdd _
      rw [RKHS.mmd_sq_eq_double_integral hint0 hint1]
      simp [hker, K]
      norm_num
    exact sq_eq_zero_iff.mp hsq
  have hdirac_ne : (Measure.dirac (0 : Fin 2) : Measure (Fin 2)) ≠ Measure.dirac (1 : Fin 2) := by
    intro heq
    have hval := congrArg (fun μ : Measure (Fin 2) ↦ μ {(0 : Fin 2)}) heq
    simp at hval
  have hnot_char : ¬ MeasureTheory.SignedMeasure.IsCharacteristicKernel K := by
    rw [← mmd_metric_iff_characteristicKernel hker hmeas hsm hbdd]
    intro hsep
    let P : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 0, inferInstance⟩
    let Q : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 1, inferInstance⟩
    have hPQ : P = Q := (hsep P Q).mp hmmd0
    exact hdirac_ne (congrArg ProbabilityMeasure.toMeasure hPQ)
  exact ⟨hcov, hnot_char, H, hN, hIP, hC, hR, hker, hmmd0, hdirac_ne⟩

end FinTwoWitnesses

end PaperLib.RKHS.RKHSInterop
