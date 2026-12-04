/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.DolbeaultAgmon
public import PaperLib.Geometry.IndexTheory.DolbeaultHeat
import PaperLib.Geometry.IndexTheory.DolbeaultHeatDecay

/-!
# Local Flat-Ball Resolvent Parametrix and Trace Asymptotics

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
the local flat-chart `L²` identities, holomorphic-chart fiber pullback endomorphism and trace,
arbitrary-order flat-ball Bochner-integral resolvent parametrix, and local Bessel kernel trace
asymptotics for the Dolbeault Laplacian on a compact Hermitian complex manifold `M` of complex
dimension `n = Module.finrank ℂ E`:

1. **Flat-chart `L²` identities and iterated flat resolvent** (`FlatChartL2`):
   on an open flat-metric chart subset `U ⊆ chartDomain eE x₀`, the `L²` inner product and squared
   norm of pushed chart `(0, q)`-forms reduce to unweighted Euclidean integrals, and
   `oneAddSmulLaplacian q ε ^ k` intertwines with `(flatResolventOp n ε)^[k]`.
2. **Chart pullback and local fiber trace** (`FiberChartPullback`):
   `fiberChartPullback`, `fiberChartTrace`, chart smoothness, and continuity on open sets mapped
   into the chart source.
3. **Arbitrary-order flat-ball parametrix** (`FlatBallParametrix`):
   for any decay order `N : ℕ` and smooth cutoff `χ` supported in `ball y₀ (4 * r)` with `χ = 1`
   on `closedBall y₀ (3 * r)`, the Bochner-integral Euclidean heat parametrix `P` satisfies
   `‖P‖ ≤ 2 * ε⁻¹ ^ n * ‖a‖` and `‖K_p a - P‖ ≤ C * ε ^ N * ‖a‖` in `DolbeaultL2`.
4. **Local Bessel asymptotics** (`LocalBesselAsymptotics`):
   because `resolventKernelOp` is the Riesz kernel of `(I + ε Δ_q)^{-(n + 1)}` (the minimal
   Sobolev-threshold power in real dimension `2 * n`), `⟪K_z v, K_y u⟫` represents the kernel of
   `(I + ε Δ_q)^{-2(n + 1)}` and agrees with `scaledBesselKernel n (2 * (n + 1)) ε (z - y) * ⟪v, u⟫`
   up to `O(ε² ‖v‖ ‖u‖)`, yielding `O(ε²)` agreement between `kernelTraceIntegrand` and
   `scaledBesselKernel n (2 * (n + 1)) ε (fChart y - y) * fiberChartTrace ... y`.

## Main definitions

* `PaperLib.fiberChartPullback`, `PaperLib.fiberChartTrace`

## Main results

* `PaperLib.inner_embedL2_pushChartZeroQ_of_flat`,
  `PaperLib.inner_embedL2_pushChartZeroQ_pushChartZeroQ_of_flat`,
  `PaperLib.norm_embedL2_pushChartZeroQ_sq_of_flat`,
  `PaperLib.chartZeroQ_oneAddSmulLaplacian_pow_eq_flat`
* `PaperLib.contDiffOn_chartMap_comp_f_comp_chartPt`,
  `PaperLib.continuousOn_fiberChartPullback_apply`, `PaperLib.continuousOn_fiberChartTrace`
* `PaperLib.exists_flatBall_parametrix_error_le`
* `PaperLib.exists_norm_inner_resolventKernelOp_sub_scaledBesselKernel_le`,
  `PaperLib.exists_norm_kernelTraceIntegrand_sub_scaledBesselKernel_le`

## References

* N. Berline, E. Getzler, and M. Vergne (1992), *Heat Kernels and Dirac Operators*, Springer.
* L. Hörmander (2007), *The Analysis of Linear Partial Differential Operators III*, Springer.
* M. F. Atiyah and R. Bott (1968), *A Lefschetz Fixed Point Formula for Elliptic Complexes: II.
  Applications*, Ann. of Math. 88(3), 451–491.
* P. B. Gilkey (1995), *Invariance Theory, the Heat Equation, and the Atiyah–Singer Index
  Theorem*, CRC Press.
-/

noncomputable section

open scoped ContDiff Manifold ComplexConjugate InnerProductSpace SchwartzMap BesselPotentialSpace
  TauCeti.ComplexManifold
open Bundle MeasureTheory Set Filter Topology Metric

namespace PaperLib

open TauCeti SmoothAlmostComplexStructure

/-! ### Part 1: Flat-Ball `L²` Identities and Iterated Flat Resolvent -/

section FlatChartL2

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On a flat-metric open chart subset `U ⊆ chartDomain eE x₀`, the `L²` inner product of
`pushChartZeroQ g` with any smooth `(0, q)`-form `β` is the unweighted Euclidean integral
`∫ z, ⟪g z, chartZeroQ β z⟫_ℂ`. -/
public theorem inner_embedL2_pushChartZeroQ_of_flat {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    {U : Set (CoordinateSpace (2 * n))} (hU_sub : U ⊆ chartDomain eE x₀)
    (hflat : ∀ z ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ z),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ z) v w)
    {g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ U)
    (β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ⟪embedL2 q (pushChartZeroQ eE x₀ g hg hg_supp (hg_sub.trans hU_sub)), embedL2 q β⟫_ℂ =
      ∫ z : CoordinateSpace (2 * n), ⟪g z, chartZeroQ eE x₀ β z⟫_ℂ := by
  rw [embedL2_inner, dolbeaultL2Inner_pushChartZeroQ_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ tsupport g
  · rw [chartMetricOp_eq_id_of_flat eE x₀ q (hU_sub (hg_sub hz)) (hflat z (hg_sub hz)),
      ContinuousLinearMap.id_apply]
  · have h0 : g z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [h0]

/-- On a flat-metric open chart subset `U ⊆ chartDomain eE x₀`, the `L²` inner product of two
pushed chart forms equals the Euclidean `L²` inner product `∫ z, ⟪g₁ z, g₂ z⟫_ℂ`. -/
public theorem inner_embedL2_pushChartZeroQ_pushChartZeroQ_of_flat {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    {U : Set (CoordinateSpace (2 * n))} (hU_sub : U ⊆ chartDomain eE x₀)
    (hflat : ∀ z ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ z),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ z) v w)
    {g₁ g₂ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₁_supp : HasCompactSupport g₁) (hg₁_sub : tsupport g₁ ⊆ U)
    (hg₂ : ContDiff ℝ ∞ g₂) (hg₂_supp : HasCompactSupport g₂) (hg₂_sub : tsupport g₂ ⊆ U) :
    ⟪embedL2 q (pushChartZeroQ eE x₀ g₁ hg₁ hg₁_supp (hg₁_sub.trans hU_sub)),
        embedL2 q (pushChartZeroQ eE x₀ g₂ hg₂ hg₂_supp (hg₂_sub.trans hU_sub))⟫_ℂ =
      ∫ z : CoordinateSpace (2 * n), ⟪g₁ z, g₂ z⟫_ℂ := by
  rw [inner_embedL2_pushChartZeroQ_of_flat eE x₀ hU_sub hflat hg₁ hg₁_supp hg₁_sub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ tsupport g₁
  · rw [chartZeroQ_pushChartZeroQ eE x₀ hg₂ hg₂_supp (hg₂_sub.trans hU_sub) (hU_sub (hg₁_sub hz))]
  · have h0 : g₁ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [h0]

/-- On a flat-metric open chart subset `U ⊆ chartDomain eE x₀`, the squared `L²` norm of
`pushChartZeroQ g` equals `∫ z, ‖g z‖ ^ 2`. -/
public theorem norm_embedL2_pushChartZeroQ_sq_of_flat {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    {U : Set (CoordinateSpace (2 * n))} (hU_sub : U ⊆ chartDomain eE x₀)
    (hflat : ∀ z ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ z),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ z) v w)
    {g : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)}
    (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ U) :
    ‖embedL2 q (pushChartZeroQ eE x₀ g hg hg_supp (hg_sub.trans hU_sub))‖ ^ 2 =
      ∫ z : CoordinateSpace (2 * n), ‖g z‖ ^ 2 := by
  have hint : Integrable (fun z : CoordinateSpace (2 * n) ↦ ⟪g z, g z⟫_ℂ) := by
    refine (hg.continuous.inner hg.continuous).integrable_of_hasCompactSupport ?_
    exact hg_supp.mono (Function.support_subset_iff'.mpr fun z hz ↦ by
      simp [Function.notMem_support.mp hz])
  have hre := congrArg (RCLike.re (K := ℂ))
    (inner_embedL2_pushChartZeroQ_pushChartZeroQ_of_flat eE x₀ hU_sub hflat
      hg hg_supp hg_sub hg hg_supp hg_sub)
  rw [inner_self_eq_norm_sq, ← integral_re hint] at hre
  rw [hre]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ inner_self_eq_norm_sq (g z))

/-- On any open set `W ⊆ U` where the metric is flat and a compactly supported Schwartz cutoff `η`
equals `1`, iterating `oneAddSmulLaplacian q ε` on a smooth `(0, q)`-form `γ` coincides in chart
coordinates with iterating `flatResolventOp n ε` on `η • chartZeroQ γ`. -/
public theorem chartZeroQ_oneAddSmulLaplacian_pow_eq_flat
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {U W : Set (CoordinateSpace (2 * n))} (hU : IsOpen U) (hU_sub : U ⊆ chartDomain eE x₀)
    (hW : IsOpen W) (hW_sub : W ⊆ U)
    (hflat : ∀ z ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ z),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ z) v w)
    (η : 𝓢(CoordinateSpace (2 * n), ℂ))
    (hη_supp : HasCompactSupport (η : CoordinateSpace (2 * n) → ℂ))
    (hη_sub : tsupport (η : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀)
    (hη_one : ∀ z ∈ W, η z = 1)
    (ε : ℝ) (γ : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
    ∀ (k : ℕ) {z : CoordinateSpace (2 * n)}, z ∈ W →
      chartZeroQ eE x₀ ((oneAddSmulLaplacian q ε ^ k) γ) z =
        ((flatResolventOp n ε)^[k]
          ((hasCompactSupport_mul_chartZeroQ eE x₀ hη_supp γ).toSchwartzMap
            (contDiff_mul_chartZeroQ eE x₀ η hη_sub γ))) z := by
  let φ : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
    (hasCompactSupport_mul_chartZeroQ eE x₀ hη_supp γ).toSchwartzMap
      (contDiff_mul_chartZeroQ eE x₀ η hη_sub γ)
  intro k
  induction k with
  | zero =>
    intro z hz
    simp only [pow_zero, one_apply_eq_self, Function.iterate_zero, id_eq]
    change chartZeroQ eE x₀ γ z = φ z
    dsimp only [φ]
    rw [HasCompactSupport.toSchwartzMap_toFun, hη_one z hz, one_smul]
  | succ k ih =>
    intro z hz
    set β : (ofComplexManifold E M).typeForms (F := ℂ) 0 q := (oneAddSmulLaplacian q ε ^ k) γ
    have hpow : (oneAddSmulLaplacian q ε ^ (k + 1)) γ = oneAddSmulLaplacian q ε β := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hpow, oneAddSmulLaplacian_apply, chartZeroQ_add, chartZeroQ_smul,
      chartZeroQ_dolbeaultLaplacian_eq_flat hJ eE x₀ q hU hU_sub hflat β (hW_sub hz),
      Function.iterate_succ_apply', flatResolventOp_apply_eq_coordinateDeriv]
    have hev : chartZeroQ eE x₀ β =ᶠ[𝓝 z]
        (((flatResolventOp n ε)^[k] φ : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q))) :
          CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)) := by
      filter_upwards [hW.mem_nhds hz] with w hw
      exact ih hw
    have hval : chartZeroQ eE x₀ β z = ((flatResolventOp n ε)^[k] φ) z := ih hz
    have hderiv (j : Fin (2 * n)) :
        coordinateDeriv [j, j] (chartZeroQ eE x₀ β) z =
          coordinateDeriv [j, j] (((flatResolventOp n ε)^[k] φ :
            𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q))) : _ → _) z :=
      (hev.coordinateDeriv [j, j]).eq_of_nhds
    rw [hval]
    simp_rw [hderiv]
    rw [smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    push_cast
    ring

end FlatChartL2

/-! ### Part 2: Chart Pullback Endomorphism and Its Trace -/

section FiberChartPullback

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Chart representation of `fiberPullback` in the chart at `x₀`: precomposition of
`(0, q)`-forms on `CoordinateSpace (2 * n)` with `fderiv ℝ (chartMap ∘ f ∘ chartPt) y`. -/
public def fiberChartPullback {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (f : M → M) (q : ℕ) (y : CoordinateSpace (2 * n)) :
    ↥(zeroQSubmodule n q) →ₗ[ℂ] ↥(zeroQSubmodule n q) where
  toFun u :=
    formToZeroQ n q ((zeroQToForm n q u).compContinuousLinearMap
      (fderiv ℝ (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) y))
  map_add' u v := by
    rw [← map_add]
    congr 1; ext w; simp
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1; ext w; simp

/-- Explicit application formula for `fiberChartPullback`. -/
public theorem fiberChartPullback_apply {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (f : M → M) (q : ℕ) (y : CoordinateSpace (2 * n)) (u : ↥(zeroQSubmodule n q)) :
    fiberChartPullback eE x₀ f q y u =
      formToZeroQ n q ((zeroQToForm n q u).compContinuousLinearMap
        (fderiv ℝ (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) y)) := (rfl)

/-- Trace of the chart pullback endomorphism `fiberChartPullback eE x₀ f q y`. -/
public def fiberChartTrace {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (f : M → M) (q : ℕ) (y : CoordinateSpace (2 * n)) : ℂ :=
  LinearMap.trace ℂ ↥(zeroQSubmodule n q) (fiberChartPullback eE x₀ f q y)

/-- Explicit trace formula for `fiberChartTrace`. -/
public theorem fiberChartTrace_def {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    (f : M → M) (q : ℕ) (y : CoordinateSpace (2 * n)) :
    fiberChartTrace eE x₀ f q y =
      LinearMap.trace ℂ ↥(zeroQSubmodule n q) (fiberChartPullback eE x₀ f q y) := (rfl)

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Smoothness of `chartMap ∘ f ∘ chartPt` on any open set mapped into `(chartAt E x₀).source`. -/
public theorem contDiffOn_chartMap_comp_f_comp_chartPt {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    {U : Set (CoordinateSpace (2 * n))} (hU_sub : U ⊆ chartDomain eE x₀)
    (hU_map : ∀ y ∈ U, f (chartPt eE x₀ y) ∈ (chartAt E x₀).source) :
    ContDiffOn ℝ ∞ (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) U := by
  rw [← contMDiffOn_iff_contDiffOn]
  have h1 : ContMDiffOn 𝓘(ℝ, CoordinateSpace (2 * n)) 𝓘(ℝ, E) ∞
      (f ∘ chartPt eE x₀) U :=
    hf.comp_contMDiffOn ((contMDiffOn_chartPt eE x₀).mono hU_sub)
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordinateSpace (2 * n)) ∞
      (chartMap eE x₀) (chartAt E x₀).source := by
    have hcm : Set.EqOn (chartMap eE x₀)
        (fun x ↦ chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ x)) (chartAt E x₀).source := by
      intro x hx
      let y : CoordinateSpace (2 * n) := chartCoordCLE eE (extChartAt 𝓘(ℝ, E) x₀ x)
      have hyD : y ∈ chartDomain eE x₀ := by
        rw [mem_chartDomain_iff]
        simp only [y, ContinuousLinearEquiv.symm_apply_apply]
        exact (extChartAt 𝓘(ℝ, E) x₀).map_source (by simpa [extChartAt_source] using hx)
      have hpt : chartPt eE x₀ y = x := by
        rw [chartPt_def]
        simp only [y, ContinuousLinearEquiv.symm_apply_apply]
        exact (extChartAt 𝓘(ℝ, E) x₀).left_inv (by simpa [extChartAt_source] using hx)
      conv_lhs => rw [← hpt]
      exact chartMap_chartPt eE x₀ hyD
    have hcd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀) (chartAt E x₀).source := by
      simpa only [extChartAt_source] using
        (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀) (n := ∞))
    exact ((chartCoordCLE eE).contDiff.contMDiff.comp_contMDiffOn hcd).congr hcm
  exact h2.comp h1 (fun y hy ↦ hU_map y hy)

/-- Continuity of `y ↦ fiberChartPullback eE x₀ f q y u` on an open set mapped into the chart. -/
public theorem continuousOn_fiberChartPullback_apply {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (q : ℕ)
    {U : Set (CoordinateSpace (2 * n))} (hU : IsOpen U) (hU_sub : U ⊆ chartDomain eE x₀)
    (hU_map : ∀ y ∈ U, f (chartPt eE x₀ y) ∈ (chartAt E x₀).source)
    (u : ↥(zeroQSubmodule n q)) :
    ContinuousOn (fun y ↦ fiberChartPullback eE x₀ f q y u) U := by
  have hcd := contDiffOn_chartMap_comp_f_comp_chartPt eE x₀ hf hU_sub hU_map
  have hfd : ContinuousOn
      (fun y ↦ fderiv ℝ (fun t ↦ chartMap eE x₀ (f (chartPt eE x₀ t))) y) U := by
    have h1 := hcd.continuousOn_fderivWithin hU.uniqueDiffOn (by simp)
    refine h1.congr fun y hy ↦ ?_
    exact (fderivWithin_of_isOpen hU hy).symm
  have hcomp : Continuous
      (fun A : CoordinateSpace (2 * n) →L[ℝ] CoordinateSpace (2 * n) ↦
        (zeroQToForm n q u).compContinuousLinearMap A) :=
    (ContinuousLinearMap.apply ℝ _ (zeroQToForm n q u)).continuous.comp
      ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
  exact (((formToZeroQ n q).restrictScalars ℝ).continuous_of_finiteDimensional.comp
    hcomp).comp_continuousOn hfd

/-- Continuity of `fiberChartTrace` on an open set mapped into the chart. -/
public theorem continuousOn_fiberChartTrace {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (q : ℕ)
    {U : Set (CoordinateSpace (2 * n))} (hU : IsOpen U) (hU_sub : U ⊆ chartDomain eE x₀)
    (hU_map : ∀ y ∈ U, f (chartPt eE x₀ y) ∈ (chartAt E x₀).source) :
    ContinuousOn (fiberChartTrace eE x₀ f q) U := by
  let e := stdOrthonormalBasis ℂ ↥(zeroQSubmodule n q)
  have hsum : ContinuousOn
      (fun y ↦ ∑ i, ⟪e i, fiberChartPullback eE x₀ f q y (e i)⟫_ℂ) U :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_const.inner (continuousOn_fiberChartPullback_apply eE x₀ hf q hU hU_sub hU_map _)
  refine hsum.congr fun y _ ↦ ?_
  rw [fiberChartTrace_def, LinearMap.trace_eq_sum_inner _ e]

end FiberChartPullback

/-! ### Part 3: Smooth Cutoffs, Bochner Parametrix, and Arbitrary-Order Remainder -/

section FlatBallParametrix

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Helper: if `G t z` is jointly continuous in `(t, z) ∈ (0, ∞) × ℝ^{2n}`, smooth and supported in
a fixed compact subset `K ⊆ U` of a flat chart region `U`, then `t ↦ embedL2 (pushChartZeroQ (G t))`
is continuous on `(0, ∞)`. -/
private theorem continuousOn_embedL2_pushChartZeroQ_of_flat {n : ℕ}
    (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) {q : ℕ}
    {U K : Set (CoordinateSpace (2 * n))} (hU_sub : U ⊆ chartDomain eE x₀)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ U)
    (hflat : ∀ z ∈ U, ∀ v w : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ z),
      ⟪v, w⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ z) v w)
    (G : ℝ → CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q))
    (hG_cd : ∀ {t : ℝ}, 0 < t → ContDiff ℝ ∞ (G t))
    (hG_supp : ∀ {t : ℝ}, 0 < t → HasCompactSupport (G t))
    (hG_sub : ∀ {t : ℝ}, 0 < t → tsupport (G t) ⊆ K)
    (hG_cont : ContinuousOn (fun p : ℝ × CoordinateSpace (2 * n) ↦ G p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn
      (fun t : ℝ ↦ if ht : 0 < t then
        embedL2 q (pushChartZeroQ eE x₀ (G t) (hG_cd ht) (hG_supp ht)
          ((hG_sub ht).trans (hK_sub.trans hU_sub)))
      else 0) (Ioi (0 : ℝ)) := by
  let F : ℝ → DolbeaultL2 E M q := fun t ↦ if ht : 0 < t then
    embedL2 q (pushChartZeroQ eE x₀ (G t) (hG_cd ht) (hG_supp ht)
      ((hG_sub ht).trans (hK_sub.trans hU_sub))) else 0
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  have hnorm_sq (t : ℝ) (ht : 0 < t) :
      ‖F t - F t₀‖ ^ 2 = ∫ z : CoordinateSpace (2 * n), ‖G t z - G t₀ z‖ ^ 2 := by
    have hIn (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        ⟪F a, F b⟫_ℂ = ∫ z : CoordinateSpace (2 * n), ⟪G a z, G b z⟫_ℂ := by
      simp only [F, ha, hb, ↓reduceDIte]
      exact inner_embedL2_pushChartZeroQ_pushChartZeroQ_of_flat eE x₀ hU_sub hflat
        (hG_cd ha) (hG_supp ha) ((hG_sub ha).trans hK_sub)
        (hG_cd hb) (hG_supp hb) ((hG_sub hb).trans hK_sub)
    have hint (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        Integrable (fun z : CoordinateSpace (2 * n) ↦ ⟪G a z, G b z⟫_ℂ) :=
      ((hG_cd ha).continuous.inner (hG_cd hb).continuous).integrable_of_hasCompactSupport
        ((hG_supp ha).mono (Function.support_subset_iff'.mpr fun z hz ↦ by
          simp [Function.notMem_support.mp hz]))
    have hint_sub1 : Integrable (fun z : CoordinateSpace (2 * n) ↦
        ⟪G t z, G t z⟫_ℂ - ⟪G t z, G t₀ z⟫_ℂ) :=
      (hint t t ht ht).sub (hint t t₀ ht ht₀_pos)
    have hint_sub2 : Integrable (fun z : CoordinateSpace (2 * n) ↦
        ⟪G t₀ z, G t z⟫_ℂ - ⟪G t₀ z, G t₀ z⟫_ℂ) :=
      (hint t₀ t ht₀_pos ht).sub (hint t₀ t₀ ht₀_pos ht₀_pos)
    have hinner : ⟪F t - F t₀, F t - F t₀⟫_ℂ =
        ∫ z : CoordinateSpace (2 * n), ⟪G t z - G t₀ z, G t z - G t₀ z⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        hIn t t ht ht, hIn t t₀ ht ht₀_pos, hIn t₀ t ht₀_pos ht, hIn t₀ t₀ ht₀_pos ht₀_pos,
        ← integral_sub (hint t t ht ht) (hint t t₀ ht ht₀_pos),
        ← integral_sub (hint t₀ t ht₀_pos ht) (hint t₀ t₀ ht₀_pos ht₀_pos),
        ← integral_sub hint_sub1 hint_sub2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have hre := congrArg (RCLike.re (K := ℂ)) hinner
    have hint_diff : Integrable
        (fun z : CoordinateSpace (2 * n) ↦ ⟪G t z - G t₀ z, G t z - G t₀ z⟫_ℂ) := by
      have hcd : Continuous (fun z ↦ G t z - G t₀ z) :=
        (hG_cd ht).continuous.sub (hG_cd ht₀_pos).continuous
      refine (hcd.inner hcd).integrable_of_hasCompactSupport
        (((hG_supp ht).sub (hG_supp ht₀_pos)).mono
          (Function.support_subset_iff'.mpr fun z hz ↦ by
            have h0 : G t z - G t₀ z = 0 := Function.notMem_support.mp hz
            simp [h0]))
    rw [inner_self_eq_norm_sq, ← integral_re hint_diff] at hre
    rw [hre]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      inner_self_eq_norm_sq (G t z - G t₀ z))
  -- Bound `‖G t z - G t₀ z‖ ^ 2` uniformly on `[t₀/2, 2*t₀] × K`.
  let I : Set ℝ := Icc (t₀ / 2) (2 * t₀)
  have hI_sub : I ⊆ Ioi (0 : ℝ) := fun t ht ↦
    lt_of_lt_of_le (by positivity : (0 : ℝ) < t₀ / 2) ht.1
  have hIK_comp : IsCompact (I ×ˢ K) := isCompact_Icc.prod hK_comp
  have hdiff_cont : ContinuousOn
      (fun p : ℝ × CoordinateSpace (2 * n) ↦ ‖G p.1 p.2 - G t₀ p.2‖ ^ 2) (I ×ˢ K) := by
    refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
    exact (hG_cont.mono (Set.prod_mono hI_sub (subset_univ K))).sub
      (((hG_cd ht₀_pos).continuous.comp continuous_snd).continuousOn)
  obtain ⟨M, hM⟩ := hIK_comp.exists_bound_of_continuousOn hdiff_cont
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hlim_sq : Tendsto (fun t : ℝ ↦ ‖F t - F t₀‖ ^ 2) (𝓝[Ioi 0] t₀) (𝓝 0) := by
    have hlim_int : Tendsto (fun t : ℝ ↦ ∫ z : CoordinateSpace (2 * n), ‖G t z - G t₀ z‖ ^ 2)
        (𝓝[Ioi 0] t₀) (𝓝 (∫ _z : CoordinateSpace (2 * n), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (K.indicator fun _ ↦ max M 0) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact (((hG_cd ht).continuous.sub
          (hG_cd ht₀_pos).continuous).norm.pow 2).aestronglyMeasurable
      · have hI_mem : I ∈ 𝓝[Ioi (0 : ℝ)] t₀ :=
          nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith))
        filter_upwards [hI_mem] with t ht
        refine Filter.Eventually.of_forall fun z ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hz : z ∈ K
        · rw [Set.indicator_of_mem hz]
          have hb := hM (t, z) ⟨ht, hz⟩
          rw [Real.norm_of_nonneg (sq_nonneg _)] at hb
          exact hb.trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hz]
          have h1 : G t z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hG_sub (hI_sub ht) h)
          have h2 : G t₀ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hG_sub ht₀_pos h)
          simp [h1, h2]
      · exact (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator
          hK_comp.measurableSet
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        have hpair : ContinuousWithinAt (fun t : ℝ ↦ (t, z)) (Ioi (0 : ℝ)) t₀ :=
          continuousWithinAt_id.prodMk continuousWithinAt_const
        have hG_t : ContinuousWithinAt (fun t : ℝ ↦ G t z) (Ioi (0 : ℝ)) t₀ :=
          ContinuousWithinAt.comp (g := fun p : ℝ × CoordinateSpace (2 * n) ↦ G p.1 p.2)
            (f := fun t : ℝ ↦ (t, z))
            (hG_cont (t₀, z) ⟨ht₀_pos, Set.mem_univ z⟩) hpair
            (fun t ht ↦ ⟨ht, Set.mem_univ z⟩)
        simpa using ((hG_t.sub
          (continuousWithinAt_const (b := G t₀ z))).norm.tendsto.pow 2)
    rw [integral_zero] at hlim_int
    refine hlim_int.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hnorm_sq t ht).symm
  have hlim_norm : Tendsto (fun t : ℝ ↦ ‖F t - F t₀‖) (𝓝[Ioi 0] t₀) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm

/-- Elementary bound `(4 * π * ε * t)⁻¹ ^ n * t ^ (2 * n) ≤ (ε⁻¹ ^ n * (1 + t ^ n)) ^ 2` for
`0 < ε ≤ 1` and `0 < t`. -/
private theorem heatKernel_l2_weight_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * (ε * t))⁻¹ ^ n * t ^ (2 * n) ≤ (ε⁻¹ ^ n * (1 + t ^ n)) ^ 2 := by
  have h4pi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
  have h4pi_inv : (4 * Real.pi)⁻¹ ^ n ≤ 1 :=
    pow_le_one₀ (by positivity) ((inv_le_one₀ (by positivity)).mpr h4pi)
  have heps_inv : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have heps_le : ε⁻¹ ^ n ≤ (ε⁻¹ ^ n) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ n := one_le_pow₀ heps_inv
    nlinarith
  have ht_le : t ^ n ≤ (1 + t ^ n) ^ 2 := by
    have htn : 0 ≤ t ^ n := pow_nonneg ht.le n
    nlinarith
  have hrew : (4 * Real.pi * (ε * t))⁻¹ ^ n * t ^ (2 * n) =
      (4 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n * t ^ n := by
    have h2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, pow_add]
    rw [h2n, inv_pow, inv_pow, inv_pow, mul_pow, mul_pow, mul_pow]
    field_simp [ht.ne', hε.ne', Real.pi_pos.ne']
  rw [hrew, mul_pow]
  calc (4 * Real.pi)⁻¹ ^ n * ε⁻¹ ^ n * t ^ n
      ≤ 1 * (ε⁻¹ ^ n) ^ 2 * (1 + t ^ n) ^ 2 :=
        mul_le_mul (mul_le_mul h4pi_inv heps_le (by positivity) zero_le_one)
          ht_le (by positivity) (by positivity)
    _ = (ε⁻¹ ^ n) ^ 2 * (1 + t ^ n) ^ 2 := by ring

/-- Weak resolvent identity for the local flat-ball parametrix: if `P` and `R` represent the
Bochner integrals of the cutoff heat kernel and its flat-resolvent residual, then
`K_p a - P = R_{q, ε}^{n+1} R`. -/
private theorem flatBall_parametrix_weak_eq
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {U : Set (CoordinateSpace (2 * n))} (hU : IsOpen U) (hU_sub : U ⊆ chartDomain eE x₀)
    (hflat : ∀ w ∈ U, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ w),
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ w) v₁ v₂)
    (y₀ : CoordinateSpace (2 * n)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball y₀ (7 * r) ⊆ U)
    (χ ηU η₁ : CoordinateSpace (2 * n) → ℝ)
    (hηU_cd : ContDiff ℝ ∞ ηU) (hηU_supp : HasCompactSupport ηU)
    (hηU_sub : tsupport ηU ⊆ Metric.ball y₀ (5 * r))
    (hηU_one : ∀ w ∈ closedBall y₀ (4 * r), ηU w = 1)
    (hη₁_one : ∀ w ∈ closedBall y₀ (5 * r), η₁ w = 1)
    {ζ : CoordinateSpace (2 * n) → ℝ} (hζ_def : ∀ w, ζ w = (1 - χ w) * η₁ w)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (p : CoordinateSpace (2 * n)) (hp : p ∈ Metric.ball y₀ (2 * r))
    (a : ↥(zeroQSubmodule n q))
    {gFun ψFun : ℝ → CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)}
    (hg_def : ∀ t x, gFun t x = ((χ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a)
    (hg_cd : ∀ t, ContDiff ℝ ∞ (gFun t)) (hg_supp : ∀ t, HasCompactSupport (gFun t))
    (hg_sub4 : ∀ t, tsupport (gFun t) ⊆ Metric.ball y₀ (4 * r))
    (hg_subU : ∀ t, tsupport (gFun t) ⊆ U)
    (hf_cd : ∀ t, ContDiff ℝ ∞ (fun x ↦ ((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ)))
    (hf_supp : ∀ t, HasCompactSupport (fun x ↦ ((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ)))
    (fS : ℝ → 𝓢(CoordinateSpace (2 * n), ℂ))
    (hfS_apply : ∀ t x, fS t x = ((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ))
    (hψ_def : ∀ t x, ψFun t x = ((ηU x : ℂ) * ((flatResolventOp n ε)^[n + 1] (fS t)) x) • a)
    (hψ_cd : ∀ t, ContDiff ℝ ∞ (ψFun t)) (hψ_supp : ∀ t, HasCompactSupport (ψFun t))
    (hψ_subU : ∀ t, tsupport (ψFun t) ⊆ U)
    (P R : DolbeaultL2 E M q)
    (hFg_int : IntegrableOn (fun t : ℝ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) •
      embedL2 q (pushChartZeroQ eE x₀ (gFun t) (hg_cd t) (hg_supp t)
        ((hg_subU t).trans hU_sub))) (Ioi (0 : ℝ)) volume)
    (hFψ_int : IntegrableOn (fun t : ℝ ↦ ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) •
      embedL2 q (pushChartZeroQ eE x₀ (ψFun t) (hψ_cd t) (hψ_supp t)
        ((hψ_subU t).trans hU_sub))) (Ioi (0 : ℝ)) volume)
    (hP_def : P = ∫ t in Ioi (0 : ℝ), ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) •
      embedL2 q (pushChartZeroQ eE x₀ (gFun t) (hg_cd t) (hg_supp t)
        ((hg_subU t).trans hU_sub)))
    (hR_def : R = ∫ t in Ioi (0 : ℝ), ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) •
      embedL2 q (pushChartZeroQ eE x₀ (ψFun t) (hψ_cd t) (hψ_supp t)
        ((hψ_subU t).trans hU_sub))) :
    resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ p)
        (chartLiftZeroQFiber eE x₀ q
          (hU_sub (hball (Metric.ball_subset_ball (by linarith) hp))) a) - P =
      (dolbeaultResolvent hJ q ε hε ^ (n + 1)) R := by
  have hn : Module.finrank ℂ E = n := by
    rw [eE.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hpU : p ∈ U := hball (Metric.ball_subset_ball (by linarith) hp)
  have hpD : p ∈ chartDomain eE x₀ := hU_sub hpU
  have hηU_C_cd : ContDiff ℝ ∞ (fun w : CoordinateSpace (2 * n) ↦ (ηU w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hηU_cd
  have hηU_C_supp : HasCompactSupport (fun w : CoordinateSpace (2 * n) ↦ (ηU w : ℂ)) :=
    hηU_supp.comp_left Complex.ofReal_zero
  let ηU_S : 𝓢(CoordinateSpace (2 * n), ℂ) := hηU_C_supp.toSchwartzMap hηU_C_cd
  have hηU_S_apply (w : CoordinateSpace (2 * n)) : ηU_S w = (ηU w : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun hηU_C_supp hηU_C_cd w
  have hηU_S_eq : (ηU_S : CoordinateSpace (2 * n) → ℂ) = fun w ↦ (ηU w : ℂ) :=
    funext hηU_S_apply
  have hηU_S_supp : HasCompactSupport (ηU_S : CoordinateSpace (2 * n) → ℂ) := by
    rw [hηU_S_eq]; exact hηU_C_supp
  have hηU_S_sub : tsupport (ηU_S : CoordinateSpace (2 * n) → ℂ) ⊆ chartDomain eE x₀ := by
    rw [hηU_S_eq]
    have hsub : tsupport (fun w : CoordinateSpace (2 * n) ↦ (ηU w : ℂ)) ⊆ tsupport ηU :=
      closure_mono (Function.support_subset_iff'.mpr fun w hw ↦ by
        simp [Function.notMem_support.mp hw])
    exact hsub.trans (hηU_sub.trans ((Metric.ball_subset_ball (by linarith)).trans
      (hball.trans hU_sub)))
  let weight (t : ℝ) : ℝ := (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)
  let Fg (t : ℝ) : DolbeaultL2 E M q :=
    embedL2 q (pushChartZeroQ eE x₀ (gFun t) (hg_cd t) (hg_supp t) ((hg_subU t).trans hU_sub))
  let Fψ (t : ℝ) : DolbeaultL2 E M q :=
    embedL2 q (pushChartZeroQ eE x₀ (ψFun t) (hψ_cd t) (hψ_supp t) ((hψ_subU t).trans hU_sub))
  have hinner_int_left (w : DolbeaultL2 E M q) {F : ℝ → DolbeaultL2 E M q}
      (hF : IntegrableOn F (Ioi (0 : ℝ)) volume) :
      ⟪∫ t in Ioi (0 : ℝ), F t, w⟫_ℂ = ∫ t in Ioi (0 : ℝ), ⟪F t, w⟫_ℂ := by
    have h1 : (∫ t in Ioi (0 : ℝ), ⟪w, F t⟫_ℂ) = ⟪w, ∫ t in Ioi (0 : ℝ), F t⟫_ℂ :=
      ((innerSL ℂ w).restrictScalars ℝ).integral_comp_comm hF
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [inner_conj_symm, ← integral_conj] at h2
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact inner_conj_symm _ _
  have hweak (γ : (ofComplexManifold E M).typeForms (F := ℂ) 0 q) :
      ⟪resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ p)
            (chartLiftZeroQFiber eE x₀ q hpD a) - P,
          embedL2 q ((oneAddSmulLaplacian q ε ^ (n + 1)) γ)⟫_ℂ =
        ⟪R, embedL2 q γ⟫_ℂ := by
    let φγ : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
      (hasCompactSupport_mul_chartZeroQ eE x₀ hηU_S_supp γ).toSchwartzMap
        (contDiff_mul_chartZeroQ eE x₀ ηU_S hηU_S_sub γ)
    have hφγ_apply (x : CoordinateSpace (2 * n)) :
        φγ x = (ηU x : ℂ) • chartZeroQ eE x₀ γ x := by
      dsimp only [φγ]
      rw [HasCompactSupport.toSchwartzMap_toFun, hηU_S_apply]
    have hflat_pow : ∀ x ∈ Metric.ball y₀ (4 * r),
        chartZeroQ eE x₀ ((oneAddSmulLaplacian q ε ^ (n + 1)) γ) x =
          ((flatResolventOp n ε)^[n + 1] φγ) x := fun x hx ↦
      chartZeroQ_oneAddSmulLaplacian_pow_eq_flat hJ eE x₀ q hU hU_sub
        Metric.isOpen_ball ((Metric.ball_subset_ball (by linarith)).trans hball) hflat
        ηU_S hηU_S_supp hηU_S_sub
        (fun w hw ↦ by rw [hηU_S_apply, hηU_one w (Metric.ball_subset_closedBall hw),
          Complex.ofReal_one])
        ε γ (n + 1) hx
    have hK_inner :
        ⟪resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ p)
              (chartLiftZeroQFiber eE x₀ q hpD a),
            embedL2 q ((oneAddSmulLaplacian q ε ^ (n + 1)) γ)⟫_ℂ =
          ⟪a, φγ p⟫_ℂ := by
      have h1 := resolventKernelOp_inner_oneAddSmulLaplacian_pow hJ q ε hε hε1
        (chartPt eE x₀ p) (chartLiftZeroQFiber eE x₀ q hpD a) γ
      rw [hn] at h1
      rw [h1, ← chartLiftZeroQFiber_chartZeroQ eE x₀ γ hpD,
        zeroQFiber_inner_chartLiftZeroQFiber_of_flat eE x₀ q hpD (hflat p hpU),
        hφγ_apply, hηU_one p (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hp)), Complex.ofReal_one, one_smul]
    have hP_pt (t : ℝ) :
        ⟪weight t • Fg t, embedL2 q ((oneAddSmulLaplacian q ε ^ (n + 1)) γ)⟫_ℂ =
          weight t • ∫ x : CoordinateSpace (2 * n),
            ⟪gFun t x, ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ := by
      rw [inner_smul_left_eq_smul]
      congr 1
      rw [inner_embedL2_pushChartZeroQ_of_flat eE x₀ hU_sub hflat
        (hg_cd t) (hg_supp t) (hg_subU t)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (gFun t)
      · rw [hflat_pow x (hg_sub4 t hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hR_pt (t : ℝ) :
        ⟪weight t • Fψ t, embedL2 q γ⟫_ℂ =
          weight t • ∫ x : CoordinateSpace (2 * n),
            ⟪((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a,
              ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ := by
      rw [inner_smul_left_eq_smul]
      congr 1
      rw [inner_embedL2_pushChartZeroQ_of_flat eE x₀ hU_sub hflat
        (hψ_cd t) (hψ_supp t) (hψ_subU t)]
      let La : ℂ →L[ℂ] ↥(zeroQSubmodule n q) :=
        (LinearMap.toSpanSingleton ℂ ↥(zeroQSubmodule n q) a).toContinuousLinearMap
      let s_ζh : 𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q)) :=
        (fS t).postcompCLM (La.restrictScalars ℝ)
      have hstep1 :
          (∫ x : CoordinateSpace (2 * n), ⟪ψFun t x, chartZeroQ eE x₀ γ x⟫_ℂ) =
          ∫ x : CoordinateSpace (2 * n),
            ⟪((flatResolventOp n ε)^[n + 1] s_ζh) x, φγ x⟫_ℂ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only [s_ζh]
        rw [flatResolventOp_iterate_postcompCLM, SchwartzMap.postcompCLM_apply, hφγ_apply,
          hψ_def t x]
        change ⟪((ηU x : ℂ) * ((flatResolventOp n ε)^[n + 1] (fS t)) x) • a,
            chartZeroQ eE x₀ γ x⟫_ℂ =
          ⟪(((flatResolventOp n ε)^[n + 1] (fS t)) x) • a,
            (ηU x : ℂ) • chartZeroQ eE x₀ γ x⟫_ℂ
        rw [mul_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [hstep1, ← integral_inner_flatResolventOp_iterate_right n ε (n + 1) s_ζh φγ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [s_ζh]
      rw [SchwartzMap.postcompCLM_apply]
      change ⟪(fS t x) • a, ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ = _
      rw [hfS_apply]
    have hP_inner :
        ⟪P, embedL2 q ((oneAddSmulLaplacian q ε ^ (n + 1)) γ)⟫_ℂ =
          ∫ t in Ioi (0 : ℝ), weight t •
            ∫ x : CoordinateSpace (2 * n),
              ⟪gFun t x, ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ := by
      rw [hP_def, hinner_int_left _ hFg_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hP_pt t
    have hR_inner :
        ⟪R, embedL2 q γ⟫_ℂ =
          ∫ t in Ioi (0 : ℝ), weight t •
            ∫ x : CoordinateSpace (2 * n),
              ⟪((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a,
                ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ := by
      rw [hR_def, hinner_int_left _ hFψ_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hR_pt t
    have hsc_int {α : DolbeaultL2 E M q} {F : ℝ → DolbeaultL2 E M q}
        (hF : IntegrableOn F (Ioi (0 : ℝ)) volume)
        {g : ℝ → ℂ} (hg_eq : ∀ t, ⟪F t, α⟫_ℂ = g t) :
        IntegrableOn g (Ioi (0 : ℝ)) volume :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (((innerSL ℂ α).restrictScalars ℝ).integrable_comp hF)).congr
        (Filter.Eventually.of_forall fun t ↦ by
          change starRingEnd ℂ ⟪α, F t⟫_ℂ = g t
          rw [inner_conj_symm, hg_eq t])
    have hP_int_sc : IntegrableOn (fun t : ℝ ↦ weight t •
        ∫ x : CoordinateSpace (2 * n),
          ⟪gFun t x, ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ) (Ioi (0 : ℝ)) volume :=
      hsc_int hFg_int hP_pt
    have hR_int_sc : IntegrableOn (fun t : ℝ ↦ weight t •
        ∫ x : CoordinateSpace (2 * n),
          ⟪((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a,
            ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ) (Ioi (0 : ℝ)) volume :=
      hsc_int hFψ_int hR_pt
    have hPR_sum : ⟪P, embedL2 q ((oneAddSmulLaplacian q ε ^ (n + 1)) γ)⟫_ℂ +
        ⟪R, embedL2 q γ⟫_ℂ = ⟪a, φγ p⟫_ℂ := by
      rw [hP_inner, hR_inner, ← integral_add hP_int_sc hR_int_sc,
        ← integral_heatKernel_inner_flatResolventOp_pow n hε p a φγ]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← smul_add]
      congr 1
      have hint1 : Integrable (fun x : CoordinateSpace (2 * n) ↦
          ⟪gFun t x, ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ) :=
        ((hg_cd t).continuous.inner
          ((flatResolventOp n ε)^[n + 1] φγ).continuous).integrable_of_hasCompactSupport
          ((hg_supp t).mono (Function.support_subset_iff'.mpr fun x hx ↦ by
            simp [Function.notMem_support.mp hx]))
      have hint2 : Integrable (fun x : CoordinateSpace (2 * n) ↦
          ⟪((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a,
            ((flatResolventOp n ε)^[n + 1] φγ) x⟫_ℂ) :=
        (((hf_cd t).continuous.smul continuous_const).inner
          ((flatResolventOp n ε)^[n + 1] φγ).continuous).integrable_of_hasCompactSupport
          ((hf_supp t).mono (Function.support_subset_iff'.mpr fun x hx ↦ by
            simp [Function.notMem_support.mp hx]))
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (((flatResolventOp n ε)^[n + 1] φγ :
          𝓢(CoordinateSpace (2 * n), ↥(zeroQSubmodule n q))) : _ → _)
      · have hx5 : x ∈ Metric.ball y₀ (5 * r) := by
          have hts1 := tsupport_flatResolventOp_iterate_subset n ε (n + 1) φγ hx
          have hts2 : tsupport (φγ : CoordinateSpace (2 * n) → ↥(zeroQSubmodule n q)) ⊆
              tsupport ηU :=
            closure_mono (Function.support_subset_iff'.mpr fun w hw ↦ by
              rw [hφγ_apply, Function.notMem_support.mp hw, Complex.ofReal_zero, zero_smul])
          exact hηU_sub (hts2 hts1)
        have hsum : χ x + ζ x = 1 := by
          rw [hζ_def, hη₁_one x (Metric.ball_subset_closedBall hx5)]; ring
        rw [hg_def t x, ← inner_add_left, ← add_smul]
        exact congrArg (⟪· • a, _⟫_ℂ) (by rw [← Complex.ofReal_add, ← add_mul, hsum, one_mul])
      · rw [image_eq_zero_of_notMem_tsupport hx]; simp
    rw [inner_sub_left, hK_inner]
    linear_combination -hPR_sum
  refine dolbeaultL2_ext_inner fun α ↦ ?_
  let γ := resolventPowSmooth hJ q ε hε hε1 (n + 1) α
  have hiter : ∀ k : ℕ, Function.Injective (dolbeaultResolvent hJ q ε hε ^ k) := fun k ↦ by
    induction k with
    | zero => simpa using Function.injective_id
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def]
      exact (dolbeaultResolvent_injective hJ q ε hε).comp ih
  have hα_eq : embedL2 q ((oneAddSmulLaplacian q ε ^ (n + 1)) γ) = embedL2 q α :=
    hiter (n + 1)
      (by rw [dolbeaultResolvent_pow_oneAddSmulLaplacian_pow, embedL2_resolventPowSmooth])
  have hsymm_pow : ∀ (k : ℕ) (w₁ w₂ : DolbeaultL2 E M q),
      ⟪w₁, (dolbeaultResolvent hJ q ε hε ^ k) w₂⟫_ℂ =
        ⟪(dolbeaultResolvent hJ q ε hε ^ k) w₁, w₂⟫_ℂ := fun k ↦ by
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro w₁ w₂
      have hsymm : ∀ u v : DolbeaultL2 E M q,
          ⟪u, dolbeaultResolvent hJ q ε hε v⟫_ℂ = ⟪dolbeaultResolvent hJ q ε hε u, v⟫_ℂ :=
        fun u v ↦ (dolbeaultResolvent_isSymmetric hJ q ε hε u v).symm
      conv_lhs => rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      conv_rhs => rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hsymm, ih]
  have h1 := hweak γ
  rw [hα_eq, embedL2_resolventPowSmooth, hsymm_pow] at h1
  rw [← inner_conj_symm (embedL2 q α), ← inner_conj_symm (embedL2 q α), h1]

/-- Helper: construct a smooth `[0, 1]`-valued cutoff equal to `1` on `closedBall y₀ a` and
supported inside `ball y₀ b` whenever `a < b`. -/
private theorem exists_smooth_cutoff_ball {n : ℕ} (y₀ : CoordinateSpace (2 * n))
    {a b : ℝ} (hab : a < b) :
    ∃ φ : CoordinateSpace (2 * n) → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ w ∈ closedBall y₀ a, φ w = 1) ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.ball y₀ b ∧ ∀ w, φ w ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨φ, hφ_md, hφ_one, -, hφ_sub, hφ_Icc⟩ :=
    (isCompact_closedBall y₀ a).exists_contMDiff_one_nhds_tsupport_subset
      (I := 𝓘(ℝ, CoordinateSpace (2 * n))) Metric.isOpen_ball
      (Metric.closedBall_subset_ball hab)
  exact ⟨φ, contMDiff_iff_contDiff.mp hφ_md, fun w hw ↦ hφ_one.self_of_nhdsSet w hw,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ b)
      ((subset_tsupport φ).trans (hφ_sub.trans Metric.ball_subset_closedBall)), hφ_sub, hφ_Icc⟩

/-- **Arbitrary-order local flat-ball resolvent parametrix**: given a smooth cutoff `χ`
supported in `ball y₀ (4 * r)` with `χ = 1` on `closedBall y₀ (3 * r)` on a flat ball
`ball y₀ (7 * r) ⊆ U ⊆ chartDomain eE x₀`, for every decay order `N : ℕ` there exists `C ≥ 0`
such that for all `0 < ε ≤ 1`, `p ∈ ball y₀ (2 * r)`, and `a : zeroQSubmodule n q`, there is
a `DolbeaultL2` parametrix `P` satisfying the explicit Bochner-integral pairing formula,
`‖P‖ ≤ 2 * ε⁻¹ ^ n * ‖a‖`, and `‖K_p a - P‖ ≤ C * ε ^ N * ‖a‖`. -/
public theorem exists_flatBall_parametrix_error_le
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {U : Set (CoordinateSpace (2 * n))} (hU : IsOpen U) (hU_sub : U ⊆ chartDomain eE x₀)
    (hflat : ∀ w ∈ U, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ w),
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ w) v₁ v₂)
    (y₀ : CoordinateSpace (2 * n)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball y₀ (7 * r) ⊆ U)
    (χ : CoordinateSpace (2 * n) → ℝ)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Metric.ball y₀ (4 * r)) (hχ_Icc : ∀ w, χ w ∈ Icc (0 : ℝ) 1)
    (hχ_one : ∀ w ∈ closedBall y₀ (3 * r), χ w = 1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
        {p : CoordinateSpace (2 * n)} (hp : p ∈ Metric.ball y₀ (2 * r))
        (a : ↥(zeroQSubmodule n q)),
        ∃ P : DolbeaultL2 E M q,
          (∀ w : DolbeaultL2 E M q,
            ⟪w, P⟫_ℂ = ∫ t in Ioi (0 : ℝ), ((n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)) •
              ⟪w, embedL2 q (pushChartZeroQ eE x₀
                (fun x ↦ ((χ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a)
                (by
                  refine (Complex.ofRealCLM.contDiff.comp (hχ_cd.mul ?_)).smul contDiff_const
                  simp_rw [dHeatKern_apply]
                  exact contDiff_const.mul (Real.contDiff_exp.comp
                    (((contDiff_norm_sq ℝ).comp
                      (contDiff_id.sub contDiff_const)).neg.div_const _)))
                (hχ_supp.mono (Function.support_subset_iff'.mpr fun x hx ↦ by
                  simp [Function.notMem_support.mp hx]))
                ((closure_mono (Function.support_subset_iff'.mpr fun x hx ↦ by
                  simp [Function.notMem_support.mp hx])).trans
                  (hχ_sub.trans ((Metric.ball_subset_ball (by linarith)).trans
                    (hball.trans hU_sub)))))⟫_ℂ) ∧
          ‖P‖ ≤ 2 * ε⁻¹ ^ n * ‖a‖ ∧
          ‖resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ p)
              (chartLiftZeroQFiber eE x₀ q
                (hU_sub (hball (Metric.ball_subset_ball (by linarith) hp))) a) - P‖ ≤
            C * ε ^ N * ‖a‖ := by
  obtain ⟨ηU, hηU_cd, hηU_one, hηU_supp, hηU_sub, hηU_Icc⟩ :=
    exists_smooth_cutoff_ball y₀ (a := 4 * r) (b := 5 * r) (by linarith)
  obtain ⟨η₁, hη₁_cd, hη₁_one, -, hη₁_sub, -⟩ :=
    exists_smooth_cutoff_ball y₀ (a := 5 * r) (b := 6 * r) (by linarith)
  let ζ : CoordinateSpace (2 * n) → ℝ := fun w ↦ (1 - χ w) * η₁ w
  have hζ_cd : ContDiff ℝ ∞ ζ := (contDiff_const.sub hχ_cd).mul hη₁_cd
  have hζ_sub_6 : tsupport ζ ⊆ Metric.ball y₀ (6 * r) :=
    (closure_mono (Function.support_mul_subset_right _ _)).trans hη₁_sub
  have hζ_supp : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (6 * r))
      ((subset_tsupport ζ).trans (hζ_sub_6.trans Metric.ball_subset_closedBall))
  have hζ_far : ∀ w ∈ tsupport ζ, 3 * r ≤ ‖w - y₀‖ := by
    intro w hw; by_contra hlt; push Not at hlt
    have hw_open : w ∈ Metric.ball y₀ (3 * r) := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
    have hev : ζ =ᶠ[𝓝 w] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw_open] with x hx
      simp [ζ, hχ_one x (Metric.ball_subset_closedBall hx)]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hw
  obtain ⟨Cdec, hCdec_nn, hCdec⟩ :=
    exists_norm_flatResolventOp_iterate_cutoff_heatKernel_le y₀ hr ζ hζ_cd hζ_supp hζ_far
      (n + 1) N
  have hηU_C_cd : ContDiff ℝ ∞ (fun w : CoordinateSpace (2 * n) ↦ (ηU w : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hηU_cd
  let vol5 : ℝ := (volume (closedBall y₀ (5 * r))).toReal
  have hvol5_nn : 0 ≤ vol5 := ENNReal.toReal_nonneg
  let CR : ℝ := (n.factorial : ℝ)⁻¹ * Real.sqrt vol5 * Cdec * 2
  refine ⟨CR, by positivity, fun {ε} hε hε1 {p} hp a ↦ ?_⟩
  let weight (t : ℝ) : ℝ := (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)
  -- Smoothness and support of `g_t` (for `P`) and scalar `f_t` (for `R`).
  have hhk_cd (t : ℝ) : ContDiff ℝ ∞ (fun x : CoordinateSpace (2 * n) ↦
      dHeatKern n (ε * t) (x - p)) := by
    simp_rw [dHeatKern_apply]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const _))
  let gFun (t : ℝ) (x : CoordinateSpace (2 * n)) : ↥(zeroQSubmodule n q) :=
    ((χ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a
  have hg_cd (t : ℝ) : ContDiff ℝ ∞ (gFun t) :=
    (Complex.ofRealCLM.contDiff.comp (hχ_cd.mul (hhk_cd t))).smul contDiff_const
  have hg_sub4 (t : ℝ) : tsupport (gFun t) ⊆ Metric.ball y₀ (4 * r) :=
    (closure_mono (Function.support_subset_iff'.mpr fun x hx ↦ by
      simp [gFun, Function.notMem_support.mp hx])).trans hχ_sub
  have hg_subU (t : ℝ) : tsupport (gFun t) ⊆ U :=
    (hg_sub4 t).trans ((Metric.ball_subset_ball (by linarith)).trans hball)
  have hg_supp (t : ℝ) : HasCompactSupport (gFun t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (4 * r))
      ((subset_tsupport _).trans ((hg_sub4 t).trans Metric.ball_subset_closedBall))
  have hf_cd (t : ℝ) : ContDiff ℝ ∞ (fun x : CoordinateSpace (2 * n) ↦
      ((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hζ_cd.mul (hhk_cd t))
  have hf_supp (t : ℝ) : HasCompactSupport (fun x : CoordinateSpace (2 * n) ↦
      ((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ)) :=
    (hζ_supp.mono (Function.support_subset_iff'.mpr fun x hx ↦ by
      simp [Function.notMem_support.mp hx]))
  let fS (t : ℝ) : 𝓢(CoordinateSpace (2 * n), ℂ) := (hf_supp t).toSchwartzMap (hf_cd t)
  have hfS_apply (t : ℝ) (x : CoordinateSpace (2 * n)) :
      fS t x = ((ζ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) :=
    HasCompactSupport.toSchwartzMap_toFun (hf_supp t) (hf_cd t) x
  let ψFun (t : ℝ) (x : CoordinateSpace (2 * n)) : ↥(zeroQSubmodule n q) :=
    ((ηU x : ℂ) * ((flatResolventOp n ε)^[n + 1] (fS t)) x) • a
  have hψ_cd (t : ℝ) : ContDiff ℝ ∞ (ψFun t) := by
    have hsch : ContDiff ℝ ∞
        (((flatResolventOp n ε)^[n + 1] (fS t) : 𝓢(CoordinateSpace (2 * n), ℂ)) :
          CoordinateSpace (2 * n) → ℂ) :=
      ((flatResolventOp n ε)^[n + 1] (fS t)).smooth ⊤
    exact (hηU_C_cd.mul hsch).smul contDiff_const
  have hψ_sub5 (t : ℝ) : tsupport (ψFun t) ⊆ Metric.ball y₀ (5 * r) :=
    (closure_mono (Function.support_subset_iff'.mpr fun x hx ↦ by
      simp [ψFun, Function.notMem_support.mp hx])).trans hηU_sub
  have hψ_subU (t : ℝ) : tsupport (ψFun t) ⊆ U :=
    (hψ_sub5 t).trans ((Metric.ball_subset_ball (by linarith)).trans hball)
  have hψ_supp (t : ℝ) : HasCompactSupport (ψFun t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (5 * r))
      ((subset_tsupport _).trans ((hψ_sub5 t).trans Metric.ball_subset_closedBall))
  let Fg (t : ℝ) : DolbeaultL2 E M q :=
    embedL2 q (pushChartZeroQ eE x₀ (gFun t) (hg_cd t) (hg_supp t) ((hg_subU t).trans hU_sub))
  let Fψ (t : ℝ) : DolbeaultL2 E M q :=
    embedL2 q (pushChartZeroQ eE x₀ (ψFun t) (hψ_cd t) (hψ_supp t) ((hψ_subU t).trans hU_sub))
  -- Continuity on `Ioi 0` for `Fg` and `Fψ`.
  have hFg_cont : ContinuousOn Fg (Ioi (0 : ℝ)) := by
    have hG_joint : ContinuousOn (fun q' : ℝ × CoordinateSpace (2 * n) ↦ gFun q'.1 q'.2)
        (Ioi (0 : ℝ) ×ˢ Set.univ) := by
      have hsc : ContinuousOn (fun q' : ℝ × CoordinateSpace (2 * n) ↦
          ((χ q'.2 * dHeatKern n (ε * q'.1) (q'.2 - p) : ℝ) : ℂ)) (Ioi (0 : ℝ) ×ˢ Set.univ) := by
        refine Complex.continuous_ofReal.comp_continuousOn
          ((hχ_cd.continuous.comp continuous_snd).continuousOn.mul ?_)
        simp_rw [dHeatKern_apply]
        have h1 : ContinuousOn (fun q' : ℝ × CoordinateSpace (2 * n) ↦
            (2 * Real.pi * (ε * q'.1))⁻¹ ^ n) (Ioi (0 : ℝ) ×ˢ Set.univ) := by
          refine ContinuousOn.pow ?_ n
          refine ContinuousOn.inv₀
            (continuousOn_const.mul (continuousOn_const.mul continuousOn_fst)) ?_
          intro q' hq'
          exact (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hε hq'.1)).ne'
        have h2 : ContinuousOn (fun q' : ℝ × CoordinateSpace (2 * n) ↦
            Real.exp (-(‖q'.2 - p‖ ^ 2) / (2 * (ε * q'.1)))) (Ioi (0 : ℝ) ×ˢ Set.univ) := by
          refine Real.continuous_exp.comp_continuousOn
            ((((continuous_snd.sub continuous_const).norm.pow 2).neg.continuousOn).div
              (continuousOn_const.mul (continuousOn_const.mul continuousOn_fst))
              fun q' hq' ↦ (mul_pos two_pos (mul_pos hε hq'.1)).ne')
        exact h1.mul h2
      exact hsc.smul continuousOn_const
    exact (continuousOn_embedL2_pushChartZeroQ_of_flat eE x₀ hU_sub
      (isCompact_closedBall y₀ (4 * r))
      ((Metric.closedBall_subset_ball (by linarith : 4 * r < 7 * r)).trans hball) hflat
      gFun (fun {t} _ ↦ hg_cd t) (fun {t} _ ↦ hg_supp t)
      (fun {t} _ ↦ (hg_sub4 t).trans Metric.ball_subset_closedBall) hG_joint).congr
      fun t ht ↦ by simp [Fg, show 0 < t from ht]
  have hFψ_cont : ContinuousOn Fψ (Ioi (0 : ℝ)) := by
    have hsch_joint := continuousOn_flatResolventOp_iterate_cutoff_heatKernel ζ hζ_cd hε p
      fS (fun {t} _ w ↦ hfS_apply t w) (n + 1)
    have hG_joint : ContinuousOn (fun q' : ℝ × CoordinateSpace (2 * n) ↦ ψFun q'.1 q'.2)
        (Ioi (0 : ℝ) ×ˢ Set.univ) :=
      ((hηU_C_cd.continuous.comp continuous_snd).continuousOn.mul hsch_joint).smul
        continuousOn_const
    exact (continuousOn_embedL2_pushChartZeroQ_of_flat eE x₀ hU_sub
      (isCompact_closedBall y₀ (5 * r))
      ((Metric.closedBall_subset_ball (by linarith : 5 * r < 7 * r)).trans hball) hflat
      ψFun (fun {t} _ ↦ hψ_cd t) (fun {t} _ ↦ hψ_supp t)
      (fun {t} _ ↦ (hψ_sub5 t).trans Metric.ball_subset_closedBall) hG_joint).congr
      fun t ht ↦ by simp [Fψ, show 0 < t from ht]
  -- Norm bounds for `weight t • Fg t` and `weight t • Fψ t`.
  have hFg_norm {t : ℝ} (ht : 0 < t) :
      ‖weight t • Fg t‖ ≤
        ((n.factorial : ℝ)⁻¹ * ε⁻¹ ^ n * ‖a‖) * ((1 + t ^ n) * Real.exp (-t)) := by
    have hsq : ‖Fg t‖ ^ 2 ≤ ‖a‖ ^ 2 * (4 * Real.pi * (ε * t))⁻¹ ^ n := by
      rw [norm_embedL2_pushChartZeroQ_sq_of_flat eE x₀ hU_sub hflat
        (hg_cd t) (hg_supp t) (hg_subU t)]
      have hrew : (fun x : CoordinateSpace (2 * n) ↦ ‖gFun t x‖ ^ 2) =
          fun x ↦ ‖a‖ ^ 2 * (χ x ^ 2 * (dHeatKern n (ε * t) (x - p) *
            dHeatKern n (ε * t) (x - p))) := by
        funext x
        simp only [gFun, norm_smul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (hχ_Icc x).1 (heatKernel_nonneg n (mul_pos hε ht) _))]
        ring
      rw [hrew, MeasureTheory.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hint_rhs : Integrable (fun x : CoordinateSpace (2 * n) ↦
          dHeatKern n (ε * t) (x - p) * dHeatKern n (ε * t) (x - p)) := by
        refine (((integrable_dolHeatKernel n (mul_pos hε ht)).comp_sub_right p).const_mul
          ((2 * Real.pi * (ε * t))⁻¹ ^ n)).mono'
          ((hhk_cd t).continuous.mul (hhk_cd t).continuous).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ ?_)
        have hnn := heatKernel_nonneg n (mul_pos hε ht) (x - p)
        rw [Real.norm_of_nonneg (mul_nonneg hnn hnn)]
        refine mul_le_mul_of_nonneg_right ?_ hnn
        rw [dHeatKern_apply]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      have hint_lhs : Integrable (fun x : CoordinateSpace (2 * n) ↦
          χ x ^ 2 * (dHeatKern n (ε * t) (x - p) * dHeatKern n (ε * t) (x - p))) :=
        (((hχ_cd.continuous.pow 2).mul ((hhk_cd t).continuous.mul
          (hhk_cd t).continuous)).integrable_of_hasCompactSupport
          (hχ_supp.mono (Function.support_subset_iff'.mpr fun x hx ↦ by
            simp [Function.notMem_support.mp hx])))
      have hle_int : (∫ x : CoordinateSpace (2 * n),
            χ x ^ 2 * (dHeatKern n (ε * t) (x - p) * dHeatKern n (ε * t) (x - p))) ≤
          ∫ x : CoordinateSpace (2 * n),
            dHeatKern n (ε * t) (x - p) * dHeatKern n (ε * t) (x - p) :=
        integral_mono hint_lhs hint_rhs fun x ↦ by
          have hχ2 : χ x ^ 2 ≤ 1 := by have h := hχ_Icc x; nlinarith [h.1, h.2]
          exact mul_le_of_le_one_left (mul_nonneg (heatKernel_nonneg n (mul_pos hε ht) _)
            (heatKernel_nonneg n (mul_pos hε ht) _)) hχ2
      have hconv : (∫ x : CoordinateSpace (2 * n),
            dHeatKern n (ε * t) (x - p) * dHeatKern n (ε * t) (x - p)) =
          (4 * Real.pi * (ε * t))⁻¹ ^ n := by
        rw [integral_heatKernel_mul_heatKernel n (mul_pos hε ht) (mul_pos hε ht) p p,
          sub_self, heatKernel_zero]
        congr 2; ring
      exact hle_int.trans_eq hconv
    have htn : ‖Fg t‖ * t ^ n ≤ ‖a‖ * (ε⁻¹ ^ n * (1 + t ^ n)) := by
      have hsq2 : (‖Fg t‖ * t ^ n) ^ 2 ≤ (‖a‖ * (ε⁻¹ ^ n * (1 + t ^ n))) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm n 2, mul_pow]
        calc ‖Fg t‖ ^ 2 * t ^ (2 * n)
            ≤ (‖a‖ ^ 2 * (4 * Real.pi * (ε * t))⁻¹ ^ n) * t ^ (2 * n) :=
              mul_le_mul_of_nonneg_right hsq (pow_nonneg ht.le _)
          _ = ‖a‖ ^ 2 * ((4 * Real.pi * (ε * t))⁻¹ ^ n * t ^ (2 * n)) := by ring
          _ ≤ ‖a‖ ^ 2 * (ε⁻¹ ^ n * (1 + t ^ n)) ^ 2 :=
              mul_le_mul_of_nonneg_left (heatKernel_l2_weight_le n hε hε1 ht) (sq_nonneg _)
      nlinarith [show 0 ≤ ‖Fg t‖ * t ^ n by positivity,
        show 0 ≤ ‖a‖ * (ε⁻¹ ^ n * (1 + t ^ n)) by positivity]
    rw [norm_smul, Real.norm_of_nonneg (by dsimp only [weight]; positivity)]
    dsimp only [weight]
    calc (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t) * ‖Fg t‖
        = (n.factorial : ℝ)⁻¹ * Real.exp (-t) * (‖Fg t‖ * t ^ n) := by ring
      _ ≤ (n.factorial : ℝ)⁻¹ * Real.exp (-t) * (‖a‖ * (ε⁻¹ ^ n * (1 + t ^ n))) := by gcongr
      _ = ((n.factorial : ℝ)⁻¹ * ε⁻¹ ^ n * ‖a‖) * ((1 + t ^ n) * Real.exp (-t)) := by ring
  have hFψ_norm {t : ℝ} (ht : 0 < t) :
      ‖weight t • Fψ t‖ ≤
        ((n.factorial : ℝ)⁻¹ * Real.sqrt vol5 * Cdec * ε ^ N * ‖a‖) *
          Real.exp (-((1 / 2 : ℝ) * t)) := by
    have hpt_sq (x : CoordinateSpace (2 * n)) :
        ‖ψFun t x‖ ^ 2 * (t ^ n * Real.exp (-t)) ^ 2 ≤
          (closedBall y₀ (5 * r)).indicator
            (fun _ ↦ (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖) ^ 2) x := by
      by_cases hx : x ∈ closedBall y₀ (5 * r)
      · rw [Set.indicator_of_mem hx, ← mul_pow]
        have h1 : ‖ψFun t x‖ * (t ^ n * Real.exp (-t)) ≤
            Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖ := by
          have hη_le : ‖(ηU x : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (hηU_Icc x).1]; exact (hηU_Icc x).2
          have hψ_le : ‖ψFun t x‖ ≤ ‖((flatResolventOp n ε)^[n + 1] (fS t)) x‖ * ‖a‖ := by
            simp only [ψFun, norm_smul, norm_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_left (norm_nonneg _) hη_le) (norm_nonneg _)
          calc ‖ψFun t x‖ * (t ^ n * Real.exp (-t))
              ≤ (‖((flatResolventOp n ε)^[n + 1] (fS t)) x‖ * (t ^ n * Real.exp (-t))) *
                  ‖a‖ := by nlinarith [show 0 ≤ t ^ n * Real.exp (-t) by positivity]
            _ ≤ (Cdec * Real.exp (-t / 2) * ε ^ N) * ‖a‖ :=
                mul_le_mul_of_nonneg_right
                  (hCdec hε hε1 ht hp x (fS t) (hfS_apply t)) (norm_nonneg _)
        exact pow_le_pow_left₀ (by positivity) h1 2
      · rw [Set.indicator_of_notMem hx]
        have h0 : ψFun t x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hx (Metric.ball_subset_closedBall (hψ_sub5 t h))
        simp [h0]
    have hsq : (‖Fψ t‖ * (t ^ n * Real.exp (-t))) ^ 2 ≤
        (Real.sqrt vol5 * (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖)) ^ 2 := by
      rw [mul_pow, norm_embedL2_pushChartZeroQ_sq_of_flat eE x₀ hU_sub hflat
        (hψ_cd t) (hψ_supp t) (hψ_subU t), ← MeasureTheory.integral_mul_const]
      have hint_l : Integrable (fun x : CoordinateSpace (2 * n) ↦
          ‖ψFun t x‖ ^ 2 * (t ^ n * Real.exp (-t)) ^ 2) :=
        (((hψ_cd t).continuous.norm.pow 2).mul continuous_const).integrable_of_hasCompactSupport
          ((hψ_supp t).mono (Function.support_subset_iff'.mpr fun x hx ↦ by
            simp [Function.notMem_support.mp hx]))
      have hint_r : Integrable ((closedBall y₀ (5 * r)).indicator
          (fun _ ↦ (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖) ^ 2)) :=
        (integrableOn_const
          (hs := (isCompact_closedBall y₀ (5 * r)).measure_lt_top.ne)).integrable_indicator
          isClosed_closedBall.measurableSet
      calc (∫ x, ‖ψFun t x‖ ^ 2 * (t ^ n * Real.exp (-t)) ^ 2)
          ≤ ∫ x, (closedBall y₀ (5 * r)).indicator
              (fun _ ↦ (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖) ^ 2) x :=
            integral_mono hint_l hint_r hpt_sq
        _ = vol5 * (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖) ^ 2 := by
            rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const,
              smul_eq_mul, Measure.real_def]
        _ = (Real.sqrt vol5 * (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖)) ^ 2 := by
            conv_rhs => rw [mul_pow, Real.sq_sqrt hvol5_nn]
    have hlin : ‖Fψ t‖ * (t ^ n * Real.exp (-t)) ≤
        Real.sqrt vol5 * (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖) := by
      nlinarith [show 0 ≤ ‖Fψ t‖ * (t ^ n * Real.exp (-t)) by positivity,
        show 0 ≤ Real.sqrt vol5 * (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖) by positivity]
    rw [norm_smul, Real.norm_of_nonneg (by dsimp only [weight]; positivity)]
    have hhalf : -t / 2 = -((1 / 2 : ℝ) * t) := by ring
    dsimp only [weight]
    calc (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t) * ‖Fψ t‖
        = (n.factorial : ℝ)⁻¹ * (‖Fψ t‖ * (t ^ n * Real.exp (-t))) := by ring
      _ ≤ (n.factorial : ℝ)⁻¹ *
            (Real.sqrt vol5 * (Cdec * Real.exp (-t / 2) * ε ^ N * ‖a‖)) := by gcongr
      _ = ((n.factorial : ℝ)⁻¹ * Real.sqrt vol5 * Cdec * ε ^ N * ‖a‖) *
            Real.exp (-((1 / 2 : ℝ) * t)) := by rw [hhalf]; ring
  have hFg_dom : IntegrableOn (fun t : ℝ ↦
      ((n.factorial : ℝ)⁻¹ * ε⁻¹ ^ n * ‖a‖) * ((1 + t ^ n) * Real.exp (-t)))
      (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 * t))) (Ioi (0 : ℝ)) volume := by
      simpa using integrableOn_pow_mul_exp_neg_mul_Ioi 0 one_pos
    refine ((h1.add (integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos)).const_mul
        ((n.factorial : ℝ)⁻¹ * ε⁻¹ ^ n * ‖a‖)).congr
      (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, one_mul]; ring)
  have hw_cont : Continuous weight :=
    (continuous_const.mul (continuous_id.pow n)).mul (Real.continuous_exp.comp continuous_neg)
  have hFg_int : IntegrableOn (fun t : ℝ ↦ weight t • Fg t) (Ioi (0 : ℝ)) volume :=
    hFg_dom.mono' ((hw_cont.continuousOn.smul hFg_cont).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hFg_norm ht)
  have hFψ_dom : IntegrableOn (fun t : ℝ ↦
      ((n.factorial : ℝ)⁻¹ * Real.sqrt vol5 * Cdec * ε ^ N * ‖a‖) *
        Real.exp (-((1 / 2 : ℝ) * t))) (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * t))) (Ioi (0 : ℝ)) volume := by
      simpa using integrableOn_pow_mul_exp_neg_mul_Ioi 0 (by positivity : (0 : ℝ) < 1 / 2)
    exact h1.const_mul _
  have hFψ_int : IntegrableOn (fun t : ℝ ↦ weight t • Fψ t) (Ioi (0 : ℝ)) volume :=
    hFψ_dom.mono' ((hw_cont.continuousOn.smul hFψ_cont).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hFψ_norm ht)
  let P : DolbeaultL2 E M q := ∫ t in Ioi (0 : ℝ), weight t • Fg t
  let R : DolbeaultL2 E M q := ∫ t in Ioi (0 : ℝ), weight t • Fψ t
  have hP_inner : ∀ w : DolbeaultL2 E M q,
      ⟪w, P⟫_ℂ = ∫ t in Ioi (0 : ℝ), weight t • ⟪w, Fg t⟫_ℂ := fun w ↦ by
    have h1 := ((innerSL ℂ w).restrictScalars ℝ).integral_comp_comm hFg_int
    change ∫ t in Ioi (0 : ℝ), ⟪w, weight t • Fg t⟫_ℂ = ⟪w, P⟫_ℂ at h1
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ inner_smul_right_eq_smul _ _ _
  have hP_norm : ‖P‖ ≤ 2 * ε⁻¹ ^ n * ‖a‖ := by
    calc ‖P‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖weight t • Fg t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ),
            ((n.factorial : ℝ)⁻¹ * ε⁻¹ ^ n * ‖a‖) * ((1 + t ^ n) * Real.exp (-t)) :=
          setIntegral_mono_on hFg_int.norm hFg_dom measurableSet_Ioi fun t ht ↦ hFg_norm ht
      _ = ((n.factorial : ℝ)⁻¹ * ε⁻¹ ^ n * ‖a‖) *
            ∫ t in Ioi (0 : ℝ), (Real.exp (-(1 * t)) + t ^ n * Real.exp (-(1 * t))) := by
          rw [MeasureTheory.integral_const_mul]
          exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            simp only [one_mul]; ring)
      _ = ((n.factorial : ℝ)⁻¹ * ε⁻¹ ^ n * ‖a‖) * (1 + (n.factorial : ℝ)) := by
          have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 * t))) (Ioi (0 : ℝ)) volume := by
            simpa using integrableOn_pow_mul_exp_neg_mul_Ioi 0 one_pos
          have hv1 : (∫ t in Ioi (0 : ℝ), Real.exp (-(1 * t))) = 1 := by
            simpa [Nat.factorial] using integral_pow_mul_exp_neg_mul_Ioi 0 one_pos
          rw [integral_add hi1 (integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos),
            hv1, integral_pow_mul_exp_neg_mul_Ioi n one_pos]; simp
      _ ≤ 2 * ε⁻¹ ^ n * ‖a‖ := by
          have hfac_ge : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
          have hfac_le : (n.factorial : ℝ)⁻¹ * (1 + (n.factorial : ℝ)) ≤ 2 := by
            have hne : (n.factorial : ℝ) ≠ 0 := by linarith
            rw [mul_add, mul_one, inv_mul_cancel₀ hne]
            linarith [inv_le_one₀ (by linarith : (0 : ℝ) < (n.factorial : ℝ)) |>.mpr hfac_ge]
          calc ((n.factorial : ℝ)⁻¹ * ε⁻¹ ^ n * ‖a‖) * (1 + (n.factorial : ℝ))
              = ((n.factorial : ℝ)⁻¹ * (1 + (n.factorial : ℝ))) * (ε⁻¹ ^ n * ‖a‖) := by ring
            _ ≤ 2 * (ε⁻¹ ^ n * ‖a‖) := mul_le_mul_of_nonneg_right hfac_le (by positivity)
            _ = 2 * ε⁻¹ ^ n * ‖a‖ := by ring
  have hR_norm : ‖R‖ ≤ CR * ε ^ N * ‖a‖ := by
    calc ‖R‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖weight t • Fψ t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ),
            ((n.factorial : ℝ)⁻¹ * Real.sqrt vol5 * Cdec * ε ^ N * ‖a‖) *
              Real.exp (-((1 / 2 : ℝ) * t)) :=
          setIntegral_mono_on hFψ_int.norm hFψ_dom measurableSet_Ioi fun t ht ↦ hFψ_norm ht
      _ = CR * ε ^ N * ‖a‖ := by
          have hv2 : (∫ t in Ioi (0 : ℝ), Real.exp (-((1 / 2 : ℝ) * t))) = (1 / 2 : ℝ)⁻¹ := by
            simpa [Nat.factorial] using
              integral_pow_mul_exp_neg_mul_Ioi 0 (by positivity : (0 : ℝ) < 1 / 2)
          rw [MeasureTheory.integral_const_mul, hv2]; dsimp only [CR]; norm_num; ring
  have hK_eq : resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ p)
      (chartLiftZeroQFiber eE x₀ q
        (hU_sub (hball (Metric.ball_subset_ball (by linarith) hp))) a) - P =
      (dolbeaultResolvent hJ q ε hε ^ (n + 1)) R :=
    flatBall_parametrix_weak_eq hJ eE x₀ q hU hU_sub hflat y₀ hr hball χ ηU η₁
      hηU_cd hηU_supp hηU_sub hηU_one hη₁_one (fun _ ↦ rfl) hε hε1 p hp a
      (fun _ _ ↦ rfl) hg_cd hg_supp hg_sub4 hg_subU hf_cd hf_supp fS hfS_apply
      (fun _ _ ↦ rfl) hψ_cd hψ_supp hψ_subU P R hFg_int hFψ_int rfl rfl
  refine ⟨P, hP_inner, hP_norm, ?_⟩
  exact hK_eq ▸ (norm_dolbeaultResolvent_pow_apply_le hJ q ε hε (n + 1) R).trans hR_norm

end FlatBallParametrix

/-! ### Part 4: Local Bessel Asymptotics and Trace Comparison on a Flat Chart Ball -/

section LocalBesselAsymptotics

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Local flat-ball parametrix theorem for the resolvent kernel**: on a flat ball
`ball y₀ (7 * r) ⊆ U ⊆ chartDomain eE x₀`, for all `y, z ∈ ball y₀ (2 * r)`, `u, v`, and
`0 < ε ≤ 1`, the inner product of resolvent kernel vectors at `chartPt z` and `chartPt y`
agrees with `(scaledBesselKernel n (2 * (n + 1)) ε (z - y) : ℂ) * ⟪v, u⟫_ℂ` up to
`C * ε² * ‖v‖ * ‖u‖`, where `2 * (n + 1)` is the canonical Sobolev-threshold squared resolvent
order of `(R_{q, ε}^{n + 1})^* R_{q, ε}^{n + 1} = (I + ε Δ_q)^{-2(n + 1)}`. -/
public theorem exists_norm_inner_resolventKernelOp_sub_scaledBesselKernel_le
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M) (q : ℕ)
    {U : Set (CoordinateSpace (2 * n))} (hU : IsOpen U) (hU_sub : U ⊆ chartDomain eE x₀)
    (hflat : ∀ w ∈ U, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ w),
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ w) v₁ v₂)
    (y₀ : CoordinateSpace (2 * n)) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball y₀ (7 * r) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
        {y z : CoordinateSpace (2 * n)}
        (hy : y ∈ Metric.ball y₀ (2 * r)) (hz : z ∈ Metric.ball y₀ (2 * r))
        (u v : ↥(zeroQSubmodule n q)),
        ‖⟪resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ z)
              (chartLiftZeroQFiber eE x₀ q (hU_sub (hball (Metric.ball_subset_ball
                (by linarith) hz))) v),
            resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ y)
              (chartLiftZeroQFiber eE x₀ q (hU_sub (hball (Metric.ball_subset_ball
                (by linarith) hy))) u)⟫_ℂ -
          (scaledBesselKernel n (2 * (n + 1)) ε (z - y) : ℂ) * ⟪v, u⟫_ℂ‖ ≤
          C * ε ^ 2 * ‖v‖ * ‖u‖ := by
  obtain ⟨χ, hχ_cd, hχ_one, hχ_supp, hχ_sub, hχ_Icc⟩ :=
    exists_smooth_cutoff_ball y₀ (a := 3 * r) (b := 4 * r) (by linarith)
  obtain ⟨CR, hCR_nn, hCR⟩ :=
    exists_flatBall_parametrix_error_le hJ eE x₀ q hU hU_sub hflat y₀ hr hball χ
      hχ_cd hχ_supp hχ_sub hχ_Icc hχ_one (n + 2)
  obtain ⟨Ctail, hCtail_nn, hCtail⟩ :=
    exists_abs_double_integral_cutoff_heatKernel_sub_scaledBesselKernel_le y₀ hr χ
      hχ_cd.continuous hχ_Icc hχ_one
  let CP : ℝ := 2
  let Ctot : ℝ := CR * (2 * CP + CR) + Ctail
  refine ⟨Ctot, by positivity, fun ε hε hε1 {y z} hy hz u v ↦ ?_⟩
  obtain ⟨Py, hPy_inner, hPy_norm, hKy_diff⟩ := hCR hε hε1 hy u
  obtain ⟨Pz, hPz_inner, hPz_norm, hKz_diff⟩ := hCR hε hε1 hz v
  set Ky := resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ y)
    (chartLiftZeroQFiber eE x₀ q (hU_sub (hball (Metric.ball_subset_ball (by linarith) hy))) u)
  set Kz := resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ z)
    (chartLiftZeroQFiber eE x₀ q (hU_sub (hball (Metric.ball_subset_ball (by linarith) hz))) v)
  have hε_le_inv : ε ^ (n + 2) ≤ ε⁻¹ ^ n :=
    (pow_le_one₀ hε.le hε1).trans (one_le_pow₀ ((one_le_inv₀ hε).mpr hε1))
  have hKy_norm : ‖Ky‖ ≤ (CP + CR) * ε⁻¹ ^ n * ‖u‖ := by
    calc ‖Ky‖ = ‖(Ky - Py) + Py‖ := by rw [sub_add_cancel]
      _ ≤ ‖Ky - Py‖ + ‖Py‖ := norm_add_le _ _
      _ ≤ CR * ε ^ (n + 2) * ‖u‖ + CP * ε⁻¹ ^ n * ‖u‖ := add_le_add hKy_diff hPy_norm
      _ ≤ CR * ε⁻¹ ^ n * ‖u‖ + CP * ε⁻¹ ^ n * ‖u‖ := by gcongr
      _ = (CP + CR) * ε⁻¹ ^ n * ‖u‖ := by ring
  -- Part A: `‖⟪Kz, Ky⟫ - ⟪Pz, Py⟫‖ ≤ CR * (2 * CP + CR) * ε² * ‖v‖ * ‖u‖`.
  have hpartA : ‖⟪Kz, Ky⟫_ℂ - ⟪Pz, Py⟫_ℂ‖ ≤ CR * (2 * CP + CR) * ε ^ 2 * ‖v‖ * ‖u‖ := by
    have hsplit : ⟪Kz, Ky⟫_ℂ - ⟪Pz, Py⟫_ℂ = ⟪Kz - Pz, Ky⟫_ℂ + ⟪Pz, Ky - Py⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right]; ring
    have hε_pow : ε ^ (n + 2) * ε⁻¹ ^ n = ε ^ 2 := by
      rw [pow_add, mul_comm (ε ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, mul_one]
    rw [hsplit]
    calc ‖⟪Kz - Pz, Ky⟫_ℂ + ⟪Pz, Ky - Py⟫_ℂ‖
        ≤ ‖⟪Kz - Pz, Ky⟫_ℂ‖ + ‖⟪Pz, Ky - Py⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖Kz - Pz‖ * ‖Ky‖ + ‖Pz‖ * ‖Ky - Py‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ (CR * ε ^ (n + 2) * ‖v‖) * ((CP + CR) * ε⁻¹ ^ n * ‖u‖) +
            (CP * ε⁻¹ ^ n * ‖v‖) * (CR * ε ^ (n + 2) * ‖u‖) :=
          add_le_add (mul_le_mul hKz_diff hKy_norm (norm_nonneg _) (by positivity))
            (mul_le_mul hPz_norm hKy_diff (norm_nonneg _) (by positivity))
      _ = CR * (2 * CP + CR) * (ε ^ (n + 2) * ε⁻¹ ^ n) * ‖v‖ * ‖u‖ := by ring
      _ = CR * (2 * CP + CR) * ε ^ 2 * ‖v‖ * ‖u‖ := by rw [hε_pow]
  -- Part B: `‖⟪Pz, Py⟫ - scaledBesselKernel ... * ⟪v, u⟫‖ ≤ Ctail * ε² * ‖v‖ * ‖u‖`.
  have hpartB :
      ‖⟪Pz, Py⟫_ℂ - (scaledBesselKernel n (2 * (n + 1)) ε (z - y) : ℂ) * ⟪v, u⟫_ℂ‖ ≤
        Ctail * ε ^ 2 * ‖v‖ * ‖u‖ := by
    let weight (t : ℝ) : ℝ := (n.factorial : ℝ)⁻¹ * t ^ n * Real.exp (-t)
    have hcd (t : ℝ) (p : CoordinateSpace (2 * n)) (a : ↥(zeroQSubmodule n q)) :
        ContDiff ℝ ∞ (fun x ↦ ((χ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a) := by
      refine (Complex.ofRealCLM.contDiff.comp (hχ_cd.mul ?_)).smul contDiff_const
      simp_rw [dHeatKern_apply]
      exact contDiff_const.mul (Real.contDiff_exp.comp
        (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const _))
    have hsupp (t : ℝ) (p : CoordinateSpace (2 * n)) (a : ↥(zeroQSubmodule n q)) :
        HasCompactSupport (fun x ↦ ((χ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a) :=
      hχ_supp.mono (Function.support_subset_iff'.mpr fun x hx ↦ by
        simp [Function.notMem_support.mp hx])
    have hsubU (t : ℝ) (p : CoordinateSpace (2 * n)) (a : ↥(zeroQSubmodule n q)) :
        tsupport (fun x ↦ ((χ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a) ⊆ U :=
      (closure_mono (Function.support_subset_iff'.mpr fun x hx ↦ by
        simp [Function.notMem_support.mp hx])).trans
        (hχ_sub.trans ((Metric.ball_subset_ball (by linarith)).trans hball))
    let push (t : ℝ) (p : CoordinateSpace (2 * n)) (a : ↥(zeroQSubmodule n q)) :
        DolbeaultL2 E M q :=
      embedL2 q (pushChartZeroQ eE x₀
        (fun x ↦ ((χ x * dHeatKern n (ε * t) (x - p) : ℝ) : ℂ) • a)
        (hcd t p a) (hsupp t p a) ((hsubU t p a).trans hU_sub))
    have hPzPy : ⟪Pz, Py⟫_ℂ =
        (((∫ t₂ in Ioi (0 : ℝ), weight t₂ *
          ∫ t₁ in Ioi (0 : ℝ), weight t₁ *
            ∫ x : CoordinateSpace (2 * n),
              χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) : ℝ) : ℂ) *
          ⟪v, u⟫_ℂ := by
      rw [hPy_inner Pz]
      have hinner_t₂ (t₂ : ℝ) :
          ⟪Pz, push t₂ y u⟫_ℂ =
            (((∫ t₁ in Ioi (0 : ℝ), weight t₁ *
              ∫ x : CoordinateSpace (2 * n),
                χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) *
                  dHeatKern n (ε * t₂) (x - y)) : ℝ) : ℂ) * ⟪v, u⟫_ℂ := by
        rw [← inner_conj_symm, hPz_inner]
        have hpt (t₁ : ℝ) :
            weight t₁ • ⟪push t₂ y u, push t₁ z v⟫_ℂ =
              (((weight t₁ * ∫ x : CoordinateSpace (2 * n),
                χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) *
                  dHeatKern n (ε * t₂) (x - y)) : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
          dsimp only [push]
          rw [inner_embedL2_pushChartZeroQ_pushChartZeroQ_of_flat eE x₀ hU_sub hflat
            (hcd t₂ y u) (hsupp t₂ y u) (hsubU t₂ y u) (hcd t₁ z v) (hsupp t₁ z v) (hsubU t₁ z v)]
          have hrew_x : (fun x : CoordinateSpace (2 * n) ↦
              ⟪((χ x * dHeatKern n (ε * t₂) (x - y) : ℝ) : ℂ) • u,
                ((χ x * dHeatKern n (ε * t₁) (x - z) : ℝ) : ℂ) • v⟫_ℂ) =
              fun x ↦ ((χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) *
                dHeatKern n (ε * t₂) (x - y) : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
            funext x
            rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            push_cast; ring
          rw [hrew_x, MeasureTheory.integral_mul_const, integral_complex_ofReal, Complex.real_smul,
            ← mul_assoc, ← Complex.ofReal_mul]
        have hstep :
            (∫ t₁ in Ioi (0 : ℝ), weight t₁ • ⟪push t₂ y u, push t₁ z v⟫_ℂ) =
            (((∫ t₁ in Ioi (0 : ℝ), weight t₁ *
              ∫ x : CoordinateSpace (2 * n),
                χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) *
                  dHeatKern n (ε * t₂) (x - y)) : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
          simp_rw [hpt]
          rw [MeasureTheory.integral_mul_const, integral_complex_ofReal]
        rw [show (∫ t₁ in Ioi (0 : ℝ), weight t₁ • _) = _ from hstep, map_mul,
          Complex.conj_ofReal, inner_conj_symm]
      have hrew2 : ∀ t₂ ∈ Ioi (0 : ℝ),
          weight t₂ • ⟪Pz, push t₂ y u⟫_ℂ =
          (((weight t₂ * ∫ t₁ in Ioi (0 : ℝ), weight t₁ *
            ∫ x : CoordinateSpace (2 * n),
              χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) *
                dHeatKern n (ε * t₂) (x - y)) : ℝ) : ℂ) * ⟪v, u⟫_ℂ := fun t₂ _ ↦ by
        rw [hinner_t₂ t₂, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      rw [setIntegral_congr_fun measurableSet_Ioi hrew2, MeasureTheory.integral_mul_const,
        integral_complex_ofReal]
    rw [hPzPy, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
    have hdiff_real := hCtail hε hε1 (y := y) hz
    calc |(∫ t₂ in Ioi (0 : ℝ), weight t₂ *
              ∫ t₁ in Ioi (0 : ℝ), weight t₁ *
                ∫ x : CoordinateSpace (2 * n),
                  χ x ^ 2 * dHeatKern n (ε * t₁) (x - z) * dHeatKern n (ε * t₂) (x - y)) -
            scaledBesselKernel n (2 * (n + 1)) ε (z - y)| * ‖⟪v, u⟫_ℂ‖
        ≤ (Ctail * ε ^ 2) * (‖v‖ * ‖u‖) :=
          mul_le_mul hdiff_real (norm_inner_le_norm v u) (norm_nonneg _) (by positivity)
      _ = Ctail * ε ^ 2 * ‖v‖ * ‖u‖ := by ring
  -- Combine Parts A and B by triangle inequality.
  have htri : ⟪Kz, Ky⟫_ℂ - (scaledBesselKernel n (2 * (n + 1)) ε (z - y) : ℂ) * ⟪v, u⟫_ℂ =
      (⟪Kz, Ky⟫_ℂ - ⟪Pz, Py⟫_ℂ) +
      (⟪Pz, Py⟫_ℂ - (scaledBesselKernel n (2 * (n + 1)) ε (z - y) : ℂ) * ⟪v, u⟫_ℂ) := by ring
  rw [htri]
  calc ‖(⟪Kz, Ky⟫_ℂ - ⟪Pz, Py⟫_ℂ) +
          (⟪Pz, Py⟫_ℂ - (scaledBesselKernel n (2 * (n + 1)) ε (z - y) : ℂ) * ⟪v, u⟫_ℂ)‖
      ≤ ‖⟪Kz, Ky⟫_ℂ - ⟪Pz, Py⟫_ℂ‖ +
          ‖⟪Pz, Py⟫_ℂ - (scaledBesselKernel n (2 * (n + 1)) ε (z - y) : ℂ) * ⟪v, u⟫_ℂ‖ :=
        norm_add_le _ _
    _ ≤ CR * (2 * CP + CR) * ε ^ 2 * ‖v‖ * ‖u‖ + Ctail * ε ^ 2 * ‖v‖ * ‖u‖ :=
        add_le_add hpartA hpartB
    _ = Ctot * ε ^ 2 * ‖v‖ * ‖u‖ := by dsimp only [Ctot]; ring

/-- **Main local trace comparison theorem**: on a flat ball `ball y₀ (7 * r) ⊆ U ⊆ chartDomain`
with `0 < r₁ ≤ r` where `fChart` maps `ball y₀ r₁` into `ball y₀ (2 * r)`, the trace integrand
`kernelTraceIntegrand` at `chartPt eE x₀ y` differs from
`(scaledBesselKernel n (2 * (n + 1)) ε (chartMap eE x₀ (f (chartPt eE x₀ y)) - y) : ℂ) *
  fiberChartTrace eE x₀ f q y`
by at most `C * ε²`, uniformly for `y ∈ ball y₀ r₁` and `0 < ε ≤ 1`. -/
public theorem exists_norm_kernelTraceIntegrand_sub_scaledBesselKernel_le
    (hJ : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x),
      ⟪(ofComplexManifold E M).toEndomorphism x v,
        (ofComplexManifold E M).toEndomorphism x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {n : ℕ} (eE : E ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (x₀ : M)
    {f : M → M} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJf : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) (q : ℕ)
    {U : Set (CoordinateSpace (2 * n))} (hU : IsOpen U) (hU_sub : U ⊆ chartDomain eE x₀)
    (hflat : ∀ w ∈ U, ∀ v₁ v₂ : TangentSpace 𝓘(ℝ, E) (chartPt eE x₀ w),
      ⟪v₁, v₂⟫_ℝ = localFlatChartForm eE x₀ (chartPt eE x₀ w) v₁ v₂)
    (y₀ : CoordinateSpace (2 * n)) {r r₁ : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁) (hr₁_le : r₁ ≤ r)
    (hball : Metric.ball y₀ (7 * r) ⊆ U)
    (hmap_open : ∀ y ∈ Metric.ball y₀ (2 * r₁), f (chartPt eE x₀ y) ∈ (chartAt E x₀).source)
    (hmap : ∀ y ∈ Metric.ball y₀ r₁,
      chartMap eE x₀ (f (chartPt eE x₀ y)) ∈ Metric.ball y₀ (2 * r)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) {y : CoordinateSpace (2 * n)},
        y ∈ Metric.ball y₀ r₁ →
        ‖kernelTraceIntegrand hJ hJf q ε hε hε1 (chartPt eE x₀ y) -
          (scaledBesselKernel n (2 * (n + 1)) ε
            (chartMap eE x₀ (f (chartPt eE x₀ y)) - y) : ℂ) *
            fiberChartTrace eE x₀ f q y‖ ≤ C * ε ^ 2 := by
  obtain ⟨CK, hCK_nn, hCK⟩ :=
    exists_norm_inner_resolventKernelOp_sub_scaledBesselKernel_le hJ eE x₀ q hU hU_sub hflat
      y₀ hr hball
  let e := stdOrthonormalBasis ℂ ↥(zeroQSubmodule n q)
  set d := Module.finrank ℂ ↥(zeroQSubmodule n q)
  -- Uniform bound on `‖fiberChartPullback eE x₀ f q y (e j)‖` on `closedBall y₀ r₁`.
  have hpb_bdd : ∀ j : Fin d, ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ Metric.closedBall y₀ r₁, ‖fiberChartPullback eE x₀ f q y (e j)‖ ≤ M := by
    intro j
    have hcont : ContinuousOn (fun y ↦ fiberChartPullback eE x₀ f q y (e j))
        (Metric.ball y₀ (2 * r₁)) :=
      continuousOn_fiberChartPullback_apply eE x₀ hf q Metric.isOpen_ball
        ((Metric.ball_subset_ball (by linarith)).trans (hball.trans hU_sub)) hmap_open (e j)
    obtain ⟨M, hM⟩ := (isCompact_closedBall y₀ r₁).exists_bound_of_continuousOn
      (hcont.mono (Metric.closedBall_subset_ball (by linarith)))
    exact ⟨max M 0, le_max_right _ _, fun y hy ↦ (hM y hy).trans (le_max_left _ _)⟩
  choose Mpb hMpb_nn hMpb using hpb_bdd
  let C : ℝ := (d : ℝ) * (∑ j : Fin d, Mpb j) * CK
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun j _ ↦ hMpb_nn j)) hCK_nn
  refine ⟨C, hC_nn, fun ε hε hε1 {y} hy ↦ ?_⟩
  set x := chartPt eE x₀ y
  have hy2 : y ∈ Metric.ball y₀ (2 * r) := Metric.ball_subset_ball (by linarith) hy
  have hyU : y ∈ U := hball (Metric.ball_subset_ball (by linarith) hy2)
  have hyD : y ∈ chartDomain eE x₀ := hU_sub hyU
  have hfx_src : f x ∈ (chartAt E x₀).source :=
    hmap_open y (Metric.ball_subset_ball (by linarith) hy)
  set z := chartMap eE x₀ (f x)
  have hz2 : z ∈ Metric.ball y₀ (2 * r) := hmap y hy
  have hzU : z ∈ U := hball (Metric.ball_subset_ball (by linarith) hz2)
  have hzD : z ∈ chartDomain eE x₀ := hU_sub hzU
  have hpt : chartPt eE x₀ z = f x := chartPt_chartMap eE x₀ hfx_src
  let ey := chartLiftZeroQFiber eE x₀ q hyD
  let ez := chartLiftZeroQFiber eE x₀ q hzD
  -- Define the chart-conjugated resolvent kernel operator `Kop`.
  let Kop : ↥(zeroQSubmodule n q) →ₗ[ℂ] ↥(zeroQSubmodule n q) :=
    { toFun := fun u ↦
        ez.symm (hpt.symm ▸ (resolventEvalOp hJ q ε hε hε1 (f x)
          (resolventKernelOp hJ q ε hε hε1 x (ey u))))
      map_add' := fun u₁ u₂ ↦ by
        have htr : ∀ (p' : M) (hp' : p' = f x) (w₁ w₂ : ZeroQFiber E M q (f x)),
            (hp'.symm ▸ (w₁ + w₂) : ZeroQFiber E M q p') = (hp'.symm ▸ w₁) + (hp'.symm ▸ w₂) := by
          rintro p' rfl w₁ w₂; rfl
        rw [map_add, map_add, map_add, htr _ hpt, map_add]
      map_smul' := fun c u ↦ by
        have htr : ∀ (p' : M) (hp' : p' = f x) (w : ZeroQFiber E M q (f x)),
            (hp'.symm ▸ (c • w) : ZeroQFiber E M q p') = c • (hp'.symm ▸ w) := by
          rintro p' rfl w; rfl
        rw [map_smul, map_smul, map_smul, htr _ hpt, map_smul, RingHom.id_apply] }
  -- Express `kernelTraceIntegrand` as `trace (fiberChartPullback y ∘ₗ Kop)`.
  have htr_eq : kernelTraceIntegrand hJ hJf q ε hε hε1 x =
      LinearMap.trace ℂ ↥(zeroQSubmodule n q) (fiberChartPullback eE x₀ f q y ∘ₗ Kop) := by
    have hconj : ey.symm.conj
        ((fiberPullback hJf q x ∘L resolventEvalOp hJ q ε hε hε1 (f x) ∘L
          resolventKernelOp hJ q ε hε hε1 x).toLinearMap) =
        fiberChartPullback eE x₀ f q y ∘ₗ Kop := by
      refine LinearMap.ext fun u ↦ ?_
      rw [LinearEquiv.conj_apply]
      change ey.symm (fiberPullback hJf q x
          (resolventEvalOp hJ q ε hε hε1 (f x) (resolventKernelOp hJ q ε hε hε1 x (ey u)))) =
        fiberChartPullback eE x₀ f q y (Kop u)
      have hback : ∀ (p' : M) (hp' : chartPt eE x₀ z = p') (w : ZeroQFiber E M q p'),
          hp' ▸ ez (ez.symm (hp'.symm ▸ w)) = w := by
        rintro p' rfl w
        exact ez.apply_symm_apply w
      conv_lhs =>
        rw [← hback (f x) hpt
          (resolventEvalOp hJ q ε hε hε1 (f x) (resolventKernelOp hJ q ε hε hε1 x (ey u)))]
      exact chartLiftZeroQFiber_symm_fiberPullback eE x₀ x₀ hf hJf q hyD hfx_src (Kop u)
    rw [← hconj, LinearMap.trace_conj', kernelTraceIntegrand_def]
  -- Compute matrix entries `⟪v, Kop u⟫_ℂ = ⟪K_z v, K_y u⟫_ℂ`.
  have hKop_inner (v u : ↥(zeroQSubmodule n q)) :
      ⟪v, Kop u⟫_ℂ =
        ⟪resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ z) (ez v),
          resolventKernelOp hJ q ε hε hε1 x (ey u)⟫_ℂ := by
    rw [← zeroQFiber_inner_chartLiftZeroQFiber_of_flat eE x₀ q hzD (hflat z hzU) v (Kop u)]
    have haux : ∀ (p' : M) (hp' : chartPt eE x₀ z = p') (w : DolbeaultL2 E M q),
        ⟪ez v, ez (ez.symm (hp'.symm ▸ resolventEvalOp hJ q ε hε hε1 p' w))⟫_ℂ =
          ⟪resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ z) (ez v), w⟫_ℂ := by
      rintro p' rfl w
      rw [ez.apply_symm_apply, resolventKernelOp_inner_left]
    exact haux (f x) hpt (resolventKernelOp hJ q ε hε hε1 x (ey u))
  -- Expand the trace difference in the orthonormal basis `e`.
  set s := (scaledBesselKernel n (2 * (n + 1)) ε (z - y) : ℂ)
  have hdiff_eq :
      kernelTraceIntegrand hJ hJf q ε hε hε1 x - s * fiberChartTrace eE x₀ f q y =
        ∑ i : Fin d, ∑ j : Fin d,
          (⟪e j, Kop (e i)⟫_ℂ - s * ⟪e j, e i⟫_ℂ) *
            ⟪e i, fiberChartPullback eE x₀ f q y (e j)⟫_ℂ := by
    rw [htr_eq, fiberChartTrace_def, LinearMap.trace_eq_sum_inner _ e,
      LinearMap.trace_eq_sum_inner _ e, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvec : Kop (e i) - s • e i =
        ∑ j : Fin d, (⟪e j, Kop (e i)⟫_ℂ - s * ⟪e j, e i⟫_ℂ) • e j := by
      have h1 := (e.sum_repr' (Kop (e i) - s • e i)).symm
      rw [h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sub_right, inner_smul_right]
    have hsub : ⟪e i, (fiberChartPullback eE x₀ f q y ∘ₗ Kop) (e i)⟫_ℂ -
        s * ⟪e i, fiberChartPullback eE x₀ f q y (e i)⟫_ℂ =
        ⟪e i, fiberChartPullback eE x₀ f q y (Kop (e i) - s • e i)⟫_ℂ := by
      rw [LinearMap.comp_apply, map_sub, map_smul, inner_sub_right, inner_smul_right]
    rw [hsub, hvec, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right]
  rw [hdiff_eq]
  calc ‖∑ i : Fin d, ∑ j : Fin d,
          (⟪e j, Kop (e i)⟫_ℂ - s * ⟪e j, e i⟫_ℂ) *
            ⟪e i, fiberChartPullback eE x₀ f q y (e j)⟫_ℂ‖
      ≤ ∑ i : Fin d, ∑ j : Fin d,
          ‖(⟪e j, Kop (e i)⟫_ℂ - s * ⟪e j, e i⟫_ℂ) *
            ⟪e i, fiberChartPullback eE x₀ f q y (e j)⟫_ℂ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _i : Fin d, ∑ j : Fin d, (CK * ε ^ 2) * Mpb j := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, hKop_inner (e j) (e i)]
        have h1 : ‖⟪resolventKernelOp hJ q ε hε hε1 (chartPt eE x₀ z) (ez (e j)),
              resolventKernelOp hJ q ε hε hε1 x (ey (e i))⟫_ℂ - s * ⟪e j, e i⟫_ℂ‖ ≤
            CK * ε ^ 2 := by
          have hb := hCK ε hε hε1 hy2 hz2 (e i) (e j)
          rw [e.orthonormal.1 j, e.orthonormal.1 i, mul_one, mul_one] at hb
          exact hb
        have h2 : ‖⟪e i, fiberChartPullback eE x₀ f q y (e j)⟫_ℂ‖ ≤ Mpb j := by
          calc ‖⟪e i, fiberChartPullback eE x₀ f q y (e j)⟫_ℂ‖
              ≤ ‖e i‖ * ‖fiberChartPullback eE x₀ f q y (e j)‖ := norm_inner_le_norm _ _
            _ = ‖fiberChartPullback eE x₀ f q y (e j)‖ := by rw [e.orthonormal.1 i, one_mul]
            _ ≤ Mpb j := hMpb j y (Metric.ball_subset_closedBall hy)
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = C * ε ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        dsimp only [C]
        ring

end LocalBesselAsymptotics

end PaperLib
