module

public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume
public import PaperLib.Geometry.MinimalSurface.SubmanifoldMeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Gauss's First Variation Formula for Induced Volume and Mean Curvature Flow

This module develops (under standard Lean axioms) the first variation of induced Riemannian volume
for smooth one-parameter families of immersions into finite-dimensional real inner product spaces
and derives area dissipation, monotonicity, stationarity, and one-dimensional curve-shortening
laws for mean curvature flow and flows of the form `∂_t X_t = α H_{X_t} + N_⊥` with
`⟪H_{X_t}, N_⊥⟫ = 0`:

1. **Induced Riemannian volume and variation velocity**:
   `inducedVolume`, `inducedTotalVolume`, and `variationVelocity`, with `_def`,
   nonnegativity/positivity, and agreement with `TauCeti.riemannianVolume` for isometric immersions.
2. **Chart formula, basis independence, continuity, and 1D curvature identity**:
   chart-Hessian expression (`immersionMeanCurvature_eq_sum_orthonormalBasis`), continuity of
   `immersionMeanCurvature`, strict positivity of `∫ ‖H‖²` when `H ≠ 0`, and the 1D unit-speed
   arc-length curvature identity
   `norm_sq_immersionMeanCurvature_eq_second_deriv_sq_of_finrank_eq_one`.
3. **Gauss's First Variation Theorem** (`hasDerivAt_inducedTotalVolume`,
   `hasDerivAt_inducedTotalVolume_univ`, `hasDerivAt_inducedTotalVolume_of_normal`, and
   `hasDerivAt_inducedTotalVolume_const`):
   proved via `hasDerivAt_integral_metricFamily`, orthogonal tangential--normal splitting
   `∂_t X = dX(V^⊤) + V^⊥` with `C^∞` tangential field via inverse chart Gram matrices
   (`Riemannian.Tensor.rieszDual`), Gauss's formula
   `CovariantDerivative.IsLeviCivitaConnection.inner_apply_eq_inner_mvfderiv`, the Riemannian
   divergence theorem `TauCeti.Manifold.integral_divergence_eq_zero`, and the geodesic second
   fundamental form identity `immersionSecondFundamentalFormDiag_euclidean`.
4. **Mean curvature flow and orthogonal-perturbation volume dissipation**:
   volume derivative, monotonicity, strict decrease/increase, velocity norm decomposition, and 1D
   curve-length evolution for flows `∂_t X_t = α H_{X_t} + N_⊥` with `⟪H_{X_t}, N_⊥⟫ = 0`, together
   with the standard mean curvature flow predicate `IsMeanCurvatureFlowOn` (`∂_t X_t = H_{X_t}`)
   and its dissipation, monotonicity, stationarity, and curve-shortening corollaries.

## Main declarations (`namespace PaperLib.Geometry.Riemannian.SubmanifoldVariation`)

- `inducedVolume`, `inducedTotalVolume`, `variationVelocity`, `inducedMeanCurvature`.
- `immersionMeanCurvature_eq_sum_orthonormalBasis`, `continuous_immersionMeanCurvature`,
  `integral_norm_sq_immersionMeanCurvature_pos`,
  `immersionMeanCurvature_eq_deriv_deriv_of_unitSpeed`,
  `norm_sq_immersionMeanCurvature_eq_second_deriv_sq_of_finrank_eq_one`.
- `hasDerivAt_inducedTotalVolume`, `hasDerivAt_inducedTotalVolume_univ`,
  `hasDerivAt_inducedTotalVolume_of_normal`, `hasDerivAt_inducedTotalVolume_const`.
- `hasDerivAt_inducedTotalVolume_of_smul_meanCurvature_add`,
  `inducedTotalVolume_antitone_of_smul_meanCurvature_add`,
  `deriv_inducedTotalVolume_neg_of_smul_meanCurvature_add`,
  `deriv_inducedTotalVolume_pos_of_smul_meanCurvature_add`,
  `norm_sq_variationVelocity_of_smul_meanCurvature_add`,
  `inducedMeanCurvature_eq_zero_of_variationVelocity_eq_zero`,
  `hasDerivAt_curveLength_of_smul_meanCurvature_add`, `IsMeanCurvatureFlowOn`, and its
  dissipation, monotonicity, stationarity, and curve-shortening corollaries.

## References

- William K. Allard, *On the First Variation of a Varifold*, Annals of Mathematics, 1972,
  `doi:10.2307/1970868`.
- Tobias Holck Colding and William P. Minicozzi II, *A Course in Minimal Surfaces*,
  American Mathematical Society, 2011, `doi:10.1090/gsm/121`.
- Herbert Federer, *Geometric Measure Theory*, Springer, 1996,
  `doi:10.1007/978-3-642-62010-2`.
- Gerhard Huisken, *Flow by mean curvature of convex surfaces into spheres*,
  Journal of Differential Geometry, 1984, `doi:10.4310/jdg/1214438998`.
- Francesco Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*,
  Cambridge University Press, 2012, `doi:10.1017/cbo9781139108133`.
-/

public noncomputable section
open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold
open PaperLib.Geometry.MinimalSurface
  MeasureTheory Metric Module Riemannian.Tensor Set TauCeti.Manifold Topology VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Geometry.Riemannian.SubmanifoldVariation

/-! ### 1. Induced Riemannian Volume and Variation Velocity -/

/-- The variation velocity $\partial_\tau X(\tau, x)$ of a family `X : ℝ → M → F`. -/
def variationVelocity {M F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : ℝ → M → F) (t : ℝ) (x : M) : F := deriv (fun τ ↦ X τ x) t

/-- Unfolding lemma for `variationVelocity`. -/
theorem variationVelocity_def {M F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : ℝ → M → F) (t : ℝ) (x : M) :
    variationVelocity X t x = deriv (fun τ ↦ X τ x) t := by rw [variationVelocity]

/-- A static family has vanishing variation velocity everywhere. -/
@[simp]
theorem variationVelocity_const {M F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : M → F) (t : ℝ) (x : M) :
    variationVelocity (fun _ ↦ f) t x = 0 := by simp [variationVelocity_def]

section InducedVolumeAndVelocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Intrinsic Riemannian volume measure on `M` induced by a smooth immersion `f : M → F`. -/
def inducedVolume [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) : Measure M :=
  metricRiemannianVolume I M (TauCeti.inducedRiemannianMetric f hf hinj)

/-- Unfolding lemma for `inducedVolume`. -/
theorem inducedVolume_def [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    inducedVolume I M f hf hinj =
      metricRiemannianVolume I M (TauCeti.inducedRiemannianMetric f hf hinj) := by rfl

variable {I M}

/-- When `M` carries a continuous Riemannian metric preserved by `df`, `inducedVolume` agrees
with `TauCeti.riemannianVolume I M`. -/
@[simp]
theorem inducedVolume_eq_riemannianVolume
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x))
    (hf_iso : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w)) :
    inducedVolume I M f hf hinj = TauCeti.riemannianVolume I M := by
  rw [inducedVolume_def]
  exact metricRiemannianVolume_eq_riemannianVolume (TauCeti.inducedRiemannianMetric f hf hinj)
    fun y v w ↦
      (TauCeti.inducedRiemannianMetric_inner (n := ∞) f hf hinj y v w).trans (hf_iso y v w).symm

/-- On a compact manifold, `inducedVolume` is a finite measure. -/
theorem isFiniteMeasure_inducedVolume [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    IsFiniteMeasure (inducedVolume I M f hf hinj) :=
  isFiniteMeasure_metricRiemannianVolume (TauCeti.inducedRiemannianMetric f hf hinj)

variable (I M)

/-- Total induced Riemannian volume of a compact manifold `M` under a smooth immersion
`f : M → F`. -/
def inducedTotalVolume [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) : ℝ :=
  metricTotalVolume I M (TauCeti.inducedRiemannianMetric f hf hinj)

/-- Unfolding lemma for `inducedTotalVolume`. -/
theorem inducedTotalVolume_def
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    inducedTotalVolume I M f hf hinj =
      metricTotalVolume I M (TauCeti.inducedRiemannianMetric f hf hinj) := by rfl

variable {I M}

/-- Total induced Riemannian volume is always nonnegative. -/
theorem inducedTotalVolume_nonneg [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    0 ≤ inducedTotalVolume I M f hf hinj := metricTotalVolume_nonneg _

/-- Total induced Riemannian volume of a nonempty compact manifold is strictly positive. -/
theorem inducedTotalVolume_pos [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [Nonempty M] (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    0 < inducedTotalVolume I M f hf hinj := metricTotalVolume_pos _

/-- Integral of `1` against `inducedVolume` equals `inducedTotalVolume`. -/
theorem integral_one_inducedVolume [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    ∫ _ : M, (1 : ℝ) ∂inducedVolume I M f hf hinj = inducedTotalVolume I M f hf hinj :=
  integral_one_metricRiemannianVolume _

/-- For an isometric immersion, `inducedTotalVolume` agrees with `TauCeti.riemannianTotalVolume`. -/
@[simp]
theorem inducedTotalVolume_eq_riemannianTotalVolume
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x))
    (hf_iso : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w)) :
    inducedTotalVolume I M f hf hinj = TauCeti.riemannianTotalVolume I M := by
  rw [inducedTotalVolume_def]
  exact metricTotalVolume_eq_riemannianTotalVolume (TauCeti.inducedRiemannianMetric f hf hinj)
    fun y v w ↦
      (TauCeti.inducedRiemannianMetric_inner (n := ∞) f hf hinj y v w).trans (hf_iso y v w).symm

variable (I)

/-- The ambient mean curvature vector `H_f(x) ∈ F` of a smooth immersion `f : M → F` computed with
respect to the induced Riemannian metric `f^* ⟨·, ·⟩`. -/
def inducedMeanCurvature [IsManifold I ∞ M] [FiniteDimensional ℝ F] (f : M → F)
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (x : M) : F :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(TauCeti.inducedRiemannianMetric (n := ∞) f hf hinj).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) f hf hinj)
  NormedSpace.fromTangentSpace (f x) (immersionMeanCurvature I 𝓘(ℝ, F) f x)

/-- Unfolding lemma for `inducedMeanCurvature`. -/
theorem inducedMeanCurvature_def [IsManifold I ∞ M] [FiniteDimensional ℝ F] (f : M → F)
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hinj : ∀ x, Function.Injective (mvfderiv I f x)) (x : M) :
    inducedMeanCurvature I f hf hinj x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(TauCeti.inducedRiemannianMetric (n := ∞) f hf hinj).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) f hf hinj)
      NormedSpace.fromTangentSpace (f x) (immersionMeanCurvature I 𝓘(ℝ, F) f x) := by rfl

end InducedVolumeAndVelocity

/-! ### 2. Chart Formula, Continuity, and 1D Curvature Identity for Mean Curvature -/

section MeanCurvatureProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem starProjection_orthogonal_range_mfderiv_eq (f : M → F) (x : M) (w : F) :
    ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f x).toLinearMap)ᗮ.starProjection
      (w : TangentSpace 𝓘(ℝ, F) (f x)) : F) =
      (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection w := by
  let KT := LinearMap.range (mfderiv I 𝓘(ℝ, F) f x).toLinearMap
  let KF := LinearMap.range (mvfderiv I f x).toLinearMap
  let eT : F ≃L[ℝ] TangentSpace 𝓘(ℝ, F) (f x) := (NormedSpace.fromTangentSpace (f x)).symm
  have hdecomp : eT (KF.starProjection w) + eT (KFᗮ.starProjection w) = eT w := by
    rw [← map_add, Submodule.starProjection_add_starProjection_orthogonal]
  have htan : eT (KF.starProjection w) ∈ KT := by
    obtain ⟨u, hu⟩ := Submodule.starProjection_apply_mem KF w
    exact ⟨u, hu ▸ rfl⟩
  have hnor : eT (KFᗮ.starProjection w) ∈ KTᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u)
      (Submodule.starProjection_apply_mem KFᗮ w)
  have hproj : KTᗮ.starProjection (eT w) = eT (KFᗮ.starProjection w) := by
    rw [← hdecomp, map_add, Submodule.starProjection_orthogonal_apply_eq_zero htan, zero_add,
      Submodule.starProjection_eq_self_iff.mpr hnor]
  exact congrArg (NormedSpace.fromTangentSpace (f x)) hproj

omit [FiniteDimensional ℝ F] in
private theorem inner_starProjection_orthogonal_range_mfderiv_eq
    (f : M → F) (x : M) (w : TangentSpace 𝓘(ℝ, F) (f x)) (z : F) :
    inner ℝ w ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f x).toLinearMap)ᗮ.starProjection
      (z : TangentSpace 𝓘(ℝ, F) (f x))) =
      inner ℝ (w : F) ((LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection z) :=
  congrArg (inner ℝ (w : F)) (starProjection_orthogonal_range_mfderiv_eq f x z)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem exists_mvfderiv_extChartAt_eq [I.Boundaryless] [IsManifold I ∞ M]
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (w : E) :
    ∃ u : TangentSpace I y, mvfderiv I (extChartAt I x₀) y u = w := by
  let φ := extChartAt I x₀
  have hyt : φ y ∈ φ.target := φ.map_source hy
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ y) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hyt)).mdifferentiableAt (by simp)
  have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ (φ.symm (φ y)) :=
    (((contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).mono
        (extChartAt_source I x₀).subset).contMDiffAt
      ((isOpen_extChartAt_source x₀).mem_nhds (by rw [φ.left_inv hy]; exact hy))).mdifferentiableAt
      (by simp)
  have hid : (φ ∘ φ.symm) =ᶠ[𝓝 (φ y)] id :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hyt) fun _ ↦ φ.right_inv
  have hcomp := mfderiv_comp_apply (φ y) hφ_md hsymm_md w
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  let u : TangentSpace I y := mfderiv 𝓘(ℝ, E) I φ.symm (φ y) w
  refine ⟨u, ?_⟩
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have hcast : ∀ (z : M) (_hz : z = y) (v : TangentSpace I z),
      (mfderiv I 𝓘(ℝ, E) φ z v : E) = (mfderiv I 𝓘(ℝ, E) φ y (v : TangentSpace I y) : E) := by
    rintro z rfl v; rfl
  exact (hcast (φ.symm (φ y)) (φ.left_inv hy) u).symm.trans hcomp.symm

omit [FiniteDimensional ℝ F] in
private theorem starProjection_deriv_deriv_comp_eq_chart_hessian
    [I.Boundaryless] [IsManifold I ∞ M] {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f) {x₀ : M}
    {γ : ℝ → M} (hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0) (hγ_mem : γ 0 ∈ (extChartAt I x₀).source) :
    ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f (γ 0)).toLinearMap)ᗮ.starProjection
      (deriv (deriv (f ∘ γ)) 0 : TangentSpace 𝓘(ℝ, F) (f (γ 0))) : F) =
      ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f (γ 0)).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ (γ 0))
          (mvfderiv I (extChartAt I x₀) (γ 0) (curveVelocity I γ 0))
          (mvfderiv I (extChartAt I x₀) (γ 0) (curveVelocity I γ 0))) : F) := by
  let φ := extChartAt I x₀; let fhat : E → F := f ∘ φ.symm; let c : ℝ → E := φ ∘ γ
  have htarget_nhds : φ.target ∈ 𝓝 (φ (γ 0)) :=
    (isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hγ_mem)
  have hfhat_at : ContDiffAt ℝ 2 fhat (φ (γ 0)) := contMDiffAt_iff_contDiffAt.mp <|
    (hf (φ.symm (φ (γ 0)))).comp (φ (γ 0))
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt htarget_nhds)
  have hφ_at : ContMDiffAt I 𝓘(ℝ, E) 2 φ (γ 0) :=
    ((contMDiffOn_extChartAt (I := I) (x := x₀)).mono (extChartAt_source I x₀).subset).contMDiffAt
      ((isOpen_extChartAt_source x₀).mem_nhds hγ_mem)
  have hc_sm : ContDiffAt ℝ 2 c 0 := contMDiffAt_iff_contDiffAt.mp (hφ_at.comp 0 hγ_sm)
  have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ (γ 0) := hφ_at.mdifferentiableAt (by norm_num)
  have hc_deriv0 : HasDerivAt c (mvfderiv I φ (γ 0) (curveVelocity I γ 0)) 0 := by
    have hmc := mfderiv_comp_apply (0 : ℝ) hφ_md (hγ_sm.mdifferentiableAt (by norm_num)) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at hmc
    have h12 : deriv c 0 = mvfderiv I φ (γ 0) (curveVelocity I γ 0) := by
      change _ = NormedSpace.fromTangentSpace (φ (γ 0))
        (mfderiv I 𝓘(ℝ, E) φ (γ 0) (curveVelocity I γ 0))
      rw [curveVelocity_apply, ← hmc]; rfl
    rw [← h12]; exact (hc_sm.differentiableAt (by norm_num)).hasDerivAt
  have hfg_eq : (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fhat ∘ c := Filter.Eventually.mono
    (hγ_sm.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hγ_mem))
    fun r hr ↦ by simp only [Function.comp_apply, fhat, c]; rw [φ.left_inv hr]
  have hdfg_eq : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun r ↦ fderiv ℝ fhat (c r) (deriv c r) := by
    obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := _root_.eventually_nhds_iff.mp hfg_eq
    filter_upwards [hU₀_open.mem_nhds h0U₀,
      hc_sm.continuousAt.preimage_mem_nhds (hfhat_at.eventually (by simp)),
      hc_sm.eventually (by simp)] with r hrU₀ hrfhat hrc
    have hr_eq : (f ∘ γ) =ᶠ[𝓝 r] fhat ∘ c :=
      Filter.eventually_of_mem (hU₀_open.mem_nhds hrU₀) hU₀_sub
    rw [hr_eq.deriv_eq]
    have h1 := (show ContDiffAt ℝ 2 fhat (c r) from hrfhat).differentiableAt (by norm_num)
    have h2 := (show ContDiffAt ℝ 2 c r from hrc).differentiableAt (by norm_num)
    exact (h1.hasFDerivAt.comp_hasDerivAt r h2.hasDerivAt).deriv
  have hd2_eq : deriv (deriv (f ∘ γ)) 0 =
      fderiv ℝ (fderiv ℝ fhat) (φ (γ 0)) (mvfderiv I φ (γ 0) (curveVelocity I γ 0))
          (mvfderiv I φ (γ 0) (curveVelocity I γ 0)) +
        fderiv ℝ fhat (φ (γ 0)) (deriv (deriv c) 0) := by
    rw [hdfg_eq.deriv_eq]
    have hB := ((hfhat_at.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hc_deriv0
    have hdc_diff : DifferentiableAt ℝ (deriv c) 0 :=
      ((hc_sm.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const (1 : ℝ))
    have hprod := hB.clm_apply hdc_diff.hasDerivAt
    rw [hc_deriv0.deriv] at hprod; exact hprod.deriv
  obtain ⟨u, hu⟩ := exists_mvfderiv_extChartAt_eq hγ_mem (deriv (deriv c) 0)
  have hfhat_tan : fderiv ℝ fhat (φ (γ 0)) (deriv (deriv c) 0) =
      (mfderiv I 𝓘(ℝ, F) f (γ 0) u : F) := by
    rw [← hu]
    have hcomp_eq : (fhat ∘ φ) =ᶠ[𝓝 (γ 0)] f :=
      Filter.eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hγ_mem) fun z hz ↦ by
        simp [fhat, φ.left_inv hz]
    have hmc := PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt
      ((hfhat_at.differentiableAt (by norm_num)).hasFDerivAt) hφ_md u
    rw [hcomp_eq.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply] at hmc; exact hmc.symm
  let K : Submodule ℝ (TangentSpace 𝓘(ℝ, F) (f (γ 0))) :=
    LinearMap.range (mfderiv I 𝓘(ℝ, F) f (γ 0)).toLinearMap
  let eT : F ≃L[ℝ] TangentSpace 𝓘(ℝ, F) (f (γ 0)) := (NormedSpace.fromTangentSpace (f (γ 0))).symm
  have hkill : Kᗮ.starProjection (eT (fderiv ℝ fhat (φ (γ 0)) (deriv (deriv c) 0))) = 0 := by
    rw [hfhat_tan]; exact Submodule.starProjection_orthogonal_apply_eq_zero ⟨u, rfl⟩
  have hd2_T : eT (deriv (deriv (f ∘ γ)) 0) =
      eT (fderiv ℝ (fderiv ℝ fhat) (φ (γ 0)) (mvfderiv I φ (γ 0) (curveVelocity I γ 0))
        (mvfderiv I φ (γ 0) (curveVelocity I γ 0))) +
      eT (fderiv ℝ fhat (φ (γ 0)) (deriv (deriv c) 0)) := by rw [← map_add, hd2_eq]
  exact congrArg (NormedSpace.fromTangentSpace (f (γ 0))) (by
    change Kᗮ.starProjection (eT (deriv (deriv (f ∘ γ)) 0)) = _
    rw [hd2_T, map_add, hkill, add_zero]; rfl)

private theorem immersionSecondFundamentalFormDiag_eq_chart_hessian
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source) (v : TangentSpace I y) :
    (immersionSecondFundamentalFormDiag I 𝓘(ℝ, F) f y v : F) =
      ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f y).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ y)
          (mvfderiv I (extChartAt I x₀) y v) (mvfderiv I (extChartAt I x₀) y v)) : F) := by
  let γ : ℝ → M := maximalGeodesic I M y v
  have hs_nhds : geodesicInterval I M y v ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_geo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) y v
  have hγ0 : γ 0 = y := maximalGeodesic_zero y v
  have hvel : (curveVelocity I γ 0 : E) = v := by
    have hinit := congrArg TotalSpace.snd hγ_geo.initial_eq
    rw [curveVelocityWithin_of_mem_nhds hs_nhds] at hinit; exact hinit
  have hcongrL : ∀ (z : M) (_hz : z = y),
      ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f z).toLinearMap)ᗮ.starProjection
        (deriv (deriv (f ∘ γ)) 0 : TangentSpace 𝓘(ℝ, F) (f z)) : F) =
      ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f y).toLinearMap)ᗮ.starProjection
        (deriv (deriv (f ∘ γ)) 0 : TangentSpace 𝓘(ℝ, F) (f y)) : F) := by rintro z rfl; rfl
  have hcongrR : ∀ (z : M) (_hz : z = y) (w : TangentSpace I z) (_hw : (w : E) = (v : E)),
      ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f z).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ z)
          ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) z) w)
          ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) z) w)) : F) =
      ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f y).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ y)
          ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y) v)
          ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y) v)) : F) := by
    rintro z rfl w hw; obtain rfl : w = v := hw; rfl
  rw [immersionSecondFundamentalFormDiag_euclidean I hf y v]
  have hmain := starProjection_deriv_deriv_comp_eq_chart_hessian (x₀ := x₀) hf
    (hγ_geo.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs_nhds)
    (by change γ 0 ∈ (extChartAt I x₀).source; rw [hγ0]; exact hy)
  exact (hcongrL (γ 0) hγ0).symm.trans (hmain.trans (hcongrR (γ 0) hγ0 (curveVelocity I γ 0) hvel))

/-- Chart-Hessian formula for the ambient mean curvature vector in any orthonormal basis of
`TangentSpace I y` at any point `y` of a chart source. -/
theorem immersionMeanCurvature_eq_sum_orthonormalBasis
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f) {x₀ y : M}
    (hy : y ∈ (extChartAt I x₀).source)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I y)) :
    (immersionMeanCurvature I 𝓘(ℝ, F) f y : F) =
      ∑ i, ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f y).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x₀).symm)) (extChartAt I x₀ y)
          (mvfderiv I (extChartAt I x₀) y (b i))
          (mvfderiv I (extChartAt I x₀) y (b i))) : F) := by
  let φ := extChartAt I x₀
  let fhat : E → F := f ∘ φ.symm
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I y)
  have hb₀ : (immersionMeanCurvature I 𝓘(ℝ, F) f y : F) =
      ∑ i, ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f y).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ fhat) (φ y)
          (mvfderiv I φ y (b₀ i)) (mvfderiv I φ y (b₀ i))) : F) := by
    rw [immersionMeanCurvature_def]
    exact Finset.sum_congr rfl fun i _ ↦
      immersionSecondFundamentalFormDiag_eq_chart_hessian hf hy (b₀ i)
  rw [hb₀]
  refine ext_inner_left ℝ fun w : TangentSpace 𝓘(ℝ, F) (f y) ↦ ?_
  rw [inner_sum, inner_sum]
  let P : F →L[ℝ] F :=
    ((LinearMap.range (mvfderiv I f y).toLinearMap)ᗮ.starProjection).toContinuousLinearMap
  let B : TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun u v ↦ inner ℝ (w : F)
      (P (fderiv ℝ (fderiv ℝ fhat) (φ y) (mvfderiv I φ y u) (mvfderiv I φ y v))))
    (fun _ _ _ ↦ by simp only [map_add, add_apply]; exact inner_add_right _ _ _)
    (fun _ _ _ ↦ by
      simp only [map_smul, smul_apply]; exact real_inner_smul_right _ _ _)
    (fun _ _ _ ↦ by simp only [map_add]; exact inner_add_right _ _ _)
    (fun _ _ _ ↦ by simp only [map_smul]; exact real_inner_smul_right _ _ _)
  have hb₀_B :
      ∑ i, inner ℝ w ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f y).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ fhat) (φ y) (mvfderiv I φ y (b₀ i)) (mvfderiv I φ y (b₀ i)))) =
      ∑ i, B (b₀ i) (b₀ i) :=
    Finset.sum_congr rfl fun i _ ↦ inner_starProjection_orthogonal_range_mfderiv_eq f y w _
  have hb_B :
      ∑ i, inner ℝ w ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f y).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ y) (mvfderiv I φ y (b i)) (mvfderiv I φ y (b i)))) =
      ∑ i, B (b i) (b i) :=
    Finset.sum_congr rfl fun i _ ↦ inner_starProjection_orthogonal_range_mfderiv_eq f y w _
  rw [hb₀_B, hb_B, ← TauCeti.bilinFormTrace_eq_sum B b₀, TauCeti.bilinFormTrace_eq_sum B b]

private def tangentProj (I : ModelWithCorners ℝ E H) (f : M → F) (W : M → F) (y : M) : F :=
  (LinearMap.range (mvfderiv I f y).toLinearMap).starProjection (W y)

private def normalProj (I : ModelWithCorners ℝ E H) (f : M → F) (W : M → F) (y : M) : F :=
  (LinearMap.range (mvfderiv I f y).toLinearMap)ᗮ.starProjection (W y)

private def tangentLift (I : ModelWithCorners ℝ E H) (f : M → F)
    (hinj : ∀ y, Function.Injective (mvfderiv I f y)) (W : M → F) (y : M) : TangentSpace I y :=
  (LinearEquiv.ofInjective (mvfderiv I f y).toLinearMap (hinj y)).symm
    ⟨tangentProj I f W y, Submodule.starProjection_apply_mem _ _⟩

omit [FiniteDimensional ℝ F] in
private theorem mvfderiv_tangentLift (I : ModelWithCorners ℝ E H) (f : M → F)
    (hinj : ∀ y, Function.Injective (mvfderiv I f y)) (W : M → F) (y : M) :
    mvfderiv I f y (tangentLift I f hinj W y) = tangentProj I f W y :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (mvfderiv I f y).toLinearMap
    (hinj y)).apply_symm_apply ⟨tangentProj I f W y, Submodule.starProjection_apply_mem _ _⟩)

omit [FiniteDimensional ℝ F] in
private theorem tangentProj_add_normalProj (I : ModelWithCorners ℝ E H) (f : M → F)
    (W : M → F) (y : M) : tangentProj I f W y + normalProj I f W y = W y :=
  (LinearMap.range (mvfderiv I f y).toLinearMap).starProjection_add_starProjection_orthogonal (W y)

omit [FiniteDimensional ℝ F] in
private theorem inner_mvfderiv_normalProj (I : ModelWithCorners ℝ E H) (f : M → F)
    (W : M → F) (y : M) (v : TangentSpace I y) :
    inner ℝ (mvfderiv I f y v) (normalProj I f W y) = 0 :=
  Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ v)
    (Submodule.starProjection_apply_mem _ _)

omit [FiniteDimensional ℝ F] in
private theorem contMDiffAt_tangentLift_and_normalProj [IsManifold I ∞ M]
    (m : ℕ∞ω) [IsManifold I (m + 1) M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) (m + 1) f)
    (hinj : ∀ y, Function.Injective (mvfderiv I f y))
    {W : M → F} {x₀ : M} (hW : ContMDiffAt I 𝓘(ℝ, F) m W x₀) :
    ContMDiffAt I I.tangent m
        (fun y ↦ TotalSpace.mk' E y (tangentLift I f hinj W y)) x₀ ∧
      ContMDiffAt I 𝓘(ℝ, F) m (normalProj I f W) x₀ := by
  let g_m := TauCeti.inducedRiemannianMetric (n := m) f hf hinj
  let instRB : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_m.toRiemannianMetric⟩
  let instCRB : IsContMDiffRiemannianBundle I m E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g_m
  let Φ : Π y : M, TangentSpace I y →L[ℝ] ℝ := fun y ↦ (innerSL ℝ (W y)).comp (mvfderiv I f y)
  have hΦ : ∀ j : Fin (Module.finrank ℝ E),
      ContMDiffAt I 𝓘(ℝ) m (fun y ↦ Φ y (chartLocalFrame (I := I) x₀ j y)) x₀ := fun j ↦
    ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp x₀ hW).clm_apply
      (((hf x₀).contMDiffAt_mvfderiv_apply (m := m) le_rfl).comp x₀
        ((contMDiffOn_chartLocalFrame (I := I) (n := m) x₀ j).contMDiffAt
          ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E (TangentSpace I) x₀))))
  have heq : ∀ y : M, tangentLift I f hinj W y = Riemannian.Tensor.rieszDual (I := I) y (Φ y) := by
    intro y
    refine (Riemannian.Tensor.eq_rieszDual_iff_inner_eq (I := I)).mpr fun v ↦ ?_
    change g_m.inner y (tangentLift I f hinj W y) v = inner ℝ (W y) (mvfderiv I f y v)
    dsimp only [g_m]
    have h0 : inner ℝ (normalProj I f W y) (mvfderiv I f y v) = 0 :=
      (real_inner_comm _ _).trans (inner_mvfderiv_normalProj I f W y v)
    rw [TauCeti.inducedRiemannianMetric_inner (n := m) f hf hinj, mvfderiv_tangentLift I,
      eq_sub_of_add_eq (tangentProj_add_normalProj I f W y), inner_sub_left, h0, sub_zero,
      real_inner_comm]
  have htan : ContMDiffAt I I.tangent m
      (fun y ↦ TotalSpace.mk' E y (tangentLift I f hinj W y)) x₀ :=
    (Riemannian.Tensor.contMDiffAt_rieszDual x₀ (mem_chart_source H x₀) hΦ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' E y) (heq y))
  have hproj : ContMDiffAt I 𝓘(ℝ, F) m (tangentProj I f W) x₀ :=
    (((hf x₀).contMDiffAt_mvfderiv_apply (m := m) le_rfl).comp x₀ htan).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (mvfderiv_tangentLift I f hinj W y).symm)
  exact ⟨htan, (hW.sub hproj).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    eq_sub_of_add_eq' (tangentProj_add_normalProj I f W y))⟩

section RiemannianMeanCurvature

variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]

/-- Continuity of the ambient mean curvature vector of a `C^2` immersion. -/
theorem continuous_immersionMeanCurvature
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f) (hinj : ∀ y, Function.Injective (mvfderiv I f y)) :
    Continuous (fun y ↦ NormedSpace.fromTangentSpace (f y)
      (immersionMeanCurvature I 𝓘(ℝ, F) f y)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨U, hU, hx₀U, u, hu_frame, hu_ortho⟩ := TauCeti.exists_isLocalFrameOn_orthonormal
    (I := I) (F := E) (V := fun y : M ↦ TangentSpace I y) (n := ∞) x₀
  let φ := extChartAt I x₀; let fhat : E → F := f ∘ φ.symm; let V : Set M := U ∩ φ.source
  have hV_nhds : V ∈ 𝓝 x₀ := (hU.inter (isOpen_extChartAt_source x₀)).mem_nhds
    ⟨hx₀U, mem_extChartAt_source x₀⟩
  have hfhat_cont : ContinuousOn (fun z ↦ fderiv ℝ (fderiv ℝ fhat) z) φ.target := by
    have hfhat_cd : ContDiffOn ℝ 2 fhat φ.target :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    exact (hfhat_cd.fderiv_of_isOpen (isOpen_extChartAt_target x₀)
      (by norm_num)).continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target x₀) le_rfl
  let W : Fin (Module.finrank ℝ E) → M → F := fun i y ↦
    fderiv ℝ (fderiv ℝ fhat) (φ y) (mvfderiv I φ y (u i y)) (mvfderiv I φ y (u i y))
  have hterm_cont : ∀ i : Fin (Module.finrank ℝ E), ContinuousAt (normalProj I f (W i)) x₀ := by
    intro i
    have _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have hdu_on : ContinuousOn (fun y ↦ mvfderiv I φ y (u i y)) V := fun y hy ↦
      (((contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).contMDiffAt
        ((chartAt H x₀).open_source.mem_nhds
          (by rw [← extChartAt_source I x₀]; exact hy.2))).contMDiffAt_mvfderiv_apply
        (m := ∞) le_rfl |>.comp y
        ((hu_frame.contMDiffOn i).contMDiffAt (hU.mem_nhds hy.1))).continuousAt.continuousWithinAt
    have hW_on : ContinuousOn (W i) V :=
      ((hfhat_cont.comp ((continuousOn_extChartAt x₀).mono inter_subset_right)
        fun _ hy ↦ φ.map_source hy.2).clm_apply hdu_on).clm_apply hdu_on
    exact (contMDiffAt_tangentLift_and_normalProj (I := I) 0 (hf.of_le (by norm_num)) hinj
      ((contMDiffOn_zero_iff.2 hW_on).contMDiffAt hV_nhds)).2.continuousAt
  have heq : (fun y ↦ NormedSpace.fromTangentSpace (f y)
      (immersionMeanCurvature I 𝓘(ℝ, F) f y)) =ᶠ[𝓝 x₀]
      fun y ↦ ∑ i : Fin (Module.finrank ℝ E), normalProj I f (W i) y := by
    filter_upwards [hV_nhds] with y hy
    have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ (TangentSpace I y) := by
      simp only [Fintype.card_fin]; rfl
    let b := (basisOfLinearIndependentOfCardEqFinrank' (fun i ↦ u i y)
      (hu_ortho y hy.1).linearIndependent hcard).toOrthonormalBasis
      (by simpa using hu_ortho y hy.1)
    change (immersionMeanCurvature I 𝓘(ℝ, F) f y : F) = _
    rw [immersionMeanCurvature_eq_sum_orthonormalBasis hf hy.2 b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : b i = u i y := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [hbi]; exact starProjection_orthogonal_range_mfderiv_eq f y _
  exact (show ContinuousAt (fun y ↦ ∑ i : Fin (Module.finrank ℝ E), normalProj I f (W i) y) x₀
    by fun_prop).congr_of_eventuallyEq heq

/-- For a compact manifold, if the ambient mean curvature vector of a smooth immersion is nonzero
at some point, then `∫ x, ‖H(x)‖^2 dV_{g_f} > 0`. -/
theorem integral_norm_sq_immersionMeanCurvature_pos
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x))
    (hH : ∃ x₀ : M, immersionMeanCurvature I 𝓘(ℝ, F) f x₀ ≠ 0) :
    0 < ∫ x, ‖NormedSpace.fromTangentSpace (f x) (immersionMeanCurvature I 𝓘(ℝ, F) f x)‖ ^ 2
        ∂inducedVolume I M f hf hinj := by
  let φ : M → ℝ := fun y ↦
    ‖NormedSpace.fromTangentSpace (f y) (immersionMeanCurvature I 𝓘(ℝ, F) f y)‖ ^ 2
  change 0 < ∫ x, φ x ∂inducedVolume I M f hf hinj
  have hφ_cont : Continuous φ :=
    (continuous_immersionMeanCurvature (hf.of_le (by simp)) hinj).norm.pow 2
  obtain ⟨x₀, hx₀⟩ := hH
  have hx₀_pos : 0 < φ x₀ := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
    hx₀ ((NormedSpace.fromTangentSpace (f x₀)).injective (h0.trans (map_zero _).symm)))
  let c : ℝ := φ x₀ / 2; let W : Set M := {y | c < φ y} ∩ (chartAt H x₀).source
  have hW_open : IsOpen W := (isOpen_lt continuous_const hφ_cont).inter (chartAt H x₀).open_source
  have hx₀W : x₀ ∈ W := ⟨by dsimp [c]; linarith, mem_chart_source H x₀⟩
  let g := TauCeti.inducedRiemannianMetric (n := ∞) f hf hinj
  let instRB : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let instFM := isFiniteMeasure_inducedVolume f hf hinj
  have hW_pos : 0 < (inducedVolume I M f hf hinj).real W := by
    rw [inducedVolume_def, metricRiemannianVolume_def]
    refine ENNReal.toReal_pos ?_ (by finiteness)
    rw [TauCeti.riemannianVolume_apply_of_subset inter_subset_right]
    exact (TauCeti.chartRiemannianVolume_pos_of_isOpen_subset_source x₀ hW_open
      inter_subset_right ⟨x₀, hx₀W⟩).ne'
  have hφ_int : Integrable φ (inducedVolume I M f hf hinj) :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle1 : c * (inducedVolume I M f hf hinj).real W ≤
      ∫ y in W, φ y ∂inducedVolume I M f hf hinj := by
    rw [← show ∫ _ in W, c ∂inducedVolume I M f hf hinj =
      c * (inducedVolume I M f hf hinj).real W by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrable_const c).integrableOn
      hφ_int.integrableOn hW_open.measurableSet fun y hy ↦ hy.1.le
  exact (mul_pos (half_pos hx₀_pos) hW_pos).trans_le
    (hle1.trans (setIntegral_le_integral hφ_int (Eventually.of_forall fun _ ↦ sq_nonneg _)))

/-- **1D unit-speed curvature identity**: on a 1-dimensional manifold (`finrank ℝ E = 1`),
for any `C^2` isometric immersion `f : M → F` and any `C^2` curve `c : ℝ → M` through `x` that has
unit speed `‖(f ∘ c)'(s)‖ = 1` near `0`, the ambient mean curvature vector at `x` equals the
second derivative `(f ∘ c)''(0)`. -/
theorem immersionMeanCurvature_eq_deriv_deriv_of_unitSpeed
    (hdim : Module.finrank ℝ E = 1) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hf_iso : ∀ y (u w : TangentSpace I y),
      inner ℝ u w = inner ℝ (mvfderiv I f y u) (mvfderiv I f y w))
    {x : M} {c : ℝ → M} (hc_sm : ContMDiffAt 𝓘(ℝ, ℝ) I 2 c 0)
    (hc0 : c 0 = x) (hc_speed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv (f ∘ c) s‖ = 1) :
    NormedSpace.fromTangentSpace (f x) (immersionMeanCurvature I 𝓘(ℝ, F) f x) =
      deriv (deriv (f ∘ c)) 0 := by
  rcases hc0 with rfl
  let v : TangentSpace I (c 0) := curveVelocity I c 0
  have hfc_at : ContDiffAt ℝ 2 (f ∘ c) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((hf (c 0)).comp 0 hc_sm)
  have hfc_deriv0 : mvfderiv I f (c 0) v = deriv (f ∘ c) 0 := by
    have hmc := mfderiv_comp_apply (0 : ℝ) ((hf (c 0)).mdifferentiableAt (by norm_num))
      (hc_sm.mdifferentiableAt (by norm_num)) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at hmc
    change NormedSpace.fromTangentSpace (f (c 0)) (mfderiv I 𝓘(ℝ, F) f (c 0) v) = _
    rw [show v = mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) from curveVelocity_apply, ← hmc]; rfl
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hf_iso, hfc_deriv0, real_inner_self_eq_norm_sq,
        hc_speed.self_of_nhds, one_pow]
    nlinarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  let _ : FiniteDimensional ℝ (TangentSpace I (c 0)) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) (c 0)
  have hfin : Module.finrank ℝ (TangentSpace I (c 0)) = 1 := by
    change Module.finrank ℝ E = 1; exact hdim
  let u : Fin 1 → TangentSpace I (c 0) := fun _ ↦ v
  have hu : Orthonormal ℝ u := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i; fin_cases j; simp [u, hv_norm]
  let b := (basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent
    (by simp [hfin])).toOrthonormalBasis (by simpa using hu)
  have hb0 : b 0 = v := by simp [b, u, coe_basisOfLinearIndependentOfCardEqFinrank']
  have hH_sum := immersionMeanCurvature_eq_sum_orthonormalBasis hf (mem_extChartAt_source (c 0)) b
  rw [Fin.sum_univ_one, hb0] at hH_sum
  have hH_proj : (immersionMeanCurvature I 𝓘(ℝ, F) f (c 0) : F) =
      ((LinearMap.range (mfderiv I 𝓘(ℝ, F) f (c 0)).toLinearMap)ᗮ.starProjection
        (deriv (deriv (f ∘ c)) 0 : TangentSpace 𝓘(ℝ, F) (f (c 0))) : F) :=
    hH_sum.trans (starProjection_deriv_deriv_comp_eq_chart_hessian hf hc_sm
      (mem_extChartAt_source (c 0))).symm
  have hdc_diff : DifferentiableAt ℝ (deriv (f ∘ c)) 0 :=
    ((hfc_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hd_zero := (hdc_diff.hasDerivAt.inner ℝ hdc_diff.hasDerivAt).unique
    ((hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq
      (hc_speed.mono fun s hs ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hs, one_pow]))
  have horth_v : inner ℝ (deriv (f ∘ c) 0) (deriv (deriv (f ∘ c)) 0) = 0 := by
    linarith [real_inner_comm (deriv (deriv (f ∘ c)) 0) (deriv (f ∘ c) 0)]
  have hspan_top : (ℝ ∙ v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv_ne, hfin])
  have hmem_orth : (deriv (deriv (f ∘ c)) 0 : TangentSpace 𝓘(ℝ, F) (f (c 0))) ∈
      (LinearMap.range (mfderiv I 𝓘(ℝ, F) f (c 0)).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (show w ∈ (ℝ ∙ v) by rw [hspan_top]; trivial)
    change inner ℝ (mvfderiv I f (c 0) (r • v)) (deriv (deriv (f ∘ c)) 0) = 0
    rw [map_smul, real_inner_smul_left, hfc_deriv0, horth_v, mul_zero]
  change (immersionMeanCurvature I 𝓘(ℝ, F) f (c 0) : F) = deriv (deriv (f ∘ c)) 0
  rw [hH_proj, Submodule.starProjection_eq_self_iff.mpr hmem_orth]; rfl

/-- Squared norm of the ambient mean curvature vector of a 1D curve along any `C^2` unit-speed
parameterization. -/
theorem norm_sq_immersionMeanCurvature_eq_second_deriv_sq_of_finrank_eq_one
    (hdim : Module.finrank ℝ E = 1) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hf_iso : ∀ y (u w : TangentSpace I y),
      inner ℝ u w = inner ℝ (mvfderiv I f y u) (mvfderiv I f y w))
    {x : M} {c : ℝ → M} (hc_sm : ContMDiffAt 𝓘(ℝ, ℝ) I 2 c 0)
    (hc0 : c 0 = x) (hc_speed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv (f ∘ c) s‖ = 1) :
    ‖immersionMeanCurvature I 𝓘(ℝ, F) f x‖ ^ 2 = ‖deriv (deriv (f ∘ c)) 0‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact congrArg (fun z : F ↦ inner ℝ z z)
    (immersionMeanCurvature_eq_deriv_deriv_of_unitSpeed hdim hf hf_iso hc_sm hc0 hc_speed)

end RiemannianMeanCurvature

end MeanCurvatureProperties

/-! ### 3. Gauss's First Variation Formula for Induced Volume -/

section GaussFirstVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

local instance instIsNormableSpaceTangentSpaceFirstVariation (y : M) :
    IsNormableSpace ℝ (TangentSpace I y) :=
  instIsNormableSpaceTangentSpace I y

private theorem sum_inner_mvfderiv_normal_eq_neg_inner_immersionMeanCurvature
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) 2 f) {W : M → F} (hW : ContMDiff I 𝓘(ℝ, F) 1 W)
    (hW_orth : ∀ y : M, W y ∈ (LinearMap.range (mvfderiv I f y).toLinearMap)ᗮ) (x : M) :
    ∑ i, inner ℝ (mvfderiv I f x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (mvfderiv I W x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) =
      -inner ℝ (NormedSpace.fromTangentSpace (f x)
        (immersionMeanCurvature I 𝓘(ℝ, F) f x)) (W x) := by
  let φ := extChartAt I x; let fhat : E → F := f ∘ φ.symm; let What : E → F := W ∘ φ.symm
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hx : x ∈ φ.source := mem_extChartAt_source x
  have htarget_open : IsOpen φ.target := isOpen_extChartAt_target x
  have htarget_nhds : φ.target ∈ 𝓝 (φ x) := htarget_open.mem_nhds (φ.map_source hx)
  have hfhat_cd : ContDiffOn ℝ 2 fhat φ.target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hWhat_cd : ContDiffOn ℝ 1 What φ.target :=
    contMDiffOn_iff_contDiffOn.mp (hW.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hφ_md : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    ((contMDiffOn_extChartAt (I := I) (x := x) (n := ∞)).contMDiffAt
      ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))).mdifferentiableAt (by simp)
  have hf_comp : (fhat ∘ φ) =ᶠ[𝓝 x] f := Filter.eventually_of_mem
    ((isOpen_extChartAt_source x).mem_nhds hx) fun z hz ↦ by simp [fhat, φ.left_inv hz]
  have hW_comp : (What ∘ φ) =ᶠ[𝓝 x] W := Filter.eventually_of_mem
    ((isOpen_extChartAt_source x).mem_nhds hx) fun z hz ↦ by simp [What, φ.left_inv hz]
  have hfhat_fd : DifferentiableAt ℝ fhat (φ x) :=
    (hfhat_cd.differentiableOn (by norm_num)).differentiableAt htarget_nhds
  have hWhat_fd : DifferentiableAt ℝ What (φ x) :=
    (hWhat_cd.differentiableOn one_ne_zero).differentiableAt htarget_nhds
  have hB : HasFDerivAt (fderiv ℝ fhat) (fderiv ℝ (fderiv ℝ fhat) (φ x)) (φ x) :=
    ((hfhat_cd.fderiv_of_isOpen htarget_open (m := 1) (by norm_num)).differentiableOn
      one_ne_zero).differentiableAt htarget_nhds |>.hasFDerivAt
  have hterm : ∀ i, inner ℝ (mvfderiv I f x (b i)) (mvfderiv I W x (b i)) =
      -inner ℝ (fderiv ℝ (fderiv ℝ fhat) (φ x) (mvfderiv I φ x (b i))
        (mvfderiv I φ x (b i))) (W x) := fun i ↦ by
    let u : E := mvfderiv I φ x (b i)
    have hfu : mvfderiv I f x (b i) = fderiv ℝ fhat (φ x) u := by
      have hmc := mvfderiv_comp_hasFDerivAt hfhat_fd.hasFDerivAt hφ_md (b i)
      rwa [hf_comp.mvfderiv_eq] at hmc
    have hWu : mvfderiv I W x (b i) = fderiv ℝ What (φ x) u := by
      have hmc := mvfderiv_comp_hasFDerivAt hWhat_fd.hasFDerivAt hφ_md (b i)
      rwa [hW_comp.mvfderiv_eq] at hmc
    have horth_on : ∀ z ∈ φ.target, inner ℝ (fderiv ℝ fhat z u) (What z) = 0 := fun z hz ↦ by
      have hz_src : φ.symm z ∈ φ.source := φ.map_target hz
      obtain ⟨w, hw⟩ := exists_mvfderiv_extChartAt_eq hz_src u
      have hf_comp_z : (fhat ∘ φ) =ᶠ[𝓝 (φ.symm z)] f := Filter.eventually_of_mem
        ((isOpen_extChartAt_source x).mem_nhds hz_src) fun y hy ↦ by simp [fhat, φ.left_inv hy]
      have hfz : HasFDerivAt fhat (fderiv ℝ fhat (φ (φ.symm z))) (φ (φ.symm z)) := by
        rw [φ.right_inv hz]
        exact ((hfhat_cd.differentiableOn (by norm_num)).differentiableAt
          (htarget_open.mem_nhds hz)).hasFDerivAt
      have hmc_z := PaperLib.Geometry.Riemannian.mvfderiv_comp_hasFDerivAt hfz
        ((((contMDiffOn_extChartAt (I := I) (x := x) (n := ∞)).mono
            (extChartAt_source I x).subset).contMDiffAt
          ((isOpen_extChartAt_source x).mem_nhds hz_src)).mdifferentiableAt (by simp)) w
      rw [hf_comp_z.mvfderiv_eq, φ.right_inv hz, hw] at hmc_z; rw [← hmc_z]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
        (hW_orth (φ.symm z))
    have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L u)
      ((((ContinuousLinearMap.apply ℝ F u).hasFDerivAt.comp (φ x) hB).inner ℝ
        hWhat_fd.hasFDerivAt).unique ((hasFDerivAt_const (0 : ℝ) (φ x)).congr_of_eventuallyEq
          (Filter.eventually_of_mem htarget_nhds horth_on)))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, fderivInnerCLM_apply] at heq
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, zero_apply] at heq
    rw [hfu, hWu, ← show What (φ x) = W x by simp [What, φ.left_inv hx]]; linarith
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib]
  congr 1
  rw [immersionMeanCurvature_eq_sum_orthonormalBasis hf hx b,
    map_sum (NormedSpace.fromTangentSpace (f x)), sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [starProjection_orthogonal_range_mfderiv_eq f x]
  change _ = inner ℝ ((LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection _) (W x)
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (hW_orth x)]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private abbrev inducedRB [IsManifold I ∞ M] (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
  ⟨(TauCeti.inducedRiemannianMetric (n := ∞) f hf hinj).toRiemannianMetric⟩

omit [FiniteDimensional ℝ F] in
private abbrev inducedCRB [IsManifold I ∞ M] (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x, Function.Injective (mvfderiv I f x)) :
    let _ := inducedRB (I := I) f hf hinj
    IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
  Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) f hf hinj)

omit [FiniteDimensional ℝ F] in
private theorem hasDerivAt_inducedTotalVolume_aux [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)] (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    let _ := inducedRB (I := I) (X t) (hslice t ht) (hinj t ht)
    let _ := inducedCRB (I := I) (X t) (hslice t ht) (hinj t ht)
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hinj τ hτ) else 0)
      (∫ x, ∑ i, inner ℝ (mvfderiv I (X t) x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
          (mvfderiv I (variationVelocity X t) x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        ∂inducedVolume I M (X t) (hslice t ht) (hinj t ht)) t := by
  intro hslice instRB _
  let g_t := TauCeti.inducedRiemannianMetric (n := ∞) (X t) (hslice t ht) (hinj t ht)
  let g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y) := fun τ ↦
    if hτ : τ ∈ U then TauCeti.inducedRiemannianMetric (n := ∞) (X τ) (hslice τ hτ) (hinj τ hτ)
    else g_t
  have hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ) := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hcomp : ContMDiffOn ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ, F) ∞
        (fun p : (ℝ × M) × M ↦ X p.1.1 p.2) ((U ×ˢ Set.univ) ×ˢ Set.univ) :=
      hX.comp (((contMDiff_fst : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ Prod.fst).comp
          (contMDiff_fst : ContMDiff ((𝓘(ℝ).prod I).prod I) (𝓘(ℝ).prod I) ∞ Prod.fst)).prodMk
          (contMDiff_snd : ContMDiff ((𝓘(ℝ).prod I).prod I) I ∞ Prod.snd)).contMDiffOn
        (fun p hp ↦ ⟨hp.1.1, mem_univ p.2⟩)
    have hL := ContMDiffAt.mfderiv (I := I) (I' := 𝓘(ℝ, F)) (m := ∞) (n := ∞)
      (x₀ := (t₀, x₀)) (fun (q : ℝ × M) (y : M) ↦ X q.1 y) Prod.snd
      (hcomp.contMDiffAt (((hU.prod isOpen_univ).prod isOpen_univ).mem_nhds
        ⟨⟨ht₀, mem_univ x₀⟩, mem_univ x₀⟩))
      (contMDiffAt_snd : ContMDiffAt (𝓘(ℝ).prod I) I ∞ Prod.snd (t₀, x₀)) le_rfl
    have htriv := Bundle.contMDiffAt_trivializationAt_bilinearForm_pullback
      (p₀ := (t₀, x₀)) (g := Prod.snd) (f := Function.uncurry X)
      (b := fun q ↦ (riemannianMetricVectorSpace F).inner (Function.uncurry X q))
      (L := fun q : ℝ × M ↦ mfderiv I 𝓘(ℝ, F) (X q.1) q.2) continuousAt_snd
      ((((riemannianMetricVectorSpace F).contMDiff _).of_le le_top :
        ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞ _ _).comp _
        (hX.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩))) hL
    refine contMDiffAt_totalSpace_iff.2
      ⟨(contMDiffAt_snd : ContMDiffAt (𝓘(ℝ).prod I) I ∞ Prod.snd (t₀, x₀)),
        htriv.congr_of_eventuallyEq ?_⟩
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ x₀⟩] with q hq
    obtain ⟨hq1, _⟩ := Set.mem_prod.mp hq
    have hfib : (g q.1).inner q.2 =
        (ContinuousLinearMap.precomp ℝ (mfderiv I 𝓘(ℝ, F) (X q.1) q.2)).comp
          (((riemannianMetricVectorSpace F).inner (Function.uncurry X q)).comp
            (mfderiv I 𝓘(ℝ, F) (X q.1) q.2)) := by
      ext v w; dsimp only [g]; rw [dite_eq_left hq1]
      exact TauCeti.inducedRiemannianMetric_inner (n := ∞) (X q.1)
        (hslice q.1 hq1) (hinj q.1 hq1) q.2 v w
    exact congrArg (fun φ : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 →L[ℝ] ℝ ↦
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀ ⟨q.2, φ⟩).2) hfib
  let dXt : Π y : M, TangentSpace I y →L[ℝ] F := fun y ↦ mvfderiv I (X t) y
  let dV : Π y : M, TangentSpace I y →L[ℝ] F := fun y ↦ mvfderiv I (variationVelocity X t) y
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
    (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).bilinearComp (dXt y) (dV y) +
    (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).bilinearComp (dV y) (dXt y)
  have hderiv_g : ∀ y : M, ∀ v w : TangentSpace I y,
      HasDerivAt (fun τ ↦ (g τ).inner y v w) (h y v w) t := fun y v w ↦ by
    have hXy : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, F) (minSmoothness ℝ 2)
        (Function.uncurry X) (t, y) :=
      (hX.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)).of_le (by simp)
    refine ((TauCeti.Manifold.hasDerivAt_mvfderiv_apply hXy v).inner ℝ
      (TauCeti.Manifold.hasDerivAt_mvfderiv_apply hXy w)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds ht) fun τ hτ ↦ by
        dsimp only [g]; rw [dite_eq_left hτ]
        exact TauCeti.inducedRiemannianMetric_inner (n := ∞) (X τ) (hslice τ hτ) (hinj τ hτ) y v w)
  have hfam := hasDerivAt_integral_metricFamily hU hg ht hderiv_g
    (F := fun _ _ ↦ (1 : ℝ)) contMDiffOn_const (F_t := fun _ ↦ (0 : ℝ))
    (fun _ ↦ hasDerivAt_const t (1 : ℝ))
  have hfun_eq : (fun τ ↦ ∫ _ : M, (1 : ℝ) ∂metricRiemannianVolume I M (g τ)) =ᶠ[𝓝 t]
      fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ) (hslice τ hτ) (hinj τ hτ) else 0 :=
    Filter.eventually_of_mem (hU.mem_nhds ht) fun τ hτ ↦ by
      dsimp only
      rw [integral_one_metricRiemannianVolume (g τ), dite_eq_left hτ, inducedTotalVolume_def]
      congr 1; dsimp [g]; exact dite_eq_left hτ
  have hgt : g t = g_t := by dsimp [g]; exact dite_eq_left ht
  have hint_eq :
      (∫ x, (0 + (1 / 2 : ℝ) * 1 * LinearMap.trace ℝ (TangentSpace I x)
          (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap)
        ∂metricRiemannianVolume I M (g t)) =
      (∫ x, ∑ i, inner ℝ (mvfderiv I (X t) x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
          (mvfderiv I (variationVelocity X t) x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        ∂inducedVolume I M (X t) (hslice t ht) (hinj t ht)) := by
    rw [hgt, ← inducedVolume_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    let A : TangentSpace I x →L[ℝ] TangentSpace I x :=
      (g_t.toNondegenerateMetric x).inverse.comp (h x)
    simp only [zero_add, mul_one]
    rw [LinearMap.trace_eq_sum_inner A.toLinearMap b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i))
      ((g_t.toNondegenerateMetric.isInvertible x).self_apply_inverse (h x (b i)))
    change g_t.toNondegenerateMetric x (A (b i)) (b i) = _ at hinv
    rw [g_t.toNondegenerateMetric_apply] at hinv
    have hh_diag : h x (b i) (b i) = 2 * inner ℝ (dXt x (b i)) (dV x (b i)) := by
      simp only [h, add_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
      rw [real_inner_comm (dV x (b i))]; ring
    dsimp only [dXt, dV, b] at hh_diag
    have hsymm : g_t.inner x (b i) (A (b i)) = g_t.inner x (A (b i)) (b i) :=
      g_t.toRiemannianMetric.symm x (b i) (A (b i))
    change 1 / 2 * g_t.inner x (b i) (A (b i)) = _; rw [hsymm, hinv, hh_diag]; ring
  exact (hfam.congr_of_eventuallyEq hfun_eq.symm).congr_deriv hint_eq

section CompactFirstVariation

variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- **Gauss's First Variation Formula for Induced Volume**:
for a smooth one-parameter family of immersions `X : ℝ → M → F` on an open interval `U` (`t ∈ U`),
the induced total volume `Vol(M, X_τ^* ⟨·,·⟩)` is differentiable at `t` with derivative
`-∫ x, ⟪H_{X_t}(x), ∂_t X_t(x)⟫ dV_{g_t}`. -/
theorem hasDerivAt_inducedTotalVolume
    {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)] (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hinj τ hτ) else 0)
      (-∫ x, inner ℝ (inducedMeanCurvature I (X t) (hslice t ht) (hinj t ht) x)
          (variationVelocity X t x)
        ∂inducedVolume I M (X t) (hslice t ht) (hinj t ht)) t := by
  intro hslice
  let g_t := TauCeti.inducedRiemannianMetric (n := ∞) (X t) (hslice t ht) (hinj t ht)
  let _ := inducedRB (I := I) (X t) (hslice t ht) (hinj t ht)
  let _ := inducedCRB (I := I) (X t) (hslice t ht) (hinj t ht)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContinuousRiemannianBundle g_t.toContinuousRiemannianMetric
  let _ := isFiniteMeasure_inducedVolume (X t) (hslice t ht) (hinj t ht)
  have hf : ContMDiff I 𝓘(ℝ, F) ∞ (X t) := hslice t ht
  let V : M → F := variationVelocity X t
  have hV : ContMDiff I 𝓘(ℝ, F) ∞ V := fun y ↦
    TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry
      (hX.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)) le_rfl
  let V_tan := tangentLift I (X t) (hinj t ht) V; let V_nor := normalProj I (X t) V
  have _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hsplit_sm : ∀ y : M, ContMDiffAt I I.tangent ∞ (fun z ↦ TotalSpace.mk' E z (V_tan z)) y ∧
      ContMDiffAt I 𝓘(ℝ, F) ∞ V_nor y := fun y ↦
    contMDiffAt_tangentLift_and_normalProj (I := I) ∞ (by simpa using hf) (hinj t ht) (hV y)
  have hV_tan : ContMDiff I I.tangent ∞ (T% V_tan) := fun y ↦ (hsplit_sm y).1
  have hV_nor : ContMDiff I 𝓘(ℝ, F) ∞ V_nor := fun y ↦ (hsplit_sm y).2
  let dfVtan : M → F := fun y ↦ mvfderiv I (X t) y (V_tan y)
  have hdfVtan : ContMDiff I 𝓘(ℝ, F) ∞ dfVtan := fun y ↦
    ((hf y).contMDiffAt_mvfderiv_apply (m := ∞) le_rfl).comp y (hV_tan y)
  have hV_decomp : V = dfVtan + V_nor := by
    ext y; dsimp only [Pi.add_apply, dfVtan, V_tan, V_nor]
    rw [mvfderiv_tangentLift I, tangentProj_add_normalProj I]
  have hint_pt : ∀ x : M,
      (∑ i, inner ℝ (mvfderiv I (X t) x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
          (mvfderiv I V x (stdOrthonormalBasis ℝ (TangentSpace I x) i))) =
      divergence I V_tan x -
        inner ℝ (inducedMeanCurvature I (X t) (hslice t ht) (hinj t ht) x) (V x) := by
    intro x; let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hdV_eq : ∀ i,
        mvfderiv I V x (b i) = mvfderiv I dfVtan x (b i) + mvfderiv I V_nor x (b i) := by
      intro i; rw [hV_decomp]
      have h12 := (((hdfVtan x).mdifferentiableAt (by simp)).hasMFDerivAt.add
        ((hV_nor x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
        mvfderiv_apply_eq_mfderiv_apply, h12]; rfl
    have htan_div :
        (∑ i, inner ℝ (mvfderiv I (X t) x (b i)) (mvfderiv I dfVtan x (b i))) =
        divergence I V_tan x := by
      rw [divergence_def, LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgauss := (isLeviCivitaConnection_leviCivitaConnection I).inner_apply_eq_inner_mvfderiv
        ((hf x).of_le (by simp))
        (fun y v w ↦ TauCeti.inducedRiemannianMetric_inner (n := ∞) (X t)
          (hslice t ht) (hinj t ht) y v w)
        (FiberBundle.mdifferentiableAt_extend I E (b i))
        ((hV_tan x).mdifferentiableAt (by simp)) (b i)
      rw [FiberBundle.extend_apply_self, real_inner_comm ((mvfderiv I (X t) x) (b i)),
        real_inner_comm (b i)] at hgauss
      exact hgauss.symm
    have hnor_H : (∑ i, inner ℝ (mvfderiv I (X t) x (b i)) (mvfderiv I V_nor x (b i))) =
        -inner ℝ (inducedMeanCurvature I (X t) (hslice t ht) (hinj t ht) x) (V x) := by
      have h1 := sum_inner_mvfderiv_normal_eq_neg_inner_immersionMeanCurvature
        (hf.of_le (by simp)) (hV_nor.of_le (by simp))
        (fun y ↦ Submodule.starProjection_apply_mem _ _) x
      have hH_orth : inner ℝ (NormedSpace.fromTangentSpace (X t x)
          (immersionMeanCurvature I 𝓘(ℝ, F) (X t) x)) (dfVtan x) = 0 := by
        have hmem := immersionMeanCurvature_mem_orthogonal I 𝓘(ℝ, F) (X t) x
        rw [Submodule.mem_orthogonal] at hmem; rw [real_inner_comm]
        exact hmem (mfderiv I 𝓘(ℝ, F) (X t) x (V_tan x)) ⟨V_tan x, rfl⟩
      rw [inducedMeanCurvature_def]
      change (∑ i, inner ℝ (mvfderiv I (X t) x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (mvfderiv I V_nor x (stdOrthonormalBasis ℝ (TangentSpace I x) i))) = _
      rw [h1, show V x = dfVtan x + V_nor x from congrFun hV_decomp x,
        inner_add_right, hH_orth, zero_add]
    change (∑ i, inner ℝ (mvfderiv I (X t) x (b i)) (mvfderiv I V x (b i))) = _
    rw [sub_eq_add_neg, ← htan_div, ← hnor_H, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdV_eq i, inner_add_right]
  have hvol_eq : inducedVolume I M (X t) (hslice t ht) (hinj t ht) = TauCeti.riemannianVolume I M :=
    inducedVolume_eq_riemannianVolume _ (hinj t ht) fun y v w ↦
      TauCeti.inducedRiemannianMetric_inner (n := ∞) (X t) (hslice t ht) (hinj t ht) y v w
  have hcs : HasCompactSupport (β := E) V_tan :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  have hdiv0 :
      (∫ x, divergence I V_tan x ∂inducedVolume I M (X t) (hslice t ht) (hinj t ht)) = 0 := by
    rw [hvol_eq]; exact TauCeti.Manifold.integral_divergence_eq_zero (hV_tan.of_le (by simp)) hcs
  refine (hasDerivAt_inducedTotalVolume_aux hU ht hX hinj).congr_deriv ?_
  rw [integral_congr_ae (Eventually.of_forall hint_pt),
    integral_sub (by rw [hvol_eq]; exact integrable_divergence (hV_tan.of_le (by simp)) hcs)
      (((continuous_immersionMeanCurvature (hf.of_le (by simp)) (hinj t ht)).inner
        hV.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    hdiv0, zero_sub]

/-- **Gauss's First Variation Formula on all of `ℝ`**: when `X : ℝ → M → F` is a smooth family of
immersions defined on all of `ℝ × M`, `t ↦ inducedTotalVolume I M (X t) ...` has derivative
`-∫ x, ⟪H_{X_t}(x), ∂_t X_t(x)⟫ dV_{g_t}` at every `t : ℝ`. -/
theorem hasDerivAt_inducedTotalVolume_univ {X : ℝ → M → F} (t : ℝ)
    (hX : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X))
    (hinj : ∀ τ : ℝ, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) :
    let hslice : ∀ τ : ℝ, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ ↦
      hX.comp (contMDiff_const.prodMk contMDiff_id)
    HasDerivAt (fun τ ↦ inducedTotalVolume I M (X τ) (hslice τ) (hinj τ))
      (-∫ x, inner ℝ (inducedMeanCurvature I (X t) (hslice t) (hinj t) x)
          (variationVelocity X t x)
        ∂inducedVolume I M (X t) (hslice t) (hinj t)) t := by
  intro hslice; classical
  exact (hasDerivAt_inducedTotalVolume isOpen_univ (Set.mem_univ t)
    (hX.contMDiffOn.mono (Set.subset_univ _)) (fun τ _ ↦ hinj τ)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by dsimp only; rw [dite_eq_left (Set.mem_univ τ)])

/-- **Direct normal variation formula**: when the variation velocity `∂_t X_t(x)` is orthogonal to
`d(X_t)_x(T_x M)` at every `x : M`, the induced total volume has derivative
`-∫ x, ⟪H_{X_t}(x), ∂_t X_t(x)⟫ dV_{g_t}` directly without tangential divergence. -/
theorem hasDerivAt_inducedTotalVolume_of_normal
    {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)] (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) (hnorm : ∀ x : M,
      variationVelocity X t x ∈ (LinearMap.range (mvfderiv I (X t) x).toLinearMap)ᗮ) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hinj τ hτ) else 0)
      (-∫ x, inner ℝ (inducedMeanCurvature I (X t) (hslice t ht) (hinj t ht) x)
          (variationVelocity X t x)
        ∂inducedVolume I M (X t) (hslice t ht) (hinj t ht)) t := by
  intro hslice
  let _ := inducedRB (I := I) (X t) (hslice t ht) (hinj t ht)
  let _ := inducedCRB (I := I) (X t) (hslice t ht) (hinj t ht)
  have hV : ContMDiff I 𝓘(ℝ, F) ∞ (variationVelocity X t) := fun y ↦
    TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry
      (hX.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ y⟩)) le_rfl
  refine (hasDerivAt_inducedTotalVolume_aux hU ht hX hinj).congr_deriv ?_
  rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [inducedMeanCurvature_def]
  convert sum_inner_mvfderiv_normal_eq_neg_inner_immersionMeanCurvature
    ((hslice t ht).of_le (by simp)) (hV.of_le (by simp)) hnorm x

omit [FiniteDimensional ℝ F] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- A static immersion has zero first variation of induced total volume. -/
theorem hasDerivAt_inducedTotalVolume_const [IsManifold I 1 M] {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hinj : ∀ x : M, Function.Injective (mvfderiv I f x)) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ inducedTotalVolume I M f hf hinj) 0 t :=
  hasDerivAt_const t _

end CompactFirstVariation

end GaussFirstVariation

/-! ### 4. Mean Curvature Flow and Orthogonal-Perturbation Volume Dissipation -/

section MeanCurvatureFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Pythagorean velocity norm identity**: if `∂_t X_t(x) = α H_{X_t}(x) + N` with
`⟪H_{X_t}(x), N⟫ = 0`, then `‖∂_t X_t(x)‖^2 = α^2 ‖H_{X_t}(x)‖^2 + ‖N‖^2`. -/
theorem norm_sq_variationVelocity_of_smul_meanCurvature_add [IsManifold I ∞ M]
    {X : ℝ → M → F} {t : ℝ} (hf : ContMDiff I 𝓘(ℝ, F) ∞ (X t))
    (hinj : ∀ y : M, Function.Injective (mvfderiv I (X t) y)) {x : M} {α : ℝ} {N : F}
    (hflow : variationVelocity X t x = α • inducedMeanCurvature I (X t) hf hinj x + N)
    (horth : inner ℝ (inducedMeanCurvature I (X t) hf hinj x) N = 0) :
    ‖variationVelocity X t x‖ ^ 2 =
      α ^ 2 * ‖inducedMeanCurvature I (X t) hf hinj x‖ ^ 2 + ‖N‖ ^ 2 := by
  have hinner0 : inner ℝ (α • inducedMeanCurvature I (X t) hf hinj x) N = 0 := by
    rw [real_inner_smul_left, horth, mul_zero]
  rw [hflow, norm_add_sq_real, hinner0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- At a stationary point (`∂_t X_t(x) = 0`) of an orthogonally decomposed flow
`∂_t X_t(x) = α H_{X_t}(x) + N` with `α ≠ 0` and `⟪H_{X_t}(x), N⟫ = 0`, the immersion is minimal
at `x` (`H_{X_t}(x) = 0`) and `N = 0`. -/
theorem inducedMeanCurvature_eq_zero_of_variationVelocity_eq_zero [IsManifold I ∞ M]
    {X : ℝ → M → F} {t : ℝ} (hf : ContMDiff I 𝓘(ℝ, F) ∞ (X t))
    (hinj : ∀ y : M, Function.Injective (mvfderiv I (X t) y)) {x : M} {α : ℝ} {N : F} (hα : α ≠ 0)
    (hflow : variationVelocity X t x = α • inducedMeanCurvature I (X t) hf hinj x + N)
    (horth : inner ℝ (inducedMeanCurvature I (X t) hf hinj x) N = 0)
    (hstat : variationVelocity X t x = 0) :
    inducedMeanCurvature I (X t) hf hinj x = 0 ∧ N = 0 := by
  have hsq := norm_sq_variationVelocity_of_smul_meanCurvature_add hf hinj hflow horth
  rw [hstat, norm_zero, zero_pow two_ne_zero] at hsq
  have hH0 : α ^ 2 * ‖inducedMeanCurvature I (X t) hf hinj x‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖N‖, mul_nonneg (sq_nonneg α)
      (sq_nonneg ‖inducedMeanCurvature I (X t) hf hinj x‖)]
  have hN0 : ‖N‖ ^ 2 = 0 := by linarith
  exact ⟨norm_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hH0).resolve_left
    (pow_ne_zero 2 hα))), norm_eq_zero.mp (eq_zero_of_pow_eq_zero hN0)⟩

/-- A smooth one-parameter family of immersions `X : ℝ → M → F` on an open set `U : Set ℝ`
satisfies **mean curvature flow** if `∂_t X_t(x) = H_{X_t}(x)` for all `t ∈ U` and `x : M`. -/
def IsMeanCurvatureFlowOn [IsManifold I ∞ M] (X : ℝ → M → F) (U : Set ℝ) : Prop :=
  IsOpen U ∧
    ∃ (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
      (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)),
      ∀ τ (hτ : τ ∈ U) (x : M),
        variationVelocity X τ x = inducedMeanCurvature I (X τ)
          (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩)
          (hinj τ hτ) x

/-- Unfolding equivalence for `IsMeanCurvatureFlowOn`. -/
@[grind =]
theorem isMeanCurvatureFlowOn_iff [IsManifold I ∞ M] (X : ℝ → M → F) (U : Set ℝ) :
    IsMeanCurvatureFlowOn (I := I) X U ↔
      IsOpen U ∧
        ∃ (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
          (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)),
          ∀ τ (hτ : τ ∈ U) (x : M),
            variationVelocity X τ x = inducedMeanCurvature I (X τ)
              (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩)
              (hinj τ hτ) x := Iff.rfl

/-- Extract openness of the time domain `U` from `IsMeanCurvatureFlowOn`. -/
theorem IsMeanCurvatureFlowOn.isOpen [IsManifold I ∞ M] {X : ℝ → M → F} {U : Set ℝ}
    (h : IsMeanCurvatureFlowOn (I := I) X U) : IsOpen U := h.1

/-- Extract joint smoothness from `IsMeanCurvatureFlowOn`. -/
theorem IsMeanCurvatureFlowOn.smooth [IsManifold I ∞ M] {X : ℝ → M → F} {U : Set ℝ}
    (h : IsMeanCurvatureFlowOn (I := I) X U) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ) := h.2.choose

/-- Extract slicewise immersion injectivity from `IsMeanCurvatureFlowOn`. -/
theorem IsMeanCurvatureFlowOn.immersion [IsManifold I ∞ M] {X : ℝ → M → F} {U : Set ℝ}
    (h : IsMeanCurvatureFlowOn (I := I) X U) :
    ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x) := h.2.choose_spec.choose

/-- Extract the mean curvature flow PDE `∂_t X_t = H_{X_t}` from `IsMeanCurvatureFlowOn`. -/
theorem IsMeanCurvatureFlowOn.flow [IsManifold I ∞ M] {X : ℝ → M → F} {U : Set ℝ}
    (h : IsMeanCurvatureFlowOn (I := I) X U) :
    ∀ τ (hτ : τ ∈ U) (x : M),
      variationVelocity X τ x = inducedMeanCurvature I (X τ)
        (h.smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩)
        (h.immersion τ hτ) x := h.2.choose_spec.choose_spec

/-- **Stationarity under mean curvature flow**: a point `x` is stationary (`∂_t X_t(x) = 0`) if
and only if the immersion is minimal at `x` (`H_{X_t}(x) = 0`). -/
theorem IsMeanCurvatureFlowOn.variationVelocity_eq_zero_iff [IsManifold I ∞ M]
    {X : ℝ → M → F} {U : Set ℝ} (hflow : IsMeanCurvatureFlowOn (I := I) X U)
    {t : ℝ} (ht : t ∈ U) (x : M) :
    let hslice : ContMDiff I 𝓘(ℝ, F) ∞ (X t) :=
      hflow.smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩
    variationVelocity X t x = 0 ↔
      inducedMeanCurvature I (X t) hslice (hflow.immersion t ht) x = 0 := by
  rw [hflow.flow t ht x]

section CompactFlow

variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

private theorem integral_norm_sq_inducedMeanCurvature_pos {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (hinj : ∀ x : M, Function.Injective (mvfderiv I f x))
    (hH : ∃ x₀ : M, inducedMeanCurvature I f hf hinj x₀ ≠ 0) :
    0 < ∫ x, ‖inducedMeanCurvature I f hf hinj x‖ ^ 2 ∂inducedVolume I M f hf hinj := by
  let _ := inducedRB (I := I) f hf hinj; let _ := inducedCRB (I := I) f hf hinj
  obtain ⟨x₀, hx₀⟩ := hH
  have hint : (∫ x, ‖inducedMeanCurvature I f hf hinj x‖ ^ 2 ∂inducedVolume I M f hf hinj) =
      ∫ x, ‖NormedSpace.fromTangentSpace (f x) (immersionMeanCurvature I 𝓘(ℝ, F) f x)‖ ^ 2
        ∂inducedVolume I M f hf hinj :=
    integral_congr_ae <| Eventually.of_forall fun x ↦ by dsimp only; rw [inducedMeanCurvature_def]
  rw [hint]
  exact integral_norm_sq_immersionMeanCurvature_pos hf hinj
    ⟨x₀, fun h0 ↦ hx₀ (by rw [inducedMeanCurvature_def]; simp [h0])⟩

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private theorem norm_sq_inducedMeanCurvature_eq_geodesic_second_deriv
    (hdim : Module.finrank ℝ E = 1) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x : M, Function.Injective (mvfderiv I f x))
    (v : ∀ x : M, TangentSpace I x) (hv : ∀ x : M, ‖mvfderiv I f x (v x)‖ = 1) (x : M) :
    let _ := inducedRB (I := I) f hf hinj; let _ := inducedCRB (I := I) f hf hinj
    ‖inducedMeanCurvature I f hf hinj x‖ ^ 2 =
      ‖deriv (deriv (f ∘ maximalGeodesic I M x (v x))) 0‖ ^ 2 := by
  intro _ _; let γ := maximalGeodesic I M x (v x)
  have hs_nhds : geodesicInterval I M x (v x) ∈ 𝓝 (0 : ℝ) :=
    isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval
  have hγ_geo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x (v x)
  have hspeed : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv (f ∘ γ) s‖ = 1 := by
    filter_upwards [hs_nhds] with s hs
    have hvel_symm : mvfderiv I f (γ s) (curveVelocity I γ s) = deriv (f ∘ γ) s := by
      have hmc := mfderiv_comp_apply s ((hf (γ s)).mdifferentiableAt (by simp))
        ((hγ_geo.isGeodesicCurveOn.contMDiffOn.contMDiffAt
          (isOpen_geodesicInterval.mem_nhds hs)).mdifferentiableAt (by norm_num)) (1 : ℝ)
      rw [mfderiv_eq_fderiv] at hmc
      change NormedSpace.fromTangentSpace (f (γ s))
        (mfderiv I 𝓘(ℝ, F) f (γ s) (curveVelocity I γ s)) = _
      rw [curveVelocity_apply, ← hmc]; rfl
    rw [← hvel_symm]
    have hnorm_f : ‖mvfderiv I f (γ s) (curveVelocity I γ s)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact (TauCeti.inducedRiemannianMetric_inner (n := ∞) f hf hinj
        (γ s) (curveVelocity I γ s) (curveVelocity I γ s)).symm.trans
        ((inner_curveVelocity_maximalGeodesic_self (I := I) hs).trans
          ((TauCeti.inducedRiemannianMetric_inner (n := ∞) f hf hinj x (v x) (v x)).trans
            (by rw [real_inner_self_eq_norm_sq, hv x, one_pow])))
    nlinarith [norm_nonneg (mvfderiv I f (γ s) (curveVelocity I γ s))]
  have hsq := norm_sq_immersionMeanCurvature_eq_second_deriv_sq_of_finrank_eq_one hdim
    (hf.of_le (by simp))
    (fun y a b ↦ TauCeti.inducedRiemannianMetric_inner (n := ∞) f hf hinj y a b)
    (hγ_geo.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs_nhds) (maximalGeodesic_zero x (v x)) hspeed
  rw [inducedMeanCurvature_def, ← hsq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  rfl

/-- **Volume dissipation for flows `∂_t X_t = α H_{X_t} + N_⊥` with `⟪H_{X_t}, N_⊥⟫ = 0`**:
any velocity perturbation orthogonal to the mean curvature vector drops out of the first variation
formula, yielding `d/dt Vol(M, g_t) = -α ∫_M ‖H_{X_t}‖^2 dV_{g_t}`. -/
theorem hasDerivAt_inducedTotalVolume_of_smul_meanCurvature_add
    {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)] (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) (α : ℝ) (N : M → F)
    (hflow : ∀ x : M, variationVelocity X t x = α • inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x + N x)
    (horth : ∀ x : M, inner ℝ (inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x) (N x) = 0) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hinj τ hτ) else 0)
      (-α * ∫ x, ‖inducedMeanCurvature I (X t) (hslice t ht) (hinj t ht) x‖ ^ 2
        ∂inducedVolume I M (X t) (hslice t ht) (hinj t ht)) t := by
  intro hslice
  refine (hasDerivAt_inducedTotalVolume hU ht hX hinj).congr_deriv ?_
  have hpt : ∀ x : M, inner ℝ (inducedMeanCurvature I (X t) (hslice t ht) (hinj t ht) x)
      (variationVelocity X t x) =
      α * ‖inducedMeanCurvature I (X t) (hslice t ht) (hinj t ht) x‖ ^ 2 := fun x ↦ by
    rw [hflow x, inner_add_right, real_inner_smul_right, horth x, add_zero,
      real_inner_self_eq_norm_sq]
  simp_rw [hpt, integral_const_mul]; ring

/-- **Monotone volume decrease for flows `∂_t X_t = α H_{X_t} + N_⊥` (`α ≥ 0`, `⟪H, N_⊥⟫ = 0`)**:
induced total volume is antitone on any closed interval `[t₁, t₂] ⊆ U`. -/
theorem inducedTotalVolume_antitone_of_smul_meanCurvature_add
    {X : ℝ → M → F} {U : Set ℝ} (hU : IsOpen U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x))
    {α : ℝ} (hα : 0 ≤ α) (N : ℝ → M → F)
    (hflow : ∀ τ (hτ : τ ∈ U) (x : M), variationVelocity X τ x = α • inducedMeanCurvature I (X τ)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩)
      (hinj τ hτ) x + N τ x)
    (horth : ∀ τ (hτ : τ ∈ U) (x : M), inner ℝ (inducedMeanCurvature I (X τ)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩)
      (hinj τ hτ) x) (N τ x) = 0)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hsub : Set.Icc t₁ t₂ ⊆ U) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    inducedTotalVolume I M (X t₂) (hslice t₂ (hsub (Set.right_mem_Icc.mpr ht₁₂)))
        (hinj t₂ (hsub (Set.right_mem_Icc.mpr ht₁₂))) ≤
      inducedTotalVolume I M (X t₁) (hslice t₁ (hsub (Set.left_mem_Icc.mpr ht₁₂)))
        (hinj t₁ (hsub (Set.left_mem_Icc.mpr ht₁₂))) := by
  intro hslice; classical
  let φ : ℝ → ℝ := fun τ ↦
    if hτ : τ ∈ U then inducedTotalVolume I M (X τ) (hslice τ hτ) (hinj τ hτ) else 0
  let φ' : ℝ → ℝ := fun τ ↦ if hτ : τ ∈ U then -α * ∫ x,
    ‖inducedMeanCurvature I (X τ) (hslice τ hτ) (hinj τ hτ) x‖ ^ 2
      ∂inducedVolume I M (X τ) (hslice τ hτ) (hinj τ hτ) else 0
  have hderiv : ∀ τ ∈ Set.Icc t₁ t₂, HasDerivAt φ (φ' τ) τ := fun τ hτ ↦ by
    simpa only [φ', dite_eq_left (hsub hτ)] using
      hasDerivAt_inducedTotalVolume_of_smul_meanCurvature_add hU (hsub hτ) hX hinj α (N τ)
        (hflow τ (hsub hτ)) (horth τ (hsub hτ))
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
    (fun τ hτ ↦ (hderiv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).hasDerivWithinAt) fun τ hτ ↦ by
      simp only [φ', dite_eq_left (hsub (interior_subset hτ))]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα)
        (integral_nonneg fun _ ↦ sq_nonneg _)
  simpa only [φ, dite_eq_left (hsub (Set.left_mem_Icc.mpr ht₁₂)), dite_eq_left
    (hsub (Set.right_mem_Icc.mpr ht₁₂))] using hanti (Set.left_mem_Icc.mpr ht₁₂)
      (Set.right_mem_Icc.mpr ht₁₂) ht₁₂

/-- **Strict volume decrease (`α > 0`)**: if `∂_t X_t = α H_{X_t} + N_⊥` with `α > 0`,
`⟪H_{X_t}, N_⊥⟫ = 0`, and `H_{X_t}(x₀) ≠ 0` at some `x₀ ∈ M`, then `d/dt Vol(M, g_t) < 0`. -/
theorem deriv_inducedTotalVolume_neg_of_smul_meanCurvature_add
    {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)] (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x))
    {α : ℝ} (hα : 0 < α) (N : M → F)
    (hflow : ∀ x : M, variationVelocity X t x = α • inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x + N x)
    (horth : ∀ x : M, inner ℝ (inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x) (N x) = 0)
    (hH : ∃ x₀ : M, inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x₀ ≠ 0) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    deriv (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hinj τ hτ) else 0) t < 0 := by
  intro hslice
  rw [(hasDerivAt_inducedTotalVolume_of_smul_meanCurvature_add hU ht hX hinj α N hflow horth).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hα)
    (integral_norm_sq_inducedMeanCurvature_pos (hslice t ht) (hinj t ht) hH)

/-- **Strict volume increase (`α < 0`)**: if `∂_t X_t = α H_{X_t} + N_⊥` with `α < 0`,
`⟪H_{X_t}, N_⊥⟫ = 0`, and `H_{X_t}(x₀) ≠ 0` at some `x₀ ∈ M`, then `d/dt Vol(M, g_t) > 0`. -/
theorem deriv_inducedTotalVolume_pos_of_smul_meanCurvature_add
    {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)] (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x))
    {α : ℝ} (hα : α < 0) (N : M → F)
    (hflow : ∀ x : M, variationVelocity X t x = α • inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x + N x)
    (horth : ∀ x : M, inner ℝ (inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x) (N x) = 0)
    (hH : ∃ x₀ : M, inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x₀ ≠ 0) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    0 < deriv (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hinj τ hτ) else 0) t := by
  intro hslice
  rw [(hasDerivAt_inducedTotalVolume_of_smul_meanCurvature_add hU ht hX hinj α N hflow horth).deriv]
  exact mul_pos (neg_pos.mpr hα)
    (integral_norm_sq_inducedMeanCurvature_pos (hslice t ht) (hinj t ht) hH)

/-- **1D curve length evolution under `∂_t X_t = α H_{X_t} + N_⊥` (`⟪H, N_⊥⟫ = 0`)**:
when `finrank ℝ E = 1` and `v : ∀ x : M, TangentSpace I x` is a unit tangent vector field for the
induced metric (`∀ x, ‖d(X_t)_x(v x)‖ = 1`), the curve length `L(t)` has derivative
`-α ∫_M ‖(X_t ∘ maximalGeodesic x (v x))''(0)‖^2 ds`. -/
theorem hasDerivAt_curveLength_of_smul_meanCurvature_add
    (hdim : Module.finrank ℝ E = 1) {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)]
    (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (hX : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, F) ∞ (Function.uncurry X) (U ×ˢ Set.univ))
    (hinj : ∀ τ ∈ U, ∀ x : M, Function.Injective (mvfderiv I (X τ) x)) (α : ℝ) (N : M → F)
    (hflow : ∀ x : M, variationVelocity X t x = α • inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x + N x)
    (horth : ∀ x : M, inner ℝ (inducedMeanCurvature I (X t)
      (hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hinj t ht) x) (N x) = 0)
    (v : ∀ x : M, TangentSpace I x) (hv : ∀ x : M, ‖mvfderiv I (X t) x (v x)‖ = 1) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hX.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(TauCeti.inducedRiemannianMetric (n := ∞) (X t)
        (hslice t ht) (hinj t ht)).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X t) _ _)
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hinj τ hτ) else 0)
      (-α * ∫ x, ‖deriv (deriv (X t ∘ maximalGeodesic I M x (v x))) 0‖ ^ 2
        ∂inducedVolume I M (X t) (hslice t ht) (hinj t ht)) t := by
  intro hslice _ _
  have hk_eq : ∀ x : M, ‖inducedMeanCurvature I (X t) (hslice t ht) (hinj t ht) x‖ ^ 2 =
      ‖deriv (deriv (X t ∘ maximalGeodesic I M x (v x))) 0‖ ^ 2 :=
    norm_sq_inducedMeanCurvature_eq_geodesic_second_deriv hdim (hslice t ht) (hinj t ht) v hv
  simpa only [hk_eq] using
    hasDerivAt_inducedTotalVolume_of_smul_meanCurvature_add hU ht hX hinj α N hflow horth

/-- **Volume dissipation under mean curvature flow**:
`d/dt Vol(M, g_t) = -∫_M ‖H_{X_t}‖^2 dV_{g_t}`. -/
theorem IsMeanCurvatureFlowOn.hasDerivAt_inducedTotalVolume
    {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)]
    (hflow : IsMeanCurvatureFlowOn (I := I) X U) {t : ℝ} (ht : t ∈ U) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hflow.smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hflow.immersion τ hτ) else 0)
      (-∫ x, ‖inducedMeanCurvature I (X t) (hslice t ht) (hflow.immersion t ht) x‖ ^ 2
        ∂inducedVolume I M (X t) (hslice t ht) (hflow.immersion t ht)) t := by
  intro hslice
  simpa only [neg_one_mul] using hasDerivAt_inducedTotalVolume_of_smul_meanCurvature_add
    hflow.isOpen ht hflow.smooth hflow.immersion 1 0 (fun x ↦ by simpa using hflow.flow t ht x)
    (fun _ ↦ inner_zero_right _)

/-- **Monotone volume decrease under mean curvature flow**: `Vol(M, g_{t₂}) ≤ Vol(M, g_{t₁})` on
any closed interval `[t₁, t₂] ⊆ U`. -/
theorem IsMeanCurvatureFlowOn.inducedTotalVolume_antitone
    {X : ℝ → M → F} {U : Set ℝ} (hflow : IsMeanCurvatureFlowOn (I := I) X U)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (hsub : Set.Icc t₁ t₂ ⊆ U) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hflow.smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    inducedTotalVolume I M (X t₂) (hslice t₂ (hsub (Set.right_mem_Icc.mpr ht₁₂)))
        (hflow.immersion t₂ (hsub (Set.right_mem_Icc.mpr ht₁₂))) ≤
      inducedTotalVolume I M (X t₁) (hslice t₁ (hsub (Set.left_mem_Icc.mpr ht₁₂)))
        (hflow.immersion t₁ (hsub (Set.left_mem_Icc.mpr ht₁₂))) :=
  inducedTotalVolume_antitone_of_smul_meanCurvature_add hflow.isOpen hflow.smooth hflow.immersion
    zero_le_one (fun _ _ ↦ 0)
    (fun τ hτ x ↦ by simpa using hflow.flow τ hτ x) (fun _ _ _ ↦ inner_zero_right _) ht₁₂ hsub

/-- **Strict volume decrease under mean curvature flow**: if `H_{X_t}(x₀) ≠ 0` at some `x₀ ∈ M`,
then `d/dt Vol(M, g_t) < 0`. -/
theorem IsMeanCurvatureFlowOn.deriv_inducedTotalVolume_neg
    {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)]
    (hflow : IsMeanCurvatureFlowOn (I := I) X U) {t : ℝ} (ht : t ∈ U)
    (hH : ∃ x₀ : M, inducedMeanCurvature I (X t)
      (hflow.smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ht, trivial⟩)
      (hflow.immersion t ht) x₀ ≠ 0) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hflow.smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    deriv (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hflow.immersion τ hτ) else 0) t < 0 :=
  deriv_inducedTotalVolume_neg_of_smul_meanCurvature_add hflow.isOpen ht hflow.smooth
    hflow.immersion zero_lt_one 0 (fun x ↦ by simpa using hflow.flow t ht x)
    (fun _ ↦ inner_zero_right _) hH

/-- **1D curve shortening flow**: when `finrank ℝ E = 1` and `v : ∀ x : M, TangentSpace I x` is a
unit tangent vector field for the induced metric (`∀ x, ‖d(X_t)_x(v x)‖ = 1`), the curve length
`L(t)` has derivative `-∫_M ‖(X_t ∘ maximalGeodesic x (v x))''(0)‖^2 ds`. -/
theorem IsMeanCurvatureFlowOn.hasDerivAt_curveLength
    (hdim : Module.finrank ℝ E = 1) {X : ℝ → M → F} {U : Set ℝ} [DecidablePred (· ∈ U)]
    (hflow : IsMeanCurvatureFlowOn (I := I) X U) {t : ℝ} (ht : t ∈ U)
    (v : ∀ x : M, TangentSpace I x) (hv : ∀ x : M, ‖mvfderiv I (X t) x (v x)‖ = 1) :
    let hslice : ∀ τ ∈ U, ContMDiff I 𝓘(ℝ, F) ∞ (X τ) := fun _ hτ ↦
      hflow.smooth.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hτ, trivial⟩
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(TauCeti.inducedRiemannianMetric (n := ∞) (X t)
        (hslice t ht) (hflow.immersion t ht)).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.inducedRiemannianMetric (n := ∞) (X t) _ _)
    HasDerivAt (fun τ ↦ if hτ : τ ∈ U then inducedTotalVolume I M (X τ)
      (hslice τ hτ) (hflow.immersion τ hτ) else 0)
      (-∫ x, ‖deriv (deriv (X t ∘ maximalGeodesic I M x (v x))) 0‖ ^ 2
        ∂inducedVolume I M (X t) (hslice t ht) (hflow.immersion t ht)) t := by
  intro hslice _ _
  simpa only [neg_one_mul] using hasDerivAt_curveLength_of_smul_meanCurvature_add
    hdim hflow.isOpen ht hflow.smooth hflow.immersion 1 0
    (fun x ↦ by simpa using hflow.flow t ht x) (fun _ ↦ inner_zero_right _) v hv

end CompactFlow

private theorem inducedMeanCurvature_eq_zero_of_surjective [IsManifold I ∞ M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ y, Function.Injective (mvfderiv I f y)) {x : M}
    (hsurj : Function.Surjective (mfderiv I 𝓘(ℝ, F) f x)) :
    inducedMeanCurvature I f hf hinj x = 0 := by
  let _ := inducedRB (I := I) f hf hinj; let _ := inducedCRB (I := I) f hf hinj
  rw [inducedMeanCurvature_def]; obtain ⟨u, hu⟩ := hsurj (immersionMeanCurvature I 𝓘(ℝ, F) f x)
  have h0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
    ((Submodule.mem_orthogonal _ _).mp
      (immersionMeanCurvature_mem_orthogonal I 𝓘(ℝ, F) f x) _ ⟨u, hu⟩)
  exact (congrArg (NormedSpace.fromTangentSpace (f x)) h0).trans (map_zero _)

end MeanCurvatureFlow

example : IsMeanCurvatureFlowOn (I := 𝓘(ℝ)) (fun _ ↦ (id : ℝ → ℝ)) Set.univ :=
  ⟨isOpen_univ, (contMDiff_snd (M := ℝ) (N := ℝ)).contMDiffOn,
    fun _ _ _ _ _ h ↦ by simpa [mvfderiv_apply_eq_mfderiv_apply] using h, fun _ _ _ ↦ by
      rw [variationVelocity_const]
      exact (inducedMeanCurvature_eq_zero_of_surjective _ _ fun v ↦
        ⟨v, by simp [mfderiv_id]⟩).symm⟩
end PaperLib.Geometry.Riemannian.SubmanifoldVariation
