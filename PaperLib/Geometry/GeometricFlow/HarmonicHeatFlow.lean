module

public import PaperLib.Geometry.GeometricFlow.HarmonicMaps
public import PaperLib.Geometry.GeometricFlow.MinimalCMCSubmanifolds
public import PaperLib.Geometry.GeometricFlow.RicciFlowSolitons
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.FugledeIshihara
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import PaperLib.Geometry.Riemannian.SelfShrinker
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Integral
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity

/-!
# Harmonic Map Heat Flow, Bochner Rigidity, and Takahashi Sphere Maps

We develop the Eells–Sampson harmonic map heat flow `CurvatureFlows.IsHarmonicMapHeatFlowOn`
together with compact Bochner–Eells–Sampson rigidity, Takahashi's tension-field characterization
of spherical maps, scalar parabolic maximum principles and $L^2$ dissipation, bridges to
Ricci–harmonic flow, harmonic morphisms, pseudoholomorphic maps, biharmonic maps, and mean
curvature flow, and non-degenerate positive and negative witnesses. All results are proved under
standard Lean axioms.

## Main declarations

- **Bochner rigidity and Takahashi sphere maps**:
  `CurvatureFlows.integral_sum_hessian_sq_add_ricci_eq_integral_laplaceBeltrami_sq`,
  `CurvatureFlows.integral_sum_hessian_sq_add_ricci_eq_zero_of_isHarmonicMap`,
  `CurvatureFlows.mgradient_eq_zero_of_ricci_nonneg_of_laplaceBeltrami_eq_zero`,
  `CurvatureFlows.isHarmonicMap_const_of_ricci_nonneg_of_pos`,
  `CurvatureFlows.tensionField_toRadiusSphere_eq`,
  `CurvatureFlows.isHarmonicMap_toRadiusSphere_iff`,
  `CurvatureFlows.isHarmonicMap_toRadiusSphere_iff_laplaceBeltrami`.
- **Harmonic map heat flow and energy monotonicity**:
  `CurvatureFlows.IsHarmonicMapHeatFlowOn`, `CurvatureFlows.isHarmonicMapHeatFlowOn_iff`,
  `CurvatureFlows.isHarmonicMapHeatFlowOn_const_time_iff`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.hasDerivAt_harmonicEnergy`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.antitoneOn_harmonicEnergy`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.harmonicEnergy_sub_eq_integral_tensionField`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.isHarmonicMap_of_harmonicEnergy_eq`.
- **Scalar heat flow reduction, maximum principle, and $L^2$ dissipation**:
  `CurvatureFlows.isHarmonicMapHeatFlowOn_scalar_iff`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.scalar_le_sSup`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.scalar_sInf_le`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.scalar_abs_le_sSup`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.hasDerivAt_l2NormSq`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.antitoneOn_l2NormSq`.
- **Flow, morphism, Kähler, biharmonic, and MCF bridges**:
  `CurvatureFlows.isRicciHarmonicFlowOn_const_ricciFlat_iff`,
  `CurvatureFlows.IsHarmonicMorphism.isHarmonicMapHeatFlowOn_const_time`,
  `CurvatureFlows.IsPseudoholomorphic.isHarmonicMapHeatFlowOn_const_time`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.isBiharmonicMap_of_const_time`,
  `CurvatureFlows.IsHarmonicMapHeatFlowOn.curveVelocity_eq_immersionMeanCurvature`.
- **Non-degenerate positive and negative witnesses**:
  `CurvatureFlows.laplaceBeltrami_inner_coe_sphere`,
  `CurvatureFlows.isHarmonicMapHeatFlowOn_sphere_eigenmode`,
  `CurvatureFlows.harmonicEnergy_sphere_eigenmode_strictAnti`,
  `CurvatureFlows.isHarmonicMapHeatFlowOn_id_const_time`,
  `CurvatureFlows.not_isHarmonicMapHeatFlowOn_sq_const_time`.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Set TauCeti TauCeti.Manifold
open PaperLib.Geometry.MinimalSurface
open PaperLib.Geometry.Riemannian
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace PaperLib.CurvatureFlows

/-! ### 1. Bochner–Eells–Sampson Identities, Compact Rigidity, and Takahashi Sphere Maps -/

section BochnerAndTakahashi

variable
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- **Integrated Bochner identity on a closed manifold.** For any smooth scalar function `f` on a
compact boundaryless Riemannian manifold `M` and any pointwise orthonormal frame `b`,
`∫_M (|Hess f|² + Ric(∇f, ∇f)) dV = ∫_M (Δ f)² dV`. -/
theorem integral_sum_hessian_sq_add_ricci_eq_integral_laplaceBeltrami_sq
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∫ x, ((∑ i, ∑ j, hessian I f x (b x i) (b x j) ^ 2) +
      (leviCivitaConnection I M).ricciTensor x (mgradient I f x) (mgradient I f x))
        ∂riemannianVolume I M =
      ∫ x, laplaceBeltrami I f x ^ 2 ∂riemannianVolume I M :=
  TauCeti.Manifold.integral_sum_hessian_sq_add_ricci hf (HasCompactSupport.of_compactSpace f) b

/-- **Bochner vanishing identity for closed harmonic functions.** If `f : M → ℝ` is smooth and
harmonic (`IsHarmonicMap I 𝓘(ℝ) f`) on a compact boundaryless Riemannian manifold `M`, then
`∫_M (|Hess f|² + Ric(∇f, ∇f)) dV = 0`. -/
theorem integral_sum_hessian_sq_add_ricci_eq_zero_of_isHarmonicMap
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hharm : IsHarmonicMap I 𝓘(ℝ) f)
    (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∫ x, ((∑ i, ∑ j, hessian I f x (b x i) (b x j) ^ 2) +
      (leviCivitaConnection I M).ricciTensor x (mgradient I f x) (mgradient I f x))
        ∂riemannianVolume I M = 0 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [integral_sum_hessian_sq_add_ricci_eq_integral_laplaceBeltrami_sq hf b]
  have hlap : ∀ x : M, laplaceBeltrami I f x = 0 := (isHarmonicMap_scalar_iff.mp hharm).2
  simp only [hlap, zero_pow two_ne_zero, integral_zero]

private lemma sum_hessian_sq_add_ricci_eq_zero_of_ricci_nonneg_of_laplaceBeltrami_eq_zero
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hlap : ∀ x : M, laplaceBeltrami I f x = 0)
    (hric : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) (x : M) :
    (∑ i, ∑ j, hessian I f x (b x i) (b x j) ^ 2) +
      (leviCivitaConnection I M).ricciTensor x (mgradient I f x) (mgradient I f x) = 0 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let g : M → ℝ := fun y ↦
    (∑ i, ∑ j, hessian I f y (b y i) (b y j) ^ 2) +
      (leviCivitaConnection I M).ricciTensor y (mgradient I f y) (mgradient I f y)
  have hg_nonneg : ∀ y : M, 0 ≤ g y := fun y ↦
    add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      (hric y (mgradient I f y))
  have hN : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I f y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_mgradient (n := ∞) hf hf
  have hL : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I f) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hf
  have hg_eq : g = fun y ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun z ↦ ‖mgradient I f z‖ ^ 2) y -
      mvfderiv I (laplaceBeltrami I f) y (mgradient I f y) := by
    funext y
    have hb := laplaceBeltrami_norm_sq_mgradient hf y (b y)
    dsimp only [g]
    linarith
  have hg_cont : Continuous g := by
    rw [hg_eq]
    have h1 : Continuous (fun y ↦ (1 / 2 : ℝ) *
        laplaceBeltrami I (fun z ↦ ‖mgradient I f z‖ ^ 2) y) :=
      continuous_const.mul (contMDiff_laplaceBeltrami (n := 0) (m := ∞) (k := ∞)
        (by simp) (by simp) (hN.of_le (by simp))).continuous
    have h2 : Continuous (fun y ↦ mvfderiv I (laplaceBeltrami I f) y (mgradient I f y)) := by
      simpa only [← inner_mgradient] using (contMDiff_inner_mgradient (n := ∞) hL hf).continuous
    exact h1.sub h2
  have hg_int : Integrable g (riemannianVolume I M) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hg_zero : ∫ y, g y ∂riemannianVolume I M = 0 := by
    rw [integral_sum_hessian_sq_add_ricci_eq_integral_laplaceBeltrami_sq hf b]
    simp only [hlap, zero_pow two_ne_zero, integral_zero]
  by_contra hne
  have hlin := TauCeti.lintegral_riemannianVolume_pos (I := I) hg_cont
    ⟨x, lt_of_le_of_ne (hg_nonneg x) (Ne.symm hne)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg),
    hg_zero, ENNReal.ofReal_zero] at hlin
  exact lt_irrefl _ hlin

/-- **Bochner rigidity for harmonic functions under nonnegative Ricci curvature.** On a compact
boundaryless smooth Riemannian manifold with `Ric ≥ 0` everywhere, every smooth solution of
`Δ f = 0` has identically vanishing Hessian, and its gradient vanishes at every point `x₀` where
the Ricci tensor is strictly positive definite. -/
theorem mgradient_eq_zero_of_ricci_nonneg_of_laplaceBeltrami_eq_zero
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hlap : ∀ x : M, laplaceBeltrami I f x = 0)
    (hric : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {x₀ : M} (hpos : ∀ v : TangentSpace I x₀, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x₀ v v) :
    hessian I f = 0 ∧ mgradient I f x₀ = 0 := by
  let b : ∀ x : M, OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    fun x ↦ stdOrthonormalBasis ℝ (TangentSpace I x)
  have hpt : ∀ x : M,
      (∑ i, ∑ j, hessian I f x (b x i) (b x j) ^ 2) +
        (leviCivitaConnection I M).ricciTensor x (mgradient I f x) (mgradient I f x) = 0 :=
    fun x ↦ sum_hessian_sq_add_ricci_eq_zero_of_ricci_nonneg_of_laplaceBeltrami_eq_zero
      hf hlap hric b x
  constructor
  · funext x
    have hsum0 : ∑ i, ∑ j, hessian I f x (b x i) (b x j) ^ 2 = 0 :=
      le_antisymm (by linarith [hpt x, hric x (mgradient I f x)])
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    have hij : ∀ i j, hessian I f x (b x i) (b x j) = 0 := fun i j ↦ by
      have hi : ∑ j', hessian I f x (b x i) (b x j') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      have hj : hessian I f x (b x i) (b x j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    ext u v
    let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (hessian I f x)
        (hessian_add_left I f x) (hessian_smul_left I f x)
        (hessian_add_right I f x) (hessian_smul_right I f x)
    change B u v = 0
    rw [← (b x).sum_repr' u, ← (b x).sum_repr' v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp [B, hij]
  · have hric0 :
        (leviCivitaConnection I M).ricciTensor x₀ (mgradient I f x₀) (mgradient I f x₀) = 0 :=
      le_antisymm
        (by
          have hnn : 0 ≤ ∑ i, ∑ j, hessian I f x₀ (b x₀ i) (b x₀ j) ^ 2 :=
            Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
          linarith [hpt x₀])
        (hric x₀ (mgradient I f x₀))
    by_contra hne
    exact (hpos (mgradient I f x₀) hne).ne' hric0

/-- **Compact scalar harmonic constancy via Green's identity and Dirichlet energy.** Every `C²`
harmonic scalar function on a compact connected boundaryless smooth Riemannian manifold has zero
Dirichlet energy and is constant. -/
theorem isHarmonicMap_scalar_const_of_compact
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hharm : IsHarmonicMap I 𝓘(ℝ) f) :
    ∀ x y : M, f x = f y := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := 1) (by simp)
  intro x y
  have : Nonempty M := ⟨x⟩
  obtain ⟨hf2, hlap⟩ := isHarmonicMap_scalar_iff.mp hharm
  have hgreen := integral_mul_laplaceBeltrami (hf2.of_le (by norm_num))
    (HasCompactSupport.of_compactSpace f) hf2
  simp only [hlap, mul_zero, integral_zero] at hgreen
  have hnorm0 : ∫ z, ‖mgradient I f z‖ ^ 2 ∂riemannianVolume I M = 0 := by
    have := hgreen.symm
    simp only [real_inner_self_eq_norm_sq, neg_eq_zero] at this
    exact this
  have hE0 : harmonicEnergy I 𝓘(ℝ) f = 0 := by
    rw [harmonicEnergy_def]
    simp only [harmonicEnergyDensity_scalar_eq, integral_const_mul, hnorm0, mul_zero]
  obtain ⟨c, hc⟩ := (harmonicEnergy_eq_zero_iff_const (hf2.of_le (by norm_num))).mp hE0
  rw [hc x, hc y]

/-- **Bochner–Eells–Sampson rigidity theorem for closed manifolds with `Ric ≥ 0` and a point of
strictly positive Ricci curvature.** Any smooth scalar harmonic map `f : M → ℝ` on a compact
connected boundaryless Riemannian manifold with `Ric ≥ 0` everywhere and `Ric_{x₀} > 0` satisfies
`Hess f = 0`, `∇ f(x₀) = 0`, and is globally constant. -/
theorem isHarmonicMap_const_of_ricci_nonneg_of_pos
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hharm : IsHarmonicMap I 𝓘(ℝ) f)
    (hric : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {x₀ : M} (hpos : ∀ v : TangentSpace I x₀, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x₀ v v) :
    hessian I f = 0 ∧ mgradient I f x₀ = 0 ∧ ∀ x y : M, f x = f y := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hlap : ∀ x : M, laplaceBeltrami I f x = 0 := (isHarmonicMap_scalar_iff.mp hharm).2
  obtain ⟨hhess, hgrad⟩ :=
    mgradient_eq_zero_of_ricci_nonneg_of_laplaceBeltrami_eq_zero hf hlap hric hpos
  exact ⟨hhess, hgrad, isHarmonicMap_scalar_const_of_compact hharm⟩

section TakahashiBridge

variable
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ F] in
private lemma inner_mvfderiv_radiusSphereIncl {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {R : ℝ} (hR : 0 < R)
    (q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR))
    (v w : TangentSpace (𝓡 d) q) :
    inner ℝ
        (mvfderiv (𝓡 d)
          (fun z : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
            R • (z.ofWithMetric : F)) q v)
        (mvfderiv (𝓡 d)
          (fun z : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
            R • (z.ofWithMetric : F)) q w) =
      inner ℝ v w := by
  rw [WithMetric.inner_def,
    sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul (E := F) (n := d) hR q.ofWithMetric,
    ← WithMetric.mvfderiv_comp_ofWithMetric_apply
      (u := fun u : Metric.sphere (0 : F) 1 ↦ R • (u : F)),
    ← WithMetric.mvfderiv_comp_ofWithMetric_apply
      (u := fun u : Metric.sphere (0 : F) 1 ↦ R • (u : F))]
  rfl

/-- **Takahashi tension-field decomposition for isometric immersions into a sphere.**
For a smooth isometric immersion `x : M → F` landing on the sphere of radius `R > 0`,
the Euclidean tension field decomposes as the pushforward of the spherical tension field minus
`(dim M / R²) • x`. -/
theorem tensionField_toRadiusSphere_eq {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {x : M → F} {R : ℝ} (hR : 0 < R) (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x)
    (hnorm : ∀ p : M, ‖x p‖ = R) (p : M) :
    NormedSpace.fromTangentSpace (x p) (tensionField I 𝓘(ℝ, F) x p) =
      mvfderiv (𝓡 d)
          (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
            R • (q.ofWithMetric : F))
          (toRadiusSphere (d := d) x hR hnorm p)
          (tensionField I (𝓡 d) (toRadiusSphere (d := d) x hR hnorm) p) -
        ((Module.finrank ℝ E : ℝ) / R ^ 2) • x p := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hiso : IsIsometricImmersion I (𝓡 d) 2 (toRadiusSphere (d := d) x hR hnorm) :=
    (isIsometricImmersion_toRadiusSphere (d := d) hR hx hnorm).of_le (by simp)
  rw [fromTangentSpace_tensionField_eq_manifoldMeanCurvature,
    manifoldMeanCurvature_eq_sphere_sub (d := d) hR hx hnorm p,
    immersionMeanCurvature_eq_tensionField (I_N := I) (I_M := 𝓡 d) hiso p]

/-- **Takahashi's harmonicity criterion for spherical isometric immersions.**
A smooth isometric immersion `x : M → F` into the sphere of radius `R > 0` defines a harmonic
map `toRadiusSphere` into `S^d(R)` if and only if its Euclidean tension field satisfies
`τ(x) = -(dim M / R²) • x` (equivalently, `x` is a minimal immersion into `S^d(R)`). -/
theorem isHarmonicMap_toRadiusSphere_iff {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {x : M → F} {R : ℝ} (hR : 0 < R) (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x)
    (hnorm : ∀ p : M, ‖x p‖ = R) :
    IsHarmonicMap I (𝓡 d) (toRadiusSphere (d := d) x hR hnorm) ↔
      ∀ p : M, NormedSpace.fromTangentSpace (x p) (tensionField I 𝓘(ℝ, F) x p) =
        -((Module.finrank ℝ E : ℝ) / R ^ 2) • x p := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hiso : IsIsometricImmersion I (𝓡 d) 2 (toRadiusSphere (d := d) x hR hnorm) :=
    (isIsometricImmersion_toRadiusSphere (d := d) hR hx hnorm).of_le (by simp)
  rw [isHarmonicMap_iff]
  refine ⟨fun ⟨_, hτ⟩ p ↦ ?_, fun hτ ↦ ⟨hiso.contMDiff, fun p ↦ ?_⟩⟩
  · rw [tensionField_toRadiusSphere_eq (d := d) hR hx hnorm p, hτ p, map_zero, zero_sub, neg_smul]
  · have hbridge := tensionField_toRadiusSphere_eq (d := d) hR hx hnorm p
    rw [hτ p] at hbridge
    have hmvf0 :
        mvfderiv (𝓡 d)
          (fun q : WithMetric (sphereRoundMetricOfRadius (E := F) (n := d) R hR) ↦
            R • (q.ofWithMetric : F))
          (toRadiusSphere (d := d) x hR hnorm p)
          (tensionField I (𝓡 d) (toRadiusSphere (d := d) x hR hnorm) p) = 0 := by
      have hadd := congrArg (fun v : F ↦ v + ((Module.finrank ℝ E : ℝ) / R ^ 2) • x p) hbridge
      simpa only [neg_smul, neg_add_cancel, sub_add_cancel] using hadd.symm
    exact norm_eq_zero.mp <| by
      rw [norm_eq_sqrt_real_inner, ← inner_mvfderiv_radiusSphereIncl hR, hmvf0, inner_zero_left,
        Real.sqrt_zero]

/-- **Takahashi's coordinate eigenfunction criterion.** A smooth isometric immersion `x : M → F`
into the sphere of radius `R > 0` is harmonic as a map into `S^d(R)` if and only if every linear
coordinate function `p ↦ ⟪a, x p⟫` is an eigenfunction of `Δ_M` with eigenvalue `-dim M / R²`. -/
theorem isHarmonicMap_toRadiusSphere_iff_laplaceBeltrami {d : ℕ} [Fact (Module.finrank ℝ F = d + 1)]
    {x : M → F} {R : ℝ} (hR : 0 < R) (hx : IsIsometricImmersion I 𝓘(ℝ, F) ∞ x)
    (hnorm : ∀ p : M, ‖x p‖ = R) :
    IsHarmonicMap I (𝓡 d) (toRadiusSphere (d := d) x hR hnorm) ↔
      ∀ (a : F) (p : M), laplaceBeltrami I (fun y ↦ inner ℝ a (x y)) p =
        -((Module.finrank ℝ E : ℝ) / R ^ 2) * inner ℝ a (x p) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hx2 : ContMDiff I 𝓘(ℝ, F) 2 x := hx.contMDiff.of_le (by simp)
  rw [isHarmonicMap_toRadiusSphere_iff (d := d) hR hx hnorm]
  refine ⟨fun h a p ↦ ?_, fun h p ↦ ?_⟩
  · rw [← inner_tensionField_vectorSpace (hx2 p) a, h p, neg_smul, inner_neg_right,
      real_inner_smul_right, neg_mul]
  · refine ext_inner_left ℝ fun a ↦ ?_
    rw [inner_tensionField_vectorSpace (hx2 p) a, h a p, neg_smul, inner_neg_right,
      real_inner_smul_right, neg_mul]

end TakahashiBridge

end BochnerAndTakahashi

/-! ### 2. Harmonic Map Heat Flow and Energy Monotonicity -/

section HarmonicMapHeatFlow

variable
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **Eells–Sampson harmonic map heat flow** on a time set `s ⊆ ℝ`: a jointly `C²` family of maps
`Φ : ℝ → M → N` satisfying $\partial_t \Phi_t(x) = \tau(\Phi_t)(x)$ for all `(t, x) ∈ s × M`. -/
structure IsHarmonicMapHeatFlowOn (Φ : ℝ → M → N) (s : Set ℝ) : Prop where
  /-- Joint `C²` regularity of `(t, x) ↦ Φ t x` on `s ×ˢ Set.univ`. -/
  smooth : ContMDiffOn (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (s ×ˢ Set.univ)
  /-- Evolution equation $\partial_t \Phi_t(x) = \tau(\Phi_t)(x)$. -/
  flow : ∀ t ∈ s, ∀ x : M,
    HasMFDerivAt 𝓘(ℝ, ℝ) J (fun r ↦ Φ r x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tensionField I J (Φ t) x))

variable {I J}

/-- Characterization of `CurvatureFlows.IsHarmonicMapHeatFlowOn`. -/
@[grind =] theorem isHarmonicMapHeatFlowOn_iff {Φ : ℝ → M → N} {s : Set ℝ} :
    IsHarmonicMapHeatFlowOn I J Φ s ↔
      ContMDiffOn (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (s ×ˢ Set.univ) ∧
        ∀ t ∈ s, ∀ x : M,
          HasMFDerivAt 𝓘(ℝ, ℝ) J (fun r ↦ Φ r x) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (tensionField I J (Φ t) x)) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Restricting the time domain preserves `CurvatureFlows.IsHarmonicMapHeatFlowOn`. -/
theorem IsHarmonicMapHeatFlowOn.mono {Φ : ℝ → M → N} {s s' : Set ℝ}
    (hΦ : IsHarmonicMapHeatFlowOn I J Φ s) (hsub : s' ⊆ s) :
    IsHarmonicMapHeatFlowOn I J Φ s' where
  smooth := hΦ.smooth.mono (Set.prod_mono hsub Subset.rfl)
  flow t ht := hΦ.flow t (hsub ht)

/-- The curve velocity of a harmonic map heat flow equals the tension field at every `(t, x)`. -/
theorem IsHarmonicMapHeatFlowOn.curveVelocity_eq {Φ : ℝ → M → N} {s : Set ℝ}
    (hΦ : IsHarmonicMapHeatFlowOn I J Φ s) {t : ℝ} (ht : t ∈ s) (x : M) :
    curveVelocity J (fun r ↦ Φ r x) t = tensionField I J (Φ t) x := by
  rw [curveVelocity_apply, (hΦ.flow t ht x).mfderiv]
  change ((1 : ℝ →L[ℝ] ℝ).smulRight (tensionField I J (Φ t) x)) (1 : ℝ) = _
  simp

/-- Each time slice `Φ t` (`t ∈ s`) of a harmonic map heat flow is `C²`. -/
theorem IsHarmonicMapHeatFlowOn.contMDiff_slice {Φ : ℝ → M → N} {s : Set ℝ}
    (hΦ : IsHarmonicMapHeatFlowOn I J Φ s) {t : ℝ} (ht : t ∈ s) :
    ContMDiff I J 2 (Φ t) :=
  contMDiffOn_univ.mp <| hΦ.smooth.comp
    ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn fun x _ ↦ ⟨ht, Set.mem_univ x⟩

/-- Every harmonic map yields a time-independent solution of the harmonic map heat flow on any
time set `s`. -/
theorem isHarmonicMapHeatFlowOn_const_time_of_isHarmonicMap {φ : M → N}
    (hφ : IsHarmonicMap I J φ) (s : Set ℝ) :
    IsHarmonicMapHeatFlowOn I J (fun _ ↦ φ) s where
  smooth := ((isHarmonicMap_iff.mp hφ).1.comp contMDiff_snd).contMDiffOn
  flow t _ x := by
    rw [(isHarmonicMap_iff.mp hφ).2 x, ContinuousLinearMap.smulRight_zero]
    exact hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := J) (φ x) t

/-- A time-independent family `fun _ ↦ φ` solves the harmonic map heat flow on a nonempty time set
`s` if and only if `φ` is a harmonic map. -/
theorem isHarmonicMapHeatFlowOn_const_time_iff {φ : M → N} {s : Set ℝ} (hs : s.Nonempty) :
    IsHarmonicMapHeatFlowOn I J (fun _ ↦ φ) s ↔ IsHarmonicMap I J φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isHarmonicMapHeatFlowOn_const_time_of_isHarmonicMap h s⟩
  obtain ⟨t₀, ht₀⟩ := hs
  rw [isHarmonicMap_iff]
  refine ⟨h.contMDiff_slice ht₀, fun x ↦ ?_⟩
  have h1 := h.flow t₀ ht₀ x
  have h2 := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := J) (φ x) t₀
  have h12 :
      ((1 : ℝ →L[ℝ] ℝ).smulRight (tensionField I J φ x) :
        TangentSpace 𝓘(ℝ, ℝ) t₀ →L[ℝ] TangentSpace J (φ x)) = 0 :=
    h1.mfderiv.symm.trans h2.mfderiv
  have heq := congrArg (fun L : ℝ →L[ℝ] TangentSpace J (φ x) ↦ L (1 : ℝ)) h12
  simpa using heq

private lemma contMDiffOn_norm_sq_tensionField_of_heatFlow
    {Φ : ℝ → M → N} {U : Set ℝ} (hU : IsOpen U) (hΦ : IsHarmonicMapHeatFlowOn I J Φ U) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 1
      (fun p : ℝ × M ↦ ‖tensionField I J (Φ p.1) p.2‖ ^ 2) (U ×ˢ Set.univ) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold (𝓘(ℝ).prod I) (1 + 1) (ℝ × M) := inferInstance
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hnbhd : U ×ˢ Set.univ ∈ 𝓝 (t₀, x₀) := (hU.prod isOpen_univ).mem_nhds ⟨ht₀, Set.mem_univ x₀⟩
  have hΦ_at : ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (t₀, x₀) :=
    hΦ.smooth.contMDiffAt hnbhd
  have hvec : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent 1
      (fun p : ℝ × M ↦ (⟨p, (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p)⟩ :
        TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const).comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp contMDiff_snd))
  have htan := hΦ_at.contMDiffAt_tangentMap
    (X := (⟨(t₀, x₀), (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) (t₀, x₀))⟩ :
      TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) (m := 1) (by norm_num)
  have hpush : ContMDiffAt (𝓘(ℝ).prod I) J.tangent 1
      (fun p : ℝ × M ↦ TotalSpace.mk' F (E := TangentSpace J) (Φ p.1 p.2)
        (mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) p
          (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p))) (t₀, x₀) :=
    htan.comp (t₀, x₀) (hvec (t₀, x₀))
  have hinner_at : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1
      (fun p : ℝ × M ↦ inner ℝ
        (mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) p
          (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p))
        (mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) p
          (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p))) (t₀, x₀) :=
    ContMDiffAt.inner_bundle (IB := J) (F := F) (E := fun z : N ↦ TangentSpace J z) hpush hpush
  refine hinner_at.congr_of_eventuallyEq ?_
  filter_upwards [hnbhd] with p hp
  have hΦp : MDifferentiableAt (𝓘(ℝ).prod I) J (Function.uncurry Φ) p :=
    (hΦ.smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)).mdifferentiableAt two_ne_zero
  have hcomp := hΦp.hasMFDerivAt.comp p.1
    ((hasMFDerivAt_id p.1).prodMk (hasMFDerivAt_const p.2 p.1))
  have hvel : mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) p
      (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p) =
      curveVelocity J (fun r ↦ Φ r p.2) p.1 := by
    rw [curveVelocity_apply]
    have hfun : (fun r ↦ Φ r p.2) = Function.uncurry Φ ∘ fun y ↦ (id y, p.2) := rfl
    rw [hfun, hcomp.mfderiv]
    rfl
  have hτ : (mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) p
      (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p) : TangentSpace J (Φ p.1 p.2)) =
      tensionField I J (Φ p.1) p.2 :=
    hvel.trans (hΦ.curveVelocity_eq hp.1 p.2)
  change ‖tensionField I J (Φ p.1) p.2‖ ^ 2 =
    @inner ℝ (TangentSpace J (Φ p.1 p.2)) _
      (mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) p
        (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p))
      (mfderiv (𝓘(ℝ).prod I) J (Function.uncurry Φ) p
        (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p))
  rw [hτ, real_inner_self_eq_norm_sq]

private lemma continuousOn_integral_norm_sq_tensionField
    [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Φ : ℝ → M → N} {U : Set ℝ} (hU : IsOpen U) (hΦ : IsHarmonicMapHeatFlowOn I J Φ U)
    {a b : ℝ} (hsub : Set.Icc a b ⊆ U) :
    ContinuousOn
      (fun t ↦ ∫ x, ‖tensionField I J (Φ t) x‖ ^ 2 ∂riemannianVolume I M) (Set.Icc a b) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have hcont_prod : ContinuousOn (fun p : ℝ × M ↦ ‖tensionField I J (Φ p.1) p.2‖ ^ 2)
      (Set.Icc a b ×ˢ Set.univ) :=
    (contMDiffOn_norm_sq_tensionField_of_heatFlow hU hΦ).continuousOn.mono
      (Set.prod_mono_left hsub)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont_prod
  have hfin : IsFiniteMeasure (riemannianVolume I M) := inferInstance
  refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · intro t ht
    exact (continuousOn_univ.mp <| hcont_prod.comp (f := fun x : M ↦ (t, x))
      (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨ht, Set.mem_univ x⟩).aestronglyMeasurable
  · exact fun t ht ↦ Filter.Eventually.of_forall fun x ↦ hC (t, x) ⟨ht, Set.mem_univ x⟩
  · exact Filter.Eventually.of_forall fun x ↦ hcont_prod.comp (f := fun t : ℝ ↦ (t, x))
      (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, Set.mem_univ x⟩

/-- **Energy dissipation identity for the harmonic map heat flow.** Along any harmonic map heat
flow `Φ` on an open interval/set `U` over a closed Riemannian manifold `M`,
`(d/dt) E(Φ_t) = -∫_M ‖τ(Φ_t)‖² dV`. -/
theorem IsHarmonicMapHeatFlowOn.hasDerivAt_harmonicEnergy
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [J.Boundaryless]
    {Φ : ℝ → M → N} {U : Set ℝ} (hU : IsOpen U) (hΦ : IsHarmonicMapHeatFlowOn I J Φ U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ harmonicEnergy I J (Φ τ))
      (-∫ x, ‖tensionField I J (Φ t) x‖ ^ 2 ∂riemannianVolume I M) t := by
  have hΦt : ∀ x : M, ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (t, x) := fun x ↦
    hΦ.smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)
  have hd := CurvatureFlows.hasDerivAt_harmonicEnergy (I := I) (J := J) hΦt
  refine hd.congr_deriv (congrArg Neg.neg ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [hΦ.curveVelocity_eq ht x, real_inner_self_eq_norm_sq]

/-- **Dirichlet energy monotonicity** along a harmonic map heat flow on a closed manifold:
`E(Φ_b) ≤ E(Φ_a)` whenever `a ≤ b` and `[a, b] ⊆ U`. -/
theorem IsHarmonicMapHeatFlowOn.antitoneOn_harmonicEnergy
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [J.Boundaryless]
    {Φ : ℝ → M → N} {U : Set ℝ} (hU : IsOpen U) (hΦ : IsHarmonicMapHeatFlowOn I J Φ U)
    {a b : ℝ} (hsub : Set.Icc a b ⊆ U) :
    AntitoneOn (fun τ ↦ harmonicEnergy I J (Φ τ)) (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · exact fun t ht ↦ (hΦ.hasDerivAt_harmonicEnergy hU (hsub ht)).continuousAt.continuousWithinAt
  · exact fun t ht ↦
      (hΦ.hasDerivAt_harmonicEnergy hU
        (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hΦ.hasDerivAt_harmonicEnergy hU (hsub (interior_subset ht))).deriv]
    exact neg_nonpos.mpr (integral_nonneg fun x ↦ sq_nonneg _)

/-- **Integrated energy dissipation (FTC) identity** for the harmonic map heat flow on a closed
manifold: `E(Φ_a) - E(Φ_b) = ∫_a^b ∫_M ‖τ(Φ_t)‖² dV dt`. -/
theorem IsHarmonicMapHeatFlowOn.harmonicEnergy_sub_eq_integral_tensionField
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [J.Boundaryless]
    {Φ : ℝ → M → N} {U : Set ℝ} (hU : IsOpen U) (hΦ : IsHarmonicMapHeatFlowOn I J Φ U)
    {a b : ℝ} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ U) :
    harmonicEnergy I J (Φ a) - harmonicEnergy I J (Φ b) =
      ∫ t in a..b, ∫ x, ‖tensionField I J (Φ t) x‖ ^ 2 ∂riemannianVolume I M := by
  have hcont_int := continuousOn_integral_norm_sq_tensionField hU hΦ hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ ↦ harmonicEnergy I J (Φ τ))
    (f' := fun t ↦ -∫ x, ‖tensionField I J (Φ t) x‖ ^ 2 ∂riemannianVolume I M)
    (fun t ht ↦ hΦ.hasDerivAt_harmonicEnergy hU (hsub (by rwa [Set.uIcc_of_le hab] at ht)))
    (hcont_int.neg.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- **Rigidity for constant-energy harmonic map heat flows.** If the Dirichlet energy of a
harmonic map heat flow on a closed manifold is equal at endpoints `a < b` of `[a, b] ⊆ U`, then
every time slice `Φ t` (`t ∈ [a, b]`) is a harmonic map. -/
theorem IsHarmonicMapHeatFlowOn.isHarmonicMap_of_harmonicEnergy_eq
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [J.Boundaryless]
    {Φ : ℝ → M → N} {U : Set ℝ} (hU : IsOpen U) (hΦ : IsHarmonicMapHeatFlowOn I J Φ U)
    {a b : ℝ} (hab : a < b) (hsub : Set.Icc a b ⊆ U)
    (heq : harmonicEnergy I J (Φ a) = harmonicEnergy I J (Φ b)) :
    ∀ t ∈ Set.Icc a b, IsHarmonicMap I J (Φ t) := by
  have hcont_prod : ContinuousOn (fun p : ℝ × M ↦ ‖tensionField I J (Φ p.1) p.2‖ ^ 2)
      (Set.Icc a b ×ˢ Set.univ) :=
    (contMDiffOn_norm_sq_tensionField_of_heatFlow hU hΦ).continuousOn.mono
      (Set.prod_mono_left hsub)
  let g : ℝ → ℝ := fun t ↦ ∫ x, ‖tensionField I J (Φ t) x‖ ^ 2 ∂riemannianVolume I M
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    continuousOn_integral_norm_sq_tensionField hU hΦ hsub
  have hg_nonneg : ∀ t ∈ Set.Ioc a b, 0 ≤ g t := fun t _ ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hint0 : ∫ t in a..b, g t = 0 := by
    rw [← hΦ.harmonicEnergy_sub_eq_integral_tensionField hU hab.le hsub, heq, sub_self]
  have hg_zero : ∀ t ∈ Set.Icc a b, g t = 0 := fun t ht ↦ by
    by_contra hne
    have hpos : 0 < g t := lt_of_le_of_ne (integral_nonneg fun x ↦ sq_nonneg _) (Ne.symm hne)
    have hgt : 0 < ∫ r in a..b, g r :=
      intervalIntegral.integral_pos hab hg_cont hg_nonneg ⟨t, ht, hpos⟩
    linarith
  intro t ht
  rw [isHarmonicMap_iff]
  refine ⟨hΦ.contMDiff_slice (hsub ht), fun x ↦ ?_⟩
  have hx_cont : Continuous (fun y : M ↦ ‖tensionField I J (Φ t) y‖ ^ 2) :=
    continuousOn_univ.mp <| hcont_prod.comp (f := fun y : M ↦ (t, y))
      (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦ ⟨ht, Set.mem_univ y⟩
  have hx_int : Integrable (fun y : M ↦ ‖tensionField I J (Φ t) y‖ ^ 2) (riemannianVolume I M) :=
    hx_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  by_contra hne
  have hlin := TauCeti.lintegral_riemannianVolume_pos (I := I) hx_cont
    ⟨x, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
  have hgt : ∫ y, ‖tensionField I J (Φ t) y‖ ^ 2 ∂riemannianVolume I M = 0 := hg_zero t ht
  rw [← ofReal_integral_eq_lintegral_ofReal hx_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    hgt, ENNReal.ofReal_zero] at hlin
  exact lt_irrefl _ hlin

end HarmonicMapHeatFlow

/-! ### 3. Scalar Heat Flow Reduction, Parabolic Maximum Principle, and $L^2$ Dissipation -/

section ScalarHeatFlow

variable
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Scalar reduction of the harmonic map heat flow.** A family `u : ℝ → M → ℝ` solves
`IsHarmonicMapHeatFlowOn I 𝓘(ℝ) u s` if and only if it is jointly `C²` on `s ×ˢ Set.univ` and
satisfies the classical heat equation $\partial_t u = \Delta_M u$ on `s × M`. -/
theorem isHarmonicMapHeatFlowOn_scalar_iff {u : ℝ → M → ℝ} {s : Set ℝ} :
    IsHarmonicMapHeatFlowOn I 𝓘(ℝ) u s ↔
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry u) (s ×ˢ Set.univ) ∧
        ∀ t ∈ s, ∀ x : M, HasDerivAt (fun r ↦ u r x) (laplaceBeltrami I (u t) x) t := by
  rw [isHarmonicMapHeatFlowOn_iff]
  refine ⟨fun ⟨hsmooth, hflow⟩ ↦ ⟨hsmooth, fun t ht x ↦ ?_⟩,
    fun ⟨hsmooth, hpde⟩ ↦ ⟨hsmooth, fun t ht x ↦ ?_⟩⟩
  · have hut : ContMDiff I 𝓘(ℝ) 2 (u t) := contMDiffOn_univ.mp <| hsmooth.comp
      ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn fun y _ ↦ ⟨ht, Set.mem_univ y⟩
    have hτ : tensionField I 𝓘(ℝ) (u t) x = laplaceBeltrami I (u t) x :=
      tensionField_scalar (hut x)
    have hf := hasMFDerivAt_iff_hasFDerivAt.mp (hflow t ht x)
    rw [hτ] at hf
    exact hasDerivAt_iff_hasFDerivAt.mpr hf
  · have hut : ContMDiff I 𝓘(ℝ) 2 (u t) := contMDiffOn_univ.mp <| hsmooth.comp
      ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn fun y _ ↦ ⟨ht, Set.mem_univ y⟩
    have hτ : tensionField I 𝓘(ℝ) (u t) x = laplaceBeltrami I (u t) x :=
      tensionField_scalar (hut x)
    have hf := hasDerivAt_iff_hasFDerivAt.mp (hpde t ht x)
    rw [← hτ] at hf
    exact hasMFDerivAt_iff_hasFDerivAt.mpr hf

/-- Negating a scalar harmonic map heat flow preserves the scalar heat equation. -/
theorem IsHarmonicMapHeatFlowOn.neg_scalar {u : ℝ → M → ℝ} {s : Set ℝ}
    (hu : IsHarmonicMapHeatFlowOn I 𝓘(ℝ) u s) :
    IsHarmonicMapHeatFlowOn I 𝓘(ℝ) (fun t x ↦ -u t x) s := by
  rw [isHarmonicMapHeatFlowOn_scalar_iff] at hu ⊢
  refine ⟨hu.1.neg, fun t ht x ↦ ?_⟩
  have hut : ContMDiff I 𝓘(ℝ) 2 (u t) := contMDiffOn_univ.mp <| hu.1.comp
    ((contMDiff_const (c := t)).prodMk contMDiff_id).contMDiffOn fun y _ ↦ ⟨ht, Set.mem_univ y⟩
  have hlap := laplaceBeltrami_neg I hut x
  exact (hu.2 t ht x).neg.congr_deriv hlap.symm

private lemma deriv_nonneg_of_isMaxOn_Icc {f : ℝ → ℝ} {a b t₀ c : ℝ}
    (ht₀ : t₀ ∈ Set.Ioc a b) (hmax : IsMaxOn f (Set.Icc a b) t₀) (hd : HasDerivAt f c t₀) :
    0 ≤ c := by
  have hslope := hd.tendsto_slope_zero_left
  have hmem : Set.Ioo (a - t₀) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (sub_neg.mpr ht₀.1)
  have hnn : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 ≤ h⁻¹ • (f (t₀ + h) - f t₀) := by
    filter_upwards [hmem] with h hh
    have ht_mem : t₀ + h ∈ Set.Icc a b := ⟨by linarith [hh.1], by linarith [hh.2, ht₀.2]⟩
    have hle : f (t₀ + h) - f t₀ ≤ 0 := sub_nonpos.mpr (hmax ht_mem)
    rw [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh.2.le) hle
  exact ge_of_tendsto hslope hnn

/-- **Parabolic maximum principle (upper bound)** for scalar harmonic map heat flow on a compact
boundaryless Riemannian manifold: `u(t, x) ≤ sup_M u(a, ·)` for all `t ∈ [a, b] ⊆ s`. -/
theorem IsHarmonicMapHeatFlowOn.scalar_le_sSup [I.Boundaryless] [CompactSpace M]
    {u : ℝ → M → ℝ} {s : Set ℝ} (hu : IsHarmonicMapHeatFlowOn I 𝓘(ℝ) u s)
    {a b t : ℝ} (hsub : Set.Icc a b ⊆ s) (ht : t ∈ Set.Icc a b) (x : M) :
    u t x ≤ sSup (Set.range (u a)) := by
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨hsmooth, hpde⟩ := isHarmonicMapHeatFlowOn_scalar_iff.mp hu
  have hbdd : BddAbove (Set.range (u a)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image
      (hu.contMDiff_slice (hsub (left_mem_Icc.mpr hab))).continuous).bddAbove
  have haux : ∀ ε : ℝ, 0 < ε → u t x - ε * (t - a) ≤ sSup (Set.range (u a)) := by
    intro ε hε
    let v : ℝ × M → ℝ := fun p ↦ u p.1 p.2 - ε * (p.1 - a)
    have hv_cont : ContinuousOn v (Set.Icc a b ×ˢ Set.univ) :=
      (hsmooth.continuousOn.mono (Set.prod_mono_left hsub)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn
    have hne : (Set.Icc a b ×ˢ (Set.univ : Set M)).Nonempty :=
      ⟨(a, x), left_mem_Icc.mpr hab, Set.mem_univ x⟩
    obtain ⟨⟨t₀, x₀⟩, ht₀_mem, hmax⟩ :=
      (isCompact_Icc.prod isCompact_univ).exists_isMaxOn hne hv_cont
    have ht₀_eq : t₀ = a := by
      by_contra hne_a
      have ht₀_gt : a < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (Ne.symm hne_a)
      have hmax_t : IsMaxOn (fun r ↦ v (r, x₀)) (Set.Icc a b) t₀ :=
        fun r hr ↦ hmax ⟨hr, Set.mem_univ x₀⟩
      have hd_v : HasDerivAt (fun r ↦ v (r, x₀)) (laplaceBeltrami I (u t₀) x₀ - ε) t₀ := by
        have hlin : HasDerivAt (fun r : ℝ ↦ ε * (r - a)) ε t₀ := by
          simpa only [mul_one] using ((hasDerivAt_id' t₀).sub_const a).const_mul ε
        exact (hpde t₀ (hsub ht₀_mem.1) x₀).sub hlin
      have hge : 0 ≤ laplaceBeltrami I (u t₀) x₀ - ε :=
        deriv_nonneg_of_isMaxOn_Icc ⟨ht₀_gt, ht₀_mem.1.2⟩ hmax_t hd_v
      have hmax_x : IsLocalMax (u t₀) x₀ := Filter.Eventually.of_forall fun y ↦ by
        have hle : v (t₀, y) ≤ v (t₀, x₀) := hmax ⟨ht₀_mem.1, Set.mem_univ y⟩
        dsimp only [v] at hle
        linarith
      have hlap_le : laplaceBeltrami I (u t₀) x₀ ≤ 0 :=
        laplaceBeltrami_nonpos_of_isLocalMax ((hu.contMDiff_slice (hsub ht₀_mem.1)) x₀) hmax_x
      linarith
    have hle_max : v (t, x) ≤ v (t₀, x₀) := hmax ⟨ht, Set.mem_univ x⟩
    dsimp only [v] at hle_max
    rw [ht₀_eq, sub_self, mul_zero, sub_zero] at hle_max
    exact hle_max.trans (le_csSup hbdd (Set.mem_range_self x₀))
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le ht.1 with rfl | hta
  · exact not_lt.mpr (le_csSup hbdd (Set.mem_range_self x)) hlt
  · set δ := u t x - sSup (Set.range (u a))
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hε : 0 < δ / (2 * (t - a)) := div_pos hδ (by linarith)
    have hbound := haux (δ / (2 * (t - a))) hε
    have hcalc : δ / (2 * (t - a)) * (t - a) = δ / 2 := by
      have hne : t - a ≠ 0 := (sub_pos.mpr hta).ne'
      field_simp [hne]
    rw [hcalc] at hbound
    linarith

/-- **Parabolic minimum principle (lower bound)** for scalar harmonic map heat flow on a compact
boundaryless Riemannian manifold: `inf_M u(a, ·) ≤ u(t, x)` for all `t ∈ [a, b] ⊆ s`. -/
theorem IsHarmonicMapHeatFlowOn.scalar_sInf_le [I.Boundaryless] [CompactSpace M]
    {u : ℝ → M → ℝ} {s : Set ℝ} (hu : IsHarmonicMapHeatFlowOn I 𝓘(ℝ) u s)
    {a b t : ℝ} (hsub : Set.Icc a b ⊆ s) (ht : t ∈ Set.Icc a b) (x : M) :
    sInf (Set.range (u a)) ≤ u t x := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hbdd : BddBelow (Set.range (u a)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image
      (hu.contMDiff_slice (hsub (left_mem_Icc.mpr hab))).continuous).bddBelow
  rw [← neg_le_neg_iff]
  refine (hu.neg_scalar.scalar_le_sSup hsub ht x).trans (csSup_le ⟨-u a x, x, rfl⟩ ?_)
  rintro _ ⟨y, rfl⟩
  exact neg_le_neg (csInf_le hbdd ⟨y, rfl⟩)

/-- **Parabolic `L^∞` contraction** for scalar harmonic map heat flow on a compact boundaryless
Riemannian manifold: `|u(t, x)| ≤ sup_M |u(a, ·)|` for all `t ∈ [a, b] ⊆ s`. -/
theorem IsHarmonicMapHeatFlowOn.scalar_abs_le_sSup [I.Boundaryless] [CompactSpace M]
    {u : ℝ → M → ℝ} {s : Set ℝ} (hu : IsHarmonicMapHeatFlowOn I 𝓘(ℝ) u s)
    {a b t : ℝ} (hsub : Set.Icc a b ⊆ s) (ht : t ∈ Set.Icc a b) (x : M) :
    |u t x| ≤ sSup (Set.range fun y ↦ |u a y|) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have hbdd : BddAbove (Set.range fun y ↦ |u a y|) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image
      (hu.contMDiff_slice (hsub (left_mem_Icc.mpr hab))).continuous.abs).bddAbove
  have hne : (Set.range (u a)).Nonempty := ⟨u a x, x, rfl⟩
  have hsup : sSup (Set.range (u a)) ≤ sSup (Set.range fun y ↦ |u a y|) :=
    csSup_le hne fun _ ⟨y, hy⟩ ↦ hy ▸ (le_abs_self _).trans (le_csSup hbdd ⟨y, rfl⟩)
  have hinf : -sSup (Set.range fun y ↦ |u a y|) ≤ sInf (Set.range (u a)) :=
    le_csInf hne fun _ ⟨y, hy⟩ ↦ hy ▸ neg_le.mp ((neg_le_abs _).trans (le_csSup hbdd ⟨y, rfl⟩))
  exact abs_le.mpr ⟨hinf.trans (hu.scalar_sInf_le hsub ht x),
    (hu.scalar_le_sSup hsub ht x).trans hsup⟩

/-- **$L^2$-norm dissipation identity** for a scalar harmonic map heat flow on a closed smooth
Riemannian manifold: `(d/dt) ((1/2) ∫_M u_t² dV) = -2 E(u_t) = -∫_M ‖∇ u_t‖² dV`. -/
theorem IsHarmonicMapHeatFlowOn.hasDerivAt_l2NormSq
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hu : IsHarmonicMapHeatFlowOn I 𝓘(ℝ) u U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * ∫ x, u τ x ^ 2 ∂riemannianVolume I M)
      (-2 * harmonicEnergy I 𝓘(ℝ) (u t)) t := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  have : IsManifold (𝓘(ℝ).prod I) (1 + 1) (ℝ × M) := inferInstance
  obtain ⟨hsmooth, hpde⟩ := isHarmonicMapHeatFlowOn_scalar_iff.mp hu
  let G : ℝ × M → ℝ := fun p ↦ (1 / 2 : ℝ) * u p.1 p.2 ^ 2
  have hG_smooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 2 G (U ×ˢ Set.univ) :=
    contMDiffOn_const.mul (hsmooth.pow 2)
  have hvec : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent 0
      (fun p : ℝ × M ↦ (⟨p, (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p)⟩ :
        TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const).comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp contMDiff_snd))
  let G' : ℝ × M → ℝ := fun p ↦ mvfderiv (𝓘(ℝ).prod I) G p
    (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) p)
  have hG'_cont : ContinuousOn G' (U ×ˢ Set.univ) :=
    ((hG_smooth.of_le (m := 1) (by norm_num)).contMDiffOn_mvfderiv_apply (hU.prod isOpen_univ)
      hvec.contMDiffOn (m := 0) (by simp)).continuousOn
  have hderiv : ∀ r ∈ U, ∀ x : M, HasDerivAt (fun τ ↦ G (τ, x)) (G' (r, x)) r := by
    intro r hr x
    have hmem : (r, x) ∈ U ×ˢ Set.univ := ⟨hr, Set.mem_univ x⟩
    have hGr :=
      (hG_smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds hmem)).mdifferentiableAt
        two_ne_zero
    have hmk : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I) (fun τ : ℝ ↦ (τ, x)) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (((1 : ℝ), (0 : E)) : TangentSpace (𝓘(ℝ).prod I) (r, x))) :=
      ((hasMFDerivAt_id r).prodMk (hasMFDerivAt_const x r)).congr_mfderiv
        (ContinuousLinearMap.ext_ring <| by
          change (1, (0 : E)) = (1 : ℝ) • ((1 : ℝ), (0 : E)); rw [one_smul])
    exact hasDerivAt_comp_curve hGr hmk
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU t ht
  have hcb_sub : Metric.closedBall t (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδpos)).trans hball
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall t (δ / 2)).prod isCompact_univ).exists_bound_of_continuousOn
      (hG'_cont.mono (Set.prod_mono_left hcb_sub))
  have hG_cont : ∀ r ∈ U, Continuous (fun x ↦ G (r, x)) := fun r hr ↦
    continuousOn_univ.mp <| hG_smooth.continuousOn.comp (f := fun x : M ↦ (r, x))
      (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨hr, Set.mem_univ x⟩
  have hG'_t_cont : Continuous (fun x ↦ G' (t, x)) := continuous_iff_continuousAt.mpr fun x ↦
    (hG'_cont.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)).comp
      ((continuousAt_const (y := t)).prodMk continuousAt_id)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := riemannianVolume I M)
    (F := fun τ x ↦ G (τ, x)) (F' := fun τ x ↦ G' (τ, x)) (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds t (half_pos hδpos))
    (Filter.eventually_of_mem (hU.mem_nhds ht) fun r hr ↦ (hG_cont r hr).aestronglyMeasurable)
    ((hG_cont t ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hG'_t_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x r hr ↦ hC (r, x) ⟨Metric.ball_subset_closedBall hr, trivial⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun x r hr ↦
      hderiv r (hcb_sub (Metric.ball_subset_closedBall hr)) x)).2
  have hG'_eq : ∀ x : M, G' (t, x) = u t x * laplaceBeltrami I (u t) x := fun x ↦ by
    have hd1 := hderiv t ht x
    have hd2 : HasDerivAt (fun τ ↦ G (τ, x)) (u t x * laplaceBeltrami I (u t) x) t := by
      have hsq := ((hpde t ht x).pow 2).const_mul (1 / 2 : ℝ)
      refine hsq.congr_deriv ?_
      ring
    exact hd1.unique hd2
  have hfun : (fun τ ↦ ∫ x, G (τ, x) ∂riemannianVolume I M) =
      fun τ ↦ (1 / 2 : ℝ) * ∫ x, u τ x ^ 2 ∂riemannianVolume I M :=
    funext fun τ ↦ integral_const_mul (1 / 2 : ℝ) (fun x ↦ u τ x ^ 2)
  rw [hfun] at hparam
  refine hparam.congr_deriv ?_
  rw [integral_congr_ae (Filter.Eventually.of_forall hG'_eq)]
  have hut := hu.contMDiff_slice ht
  have hgreen := integral_mul_laplaceBeltrami (hut.of_le (by norm_num))
    (HasCompactSupport.of_compactSpace (u t)) hut
  rw [hgreen, harmonicEnergy_def]
  simp only [harmonicEnergyDensity_scalar_eq, real_inner_self_eq_norm_sq, integral_const_mul]
  ring

/-- **$L^2$-norm monotonicity** along a scalar harmonic map heat flow on a closed smooth
manifold. -/
theorem IsHarmonicMapHeatFlowOn.antitoneOn_l2NormSq
    [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U) (hu : IsHarmonicMapHeatFlowOn I 𝓘(ℝ) u U)
    {a b : ℝ} (hsub : Set.Icc a b ⊆ U) :
    AntitoneOn (fun τ ↦ (1 / 2 : ℝ) * ∫ x, u τ x ^ 2 ∂riemannianVolume I M) (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · exact fun t ht ↦ (hu.hasDerivAt_l2NormSq hU (hsub ht)).continuousAt.continuousWithinAt
  · exact fun t ht ↦
      (hu.hasDerivAt_l2NormSq hU
        (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hu.hasDerivAt_l2NormSq hU (hsub (interior_subset ht))).deriv]
    have hnn := harmonicEnergy_nonneg (I := I) (J := 𝓘(ℝ)) (u t)
    linarith

end ScalarHeatFlow

/-! ### 4. Bridges to Ricci–Harmonic Flow, Harmonic Morphisms, Kähler, Biharmonic, and MCF -/

section Bridges

variable
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- **Decoupling of Ricci–harmonic flow on a static Ricci-flat metric.** When `g₀` is Ricci-flat
(`metricRicciCLM g₀ = 0`), the coupling vanishes (`α ≡ 0`), and `Φ` is jointly smooth on
`s ×ˢ Set.univ`, the coupled Ricci–harmonic flow `(fun _ ↦ g₀, Φ)` reduces to the harmonic map
heat flow on `(WithMetric g₀, WithMetric h₀)`. -/
theorem isRicciHarmonicFlowOn_const_ricciFlat_iff
    [IsManifold I ∞ M] [T2Space M]
    [IsManifold J ∞ N]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h₀ : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (hric : ∀ (x : M) (v w : TangentSpace I x), metricRicciCLM g₀ x v w = 0)
    {Φ : ℝ → M → N} {s : Set ℝ}
    (hΦ_inf : ContMDiffOn (𝓘(ℝ).prod I) J ∞ (Function.uncurry Φ) (s ×ˢ Set.univ)) :
    IsRicciHarmonicFlowOn (fun _ ↦ g₀) h₀ Φ (fun _ ↦ 0) s ↔
      IsHarmonicMapHeatFlowOn I J
        (fun t (y : WithMetric g₀) ↦ WithMetric.toWithMetric h₀ (Φ t y.ofWithMetric)) s := by
  have : IsManifold I 2 (WithMetric g₀) := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 2 (WithMetric h₀) := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : WithMetric g₀ ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : WithMetric h₀ ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Ψ : ℝ → WithMetric g₀ → WithMetric h₀ :=
    fun t y ↦ WithMetric.toWithMetric h₀ (Φ t y.ofWithMetric)
  have hΨ_smooth : ContMDiffOn (𝓘(ℝ).prod I) J 2 (Function.uncurry Ψ) (s ×ˢ Set.univ) := by
    have h1 : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × WithMetric g₀ ↦ (p.1, p.2.ofWithMetric)) :=
      contMDiff_fst.prodMk ((WithMetric.contMDiff_ofWithMetric (g := g₀)).comp contMDiff_snd)
    have hmaps : Set.MapsTo (fun p : ℝ × WithMetric g₀ ↦ (p.1, p.2.ofWithMetric))
        (s ×ˢ Set.univ) (s ×ˢ Set.univ) := fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
    have hcomp := (WithMetric.contMDiff_toWithMetric (g := h₀) (k := ∞)).comp_contMDiffOn
      (hΦ_inf.comp h1.contMDiffOn hmaps)
    exact hcomp.of_le (by simp)
  have hto_mdiff : ∀ y : N, MDifferentiableAt J J (WithMetric.toWithMetric h₀) y := fun y ↦
    (WithMetric.contMDiff_toWithMetric (g := h₀) (k := 1) y).mdifferentiableAt one_ne_zero
  have hof_mdiff : ∀ y : WithMetric h₀,
      MDifferentiableAt J J (WithMetric.ofWithMetric (g := h₀)) y := fun y ↦
    (WithMetric.contMDiff_ofWithMetric (g := h₀) (k := 1) y).mdifferentiableAt one_ne_zero
  have hto_of : ∀ (y : N),
      (mfderiv J J (WithMetric.toWithMetric h₀) y).comp
        (mfderiv J J (WithMetric.ofWithMetric (g := h₀)) (WithMetric.toWithMetric h₀ y)) =
        ContinuousLinearMap.id ℝ (TangentSpace J (WithMetric.toWithMetric h₀ y)) := fun y ↦ by
    have hcomp := (hto_mdiff y).hasMFDerivAt.comp (WithMetric.toWithMetric h₀ y)
      (hof_mdiff (WithMetric.toWithMetric h₀ y)).hasMFDerivAt
    have hid : WithMetric.toWithMetric h₀ ∘ WithMetric.ofWithMetric (g := h₀) = id := rfl
    rw [hid] at hcomp
    rw [← hcomp.mfderiv, (hasMFDerivAt_id (WithMetric.toWithMetric h₀ y)).mfderiv]
  constructor
  · intro hrh
    refine ⟨hΨ_smooth, fun t ht y ↦ ?_⟩
    have hfl := hrh.map_flow t ht y.ofWithMetric
    have hcomp := (hto_mdiff (Φ t y.ofWithMetric)).hasMFDerivAt.comp t hfl
    refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun v : ℝ ↦ ?_)
    change mfderiv J J (WithMetric.toWithMetric h₀) (Φ t y.ofWithMetric) (v • _) = v • _
    rw [map_smul, ← ContinuousLinearMap.comp_apply, hto_of, ContinuousLinearMap.id_apply]
  · intro hhf
    refine ⟨(g₀.contMDiff.comp contMDiff_snd).contMDiffOn, hΦ_inf,
      fun t _ x v w ↦ ?_, fun t ht x ↦ ?_⟩
    · simp only [hric x v w, mul_zero, zero_mul, add_zero]
      exact hasDerivAt_const t (g₀.inner x v w)
    · have hfl := hhf.flow t ht (WithMetric.toWithMetric g₀ x)
      have hcomp := (hof_mdiff (WithMetric.toWithMetric h₀ (Φ t x))).hasMFDerivAt.comp t hfl
      refine hcomp.congr_mfderiv (ContinuousLinearMap.ext fun v : ℝ ↦ ?_)
      change mfderiv J J (WithMetric.ofWithMetric (g := h₀))
        (WithMetric.toWithMetric h₀ (Φ t x)) (v • _) = v • _
      rw [map_smul]

/-- **Harmonic morphisms are stationary harmonic map heat flows.** Under
`AdmitsLocalHarmonicTwoJets J N`, every `C²` harmonic morphism `φ : M → N` gives a
time-independent solution of the harmonic map heat flow on any time set `s`. -/
theorem IsHarmonicMorphism.isHarmonicMapHeatFlowOn_const_time
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [J.Boundaryless] [IsManifold J 2 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (hjets : AdmitsLocalHarmonicTwoJets J N) {φ : M → N} (hφ : ContMDiff I J 2 φ)
    (hmorph : IsHarmonicMorphism I J φ) (s : Set ℝ) :
    IsHarmonicMapHeatFlowOn I J (fun _ ↦ φ) s :=
  isHarmonicMapHeatFlowOn_const_time_of_isHarmonicMap
    ((isHarmonicMorphism_iff_isHarmonicMap_and_isHorizontallyWeaklyConformal hjets hφ).mp
      hmorph).1 s

/-- **Pseudoholomorphic maps between Kähler manifolds are stationary harmonic map heat flows.** -/
theorem IsPseudoholomorphic.isHarmonicMapHeatFlowOn_const_time
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [J.Boundaryless] [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {JM : SmoothAlmostComplexStructure I M} {JN : SmoothAlmostComplexStructure J N}
    {φ : M → N} (hhol : IsPseudoholomorphic JM JN φ)
    (hJM : JM.IsKahlerStructure) (hJN : JN.IsKahlerStructure)
    (hφ : ContMDiff I J 2 φ) (s : Set ℝ) :
    IsHarmonicMapHeatFlowOn I J (fun _ ↦ φ) s := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact isHarmonicMapHeatFlowOn_const_time_of_isHarmonicMap
    (hhol.isHarmonicMap hJM hJN hφ) s

/-- **Stationary smooth solutions of the harmonic map heat flow are biharmonic maps.** -/
theorem IsHarmonicMapHeatFlowOn.isBiharmonicMap_of_const_time
    [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [T2Space N] [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {φ : C^∞⟮I, M; J, N⟯} {s : Set ℝ} (hs : s.Nonempty)
    (hΦ : IsHarmonicMapHeatFlowOn I J (fun _ ↦ (φ : M → N)) s) :
    IsBiharmonicMap I J φ := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact ((isHarmonicMapHeatFlowOn_const_time_iff hs).mp hΦ).isBiharmonicMap

/-- **Mean curvature flow bridge.** Whenever a time slice `Φ t` of a harmonic map heat flow is an
isometric immersion, the flow velocity `∂_t Φ_t(x)` coincides with the immersion mean curvature
vector `H(Φ_t)(x)`. -/
theorem IsHarmonicMapHeatFlowOn.curveVelocity_eq_immersionMeanCurvature
    [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [J.Boundaryless] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {Φ : ℝ → M → N} {s : Set ℝ} (hΦ : IsHarmonicMapHeatFlowOn I J Φ s)
    {t : ℝ} (ht : t ∈ s) (hiso : IsIsometricImmersion I J 2 (Φ t)) (x : M) :
    curveVelocity J (fun r ↦ Φ r x) t = immersionMeanCurvature I J (Φ t) x := by
  rw [hΦ.curveVelocity_eq ht x, immersionMeanCurvature_eq_tensionField (I_N := I) (I_M := J) hiso x]

end Bridges

/-! ### 5. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- **First spherical harmonic eigenfunction equation.** For any ambient vector `a : E` on the
unit sphere `S^n ⊂ E` (`dim E = n + 1`), the coordinate function `q ↦ ⟪a, q⟫` satisfies
`Δ_{S^n} ⟪a, ·⟫ = -n · ⟪a, ·⟫`. -/
theorem laplaceBeltrami_inner_coe_sphere {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = n + 1)] (a : E) (p : Metric.sphere (0 : E) 1) :
    laplaceBeltrami (𝓡 n) (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E)) p =
      -(n : ℝ) * inner ℝ a (p : E) := by
  have hiso : IsIsometricImmersion (𝓡 n) 𝓘(ℝ, E) ∞ ((↑) : Metric.sphere (0 : E) 1 → E) :=
    (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
      ⟨contMDiff_coe_sphere, fun q v w ↦ (inner_tangentSpace_sphere (E := E) (n := n) q v w).symm⟩
  have hfun : (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E)) =
      fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ (q : E) a :=
    funext fun q ↦ real_inner_comm (q : E) a
  rw [hfun, laplaceBeltrami_inner_const_eq_inner_meanCurvature hiso a p,
    manifoldMeanCurvature_sphere (E := E) (n := n) p, neg_smul, inner_neg_left,
    real_inner_smul_left, real_inner_comm (p : E) a, neg_mul]

/-- **Positive dynamic witness (spherical heat-flow eigenmode).** On the unit sphere `S^n ⊂ E`,
the decaying first spherical harmonic `u(t, p) = exp(-n t) ⟪a, p⟫` solves the scalar harmonic map
heat flow on all of `ℝ`. -/
theorem isHarmonicMapHeatFlowOn_sphere_eigenmode {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = n + 1)] (a : E) :
    IsHarmonicMapHeatFlowOn (𝓡 n) 𝓘(ℝ)
      (fun (t : ℝ) (p : Metric.sphere (0 : E) 1) ↦ Real.exp (-(n : ℝ) * t) * inner ℝ a (p : E))
      Set.univ := by
  rw [isHarmonicMapHeatFlowOn_scalar_iff]
  have hinner_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) 2
      (fun q : Metric.sphere (0 : E) 1 ↦ inner ℝ a (q : E)) :=
    ((innerSL ℝ a).contDiff (n := 2)).contMDiff.comp (contMDiff_coe_sphere (m := 2))
  have hexp_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff
  refine ⟨((hexp_smooth.comp contMDiff_fst).mul (hinner_smooth.comp contMDiff_snd)).contMDiffOn,
    fun t _ p ↦ ?_⟩
  have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-(n : ℝ) * r) * inner ℝ a (p : E))
      ((-(n : ℝ) * Real.exp (-(n : ℝ) * t)) * inner ℝ a (p : E)) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(n : ℝ) * r) (-(n : ℝ)) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-(n : ℝ))
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(n : ℝ) * r))
        (Real.exp (-(n : ℝ) * t) * -(n : ℝ)) t := h1.exp
    exact (h2.mul_const (inner ℝ a (p : E))).congr_deriv (by ring)
  refine hd.congr_deriv ?_
  have hlap := laplaceBeltrami_smul (𝓡 n) (Real.exp (-(n : ℝ) * t)) hinner_smooth p
  change (-(n : ℝ) * Real.exp (-(n : ℝ) * t)) * inner ℝ a (p : E) =
    laplaceBeltrami (𝓡 n) (Real.exp (-(n : ℝ) * t) • fun q : Metric.sphere (0 : E) 1 ↦
      inner ℝ a (q : E)) p
  rw [hlap, laplaceBeltrami_inner_coe_sphere a p]
  ring

/-- **Strict Dirichlet energy decay of the spherical heat-flow eigenmode.** For `n ≥ 1`, `a ≠ 0`,
and `t₁ < t₂`, the Dirichlet energy of the spherical heat-flow eigenmode strictly decreases from
`t₁` to `t₂`. -/
theorem harmonicEnergy_sphere_eigenmode_strictAnti {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = n + 1)] [MeasurableSpace (Metric.sphere (0 : E) 1)]
    [BorelSpace (Metric.sphere (0 : E) 1)]
    (hn : 1 ≤ n) {a : E} (ha : a ≠ 0) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    harmonicEnergy (𝓡 n) 𝓘(ℝ)
        (fun p : Metric.sphere (0 : E) 1 ↦ Real.exp (-(n : ℝ) * t₂) * inner ℝ a (p : E)) <
      harmonicEnergy (𝓡 n) 𝓘(ℝ)
        (fun p : Metric.sphere (0 : E) 1 ↦ Real.exp (-(n : ℝ) * t₁) * inner ℝ a (p : E)) := by
  let f : Metric.sphere (0 : E) 1 → ℝ := fun q ↦ inner ℝ a (q : E)
  have hf_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) 1 f :=
    ((innerSL ℝ a).contDiff (n := 1)).contMDiff.comp (contMDiff_coe_sphere (m := 1))
  have hscale : ∀ t : ℝ,
      harmonicEnergy (𝓡 n) 𝓘(ℝ) (fun p : Metric.sphere (0 : E) 1 ↦
        Real.exp (-(n : ℝ) * t) * f p) =
      Real.exp (-2 * (n : ℝ) * t) * harmonicEnergy (𝓡 n) 𝓘(ℝ) f := fun t ↦ by
    rw [harmonicEnergy_def, harmonicEnergy_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    have hsmul : (fun q ↦ Real.exp (-(n : ℝ) * t) * f q) = Real.exp (-(n : ℝ) * t) • f := rfl
    rw [harmonicEnergyDensity_scalar_eq, harmonicEnergyDensity_scalar_eq, hsmul,
      mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Real.exp_nat_mul]
    ring_nf
  have hE_pos : 0 < harmonicEnergy (𝓡 n) 𝓘(ℝ) f := by
    have hfin : 2 ≤ Module.finrank ℝ E := by
      have := Fact.out (p := Module.finrank ℝ E = n + 1)
      omega
    have horth_ne : (ℝ ∙ a)ᗮ ≠ ⊥ := by
      intro hbot
      have hle := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ a)
      rw [hbot, finrank_bot, add_zero] at hle
      have h1 : Module.finrank ℝ (ℝ ∙ a) = 1 := finrank_span_singleton ha
      omega
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
    let p₀ : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm]⟩
    have hinner0 : inner ℝ a (p₀ : E) = 0 := by
      have hv_orth : inner ℝ a v = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv_mem)
      simp only [p₀, real_inner_smul_right, hv_orth, mul_zero]
    have hdens_pos : 0 < harmonicEnergyDensity (𝓡 n) 𝓘(ℝ) f p₀ := by
      rw [harmonicEnergyDensity_scalar_eq, norm_mgradient_inner_coe_sphere_sq a p₀, hinner0,
        zero_pow two_ne_zero, sub_zero]
      exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr ha))
    have hcont := continuous_harmonicEnergyDensity hf_smooth
    have hint := hcont.integrable_of_hasCompactSupport (μ := riemannianVolume (𝓡 n) _)
      (HasCompactSupport.of_compactSpace _)
    have hlin := TauCeti.lintegral_riemannianVolume_pos (I := 𝓡 n) hcont ⟨p₀, hdens_pos⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (harmonicEnergyDensity_nonneg f)), ← harmonicEnergy_def] at hlin
    exact ENNReal.ofReal_pos.mp hlin
  rw [hscale t₁, hscale t₂]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp_lt : Real.exp (-2 * (n : ℝ) * t₂) < Real.exp (-2 * (n : ℝ) * t₁) :=
    Real.exp_strictMono (by nlinarith)
  exact mul_lt_mul_of_pos_right hexp_lt hE_pos

/-- **Positive stationary witness.** The identity map on any `C²` Riemannian manifold `M` (in
particular, on the round sphere `S^n`) defines a stationary harmonic map heat flow on any time
set `s`. -/
theorem isHarmonicMapHeatFlowOn_id_const_time
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] (s : Set ℝ) :
    IsHarmonicMapHeatFlowOn I I (fun (_ : ℝ) (x : M) ↦ x) s :=
  isHarmonicMapHeatFlowOn_const_time_of_isHarmonicMap (isHarmonicMap_id (I := I) (M := M)) s

/-- **Negative witness.** The stationary quadratic map `(t, x) ↦ x²` fails to solve the harmonic
map heat flow on any nonempty time set `s ⊆ ℝ`. -/
theorem not_isHarmonicMapHeatFlowOn_sq_const_time {s : Set ℝ} (hs : s.Nonempty) :
    ¬ IsHarmonicMapHeatFlowOn 𝓘(ℝ) 𝓘(ℝ) (fun (_ : ℝ) (t : ℝ) ↦ t ^ 2) s := by
  rw [isHarmonicMapHeatFlowOn_const_time_iff hs]
  exact not_isHarmonicMap_and_not_isHarmonicMorphism_sq_real.2.1

end Witnesses

end PaperLib.CurvatureFlows
