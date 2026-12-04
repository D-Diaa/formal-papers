/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.SphericalFourthMoments
public import PaperLib.Geometry.Riemannian.ImmersionGaussEquation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Extrinsic Submanifold Identities, Petrunin's Gauss Formula, and Average Mean Curvature

This module develops extrinsic submanifold identities for smooth maps and isometric immersions
`f : M → F` from a finite-dimensional smooth manifold `(M, I)` into a finite-dimensional real
inner product space `F`, under standard Lean axioms:

1. **Canonical induced Euclidean Riemannian metric**: `inducedEuclideanMetric`, pulling back the
   standard Riemannian metric of `F` along an immersion `f : M → F`.
2. **Spherical mean squared normal curvature**: `meanSqNormalCurvature`, the spherical average of
   `‖II_x(u, u)‖²` over the unit tangent sphere under `TauCeti.Probability.uniformSphereMeasure`,
   together with nonnegativity, continuity, integrability, and an extremal unit direction theorem.
3. **Petrunin's Gauss formula**: `scalarCurvature_eq_gauss_meanSqNormalCurvature`, expressing scalar
   curvature via the squared mean curvature norm and `meanSqNormalCurvature`.
4. **Half-squared-norm Laplacian and exponential identities**: exact formulas for `Δ(‖f‖² / 2)`,
   `‖∇(‖f‖² / 2)‖²`, and `Δ(exp(-k ‖f‖² / 2))`.
5. **Burago–Zalgaller / Fáry average mean curvature bounds**: integrated and pointwise lower bounds
   on `‖H‖` and `‖H‖²` for immersions into the closed unit ball or unit sphere.
6. **Geodesic ambient velocity and acceleration**: for any unit-speed geodesic `γ`, `f ∘ γ` is a
   unit-speed `C²` curve in `F` with acceleration `(f ∘ γ)''(t) = II_{γ(t)}(γ'(t), γ'(t))`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Metric Module Set
open TauCeti TauCeti.Manifold TauCeti.Probability
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Induced Euclidean Riemannian metric -/

section InducedEuclideanMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The canonical smooth (`C^∞`) Riemannian metric on `M` induced by pulling back the standard
Euclidean metric of `F` along a smooth immersion `f : M → F`. -/
def inducedEuclideanMetric (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x : M, Injective (mfderiv I 𝓘(ℝ, F) f x)) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  ((riemannianMetricVectorSpace (F := F)).ofLE le_top).pullback f (hf.of_le (by simp)) hinj

/-- The induced Euclidean metric evaluates on tangent vectors `v, w` as the ambient inner product
`⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℝ`. -/
@[simp]
theorem inducedEuclideanMetric_inner {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x : M, Injective (mfderiv I 𝓘(ℝ, F) f x))
    (x : M) (v w : TangentSpace I x) :
    (inducedEuclideanMetric I f hf hinj).inner x v w =
      inner ℝ (mvfderiv I f x v) (mvfderiv I f x w) := by
  rw [inducedEuclideanMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_apply_eq_mfderiv_apply]
  rfl

/-- Under the induced Euclidean metric installed as the `RiemannianBundle` instance on `M`, `f` is
an isometric immersion. -/
theorem isIsometricImmersion_inducedEuclideanMetric {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hinj : ∀ x : M, Injective (mfderiv I 𝓘(ℝ, F) f x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(inducedEuclideanMetric I f hf hinj).toRiemannianMetric⟩
    ∀ y (v w : TangentSpace I y), inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w) := by
  intro _ y v w
  rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle, inducedEuclideanMetric_inner]

end InducedEuclideanMetric

/-! ### 2. Spherical average of squared normal curvature -/

section MeanSqNormalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The spherical mean squared normal curvature `Ж(x)` of `f : M → F` at `x : M`, defined as the
average of `‖II_x(u, u)‖²` over the unit tangent sphere `S(0, 1) ⊆ T_x M` with respect to the
uniform spherical probability measure. -/
def meanSqNormalCurvature (f : M → F) (x : M) : ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  let _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  ∫ u : Metric.sphere (0 : TangentSpace I x) 1,
    ‖immersionSecondFundamentalForm I f x (u : TangentSpace I x)
        (u : TangentSpace I x)‖ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (TangentSpace I x)

/-- Defining integral formula for `RiemannianGeometry.meanSqNormalCurvature`. -/
theorem meanSqNormalCurvature_def (f : M → F) (x : M) :
    let _ : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
    let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
    let _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
    meanSqNormalCurvature I f x =
      ∫ u : Metric.sphere (0 : TangentSpace I x) 1,
        ‖immersionSecondFundamentalForm I f x (u : TangentSpace I x)
            (u : TangentSpace I x)‖ ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (TangentSpace I x) := by
  rfl

/-- `meanSqNormalCurvature I f x` is always nonnegative. -/
theorem meanSqNormalCurvature_nonneg (f : M → F) (x : M) :
    0 ≤ meanSqNormalCurvature I f x := by
  dsimp only [meanSqNormalCurvature]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Existence of a unit tangent vector achieving at least `√(Ж(x))` normal curvature norm. -/
theorem exists_unit_norm_secondFundamentalForm_ge_sqrt_meanSqNormalCurvature [Nontrivial E]
    (f : M → F) (x : M) :
    ∃ u : Metric.sphere (0 : TangentSpace I x) 1,
      √(meanSqNormalCurvature I f x) ≤
        ‖immersionSecondFundamentalForm I f x (u : TangentSpace I x)
          (u : TangentSpace I x)‖ := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  let _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have hnt : Nontrivial (TangentSpace I x) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_tangentSpace, Module.finrank_pos_iff]
    infer_instance
  obtain ⟨u, hu⟩ := TauCeti.Probability.exists_sphere_norm_sq_bilin_ge_integral
    (immersionSecondFundamentalForm I f x)
  refine ⟨u, ?_⟩
  rw [← meanSqNormalCurvature_def] at hu
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hu⟩

private lemma meanSqNormalCurvature_eq_of_orthonormalBasis
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) * meanSqNormalCurvature I f x =
      ‖immersionMeanCurvature I f x‖ ^ 2 +
        2 * ∑ i, ∑ j,
          ‖immersionSecondFundamentalForm I f x (b i) (b j)‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  let _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := finrank_tangentSpace x
  have hf2 : ContMDiffAt I 𝓘(ℝ, F) 2 f x := (hf x).of_le (by simp)
  have h4 := TauCeti.Probability.integral_norm_sq_bilin_uniformSphereMeasure b
    (immersionSecondFundamentalForm I f x)
    (immersionSecondFundamentalForm_symm hf2)
  rw [hfin, ← meanSqNormalCurvature_def I f x,
    ← immersionMeanCurvature_eq_sum b] at h4
  exact h4

private lemma meanSqNormalCurvature_eq_zero_of_finrank_eq_zero
    (hdim : Module.finrank ℝ E = 0) (f : M → F) (x : M) :
    meanSqNormalCurvature I f x = 0 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  let _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have hsub : Subsingleton (TangentSpace I x) := by
    rw [← Module.finrank_zero_iff (R := ℝ), finrank_tangentSpace]
    exact hdim
  have hempty : IsEmpty (Metric.sphere (0 : TangentSpace I x) 1) := by
    refine ⟨fun u ↦ ?_⟩
    have h1 := mem_sphere_zero_iff_norm.mp u.2
    have h0 : (u : TangentSpace I x) = 0 := Subsingleton.elim _ _
    simp [h0] at h1
  dsimp only [meanSqNormalCurvature]
  exact integral_of_isEmpty

private lemma continuousOn_sum_finset {ι α : Type*} [TopologicalSpace α]
    {β : Type*} [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) {g : ι → α → β} {U : Set α} (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, g i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | @insert i s hi ih =>
    have hg_tail : ∀ j ∈ s, ContinuousOn (g j) U := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hstep := (hg i (Finset.mem_insert_self i s)).add (ih hg_tail)
    refine hstep.congr fun y _ ↦ ?_
    simp [Finset.sum_insert hi]

private lemma continuous_secondFundamentalForm_eval
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {X Y : Π y : M, TangentSpace I y} {U : Set M} (hU : IsOpen U)
    (hX : ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (X y)) U)
    (hY : ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (Y y)) U) :
    ContinuousOn
      (fun y ↦ immersionSecondFundamentalForm I f y (X y) (Y y)) U := by
  have hYd : ∀ y ∈ U, MDiffAt (T% Y) y := fun y hy ↦
    ((hY.mdifferentiableOn one_ne_zero) y hy).mdifferentiableAt (hU.mem_nhds hy)
  have hsplit : Set.EqOn
      (fun y ↦ immersionSecondFundamentalForm I f y (X y) (Y y))
      (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I f z (Y z)) y (X y) -
        mvfderiv I f y (CovariantDerivative.leviCivitaConnection I M Y y (X y))) U := by
    intro y hy
    exact immersionSecondFundamentalForm_apply_of_mdifferentiableAt
      ((hf y).of_le (by simp)) (X y) (hYd y hy)
  have hf_mv : ContMDiff I.tangent 𝓘(ℝ, F) 2
      (fun p : TangentBundle I M ↦ mvfderiv I f p.1 p.2) :=
    hf.contMDiff_mvfderiv_apply (m := 2) (by simp)
  have hDY : ContMDiffOn I 𝓘(ℝ, F) 1 (fun y ↦ mvfderiv I f y (Y y)) U :=
    hf.contMDiffOn.contMDiffOn_mvfderiv_apply hU hY (by simp)
  have hterm1 : ContMDiffOn I 𝓘(ℝ, F) 0
      (fun y ↦ mvfderiv I (fun z ↦ mvfderiv I f z (Y z)) y (X y)) U :=
    hDY.contMDiffOn_mvfderiv_apply hU (hX.of_le (by simp)) (by simp)
  have hconn : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (CovariantDerivative.leviCivitaConnection I M Y y))
      U :=
    CovariantDerivative.contMDiffOn_leviCivitaConnection (n := 0) (m := ∞) (k := ∞)
      hU (by simp) (by simp) hY
  have hconn_sec : ContMDiffOn I I.tangent 0
      (fun y ↦ TotalSpace.mk' E y (CovariantDerivative.leviCivitaConnection I M Y y (X y))) U :=
    hconn.clm_bundle_apply (hX.of_le (by simp))
  have hterm2 : ContMDiffOn I 𝓘(ℝ, F) 0
      (fun y ↦ mvfderiv I f y (CovariantDerivative.leviCivitaConnection I M Y y (X y))) U :=
    (hf_mv.of_le (by simp)).comp_contMDiffOn hconn_sec
  exact (hterm1.sub hterm2).continuousOn.congr hsplit

private lemma continuous_manifoldMeanCurvature
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    Continuous (fun x ↦ immersionMeanCurvature I f x) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x₀
  let tr := trivializationAt E (TangentSpace I) x₀
  let c := Module.finBasis ℝ E
  let X : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun i y ↦
    if hy : y ∈ tr.baseSet then tr.orthonormalBasis c ⟨y, hy⟩ i else 0
  have hX (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (X i y)) tr.baseSet :=
    (tr.contMDiffOn_orthonormalBasis (n := ∞) c i).of_le (by simp)
  have hHeq : Set.EqOn (fun y ↦ immersionMeanCurvature I f y)
      (fun y ↦ ∑ i, immersionSecondFundamentalForm I f y (X i y) (X i y))
      tr.baseSet := by
    intro y hy
    dsimp only
    rw [immersionMeanCurvature_eq_sum (tr.orthonormalBasis c ⟨y, hy⟩)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [X, hy]
  have hcont_sum : ContinuousOn
      (fun y ↦ ∑ i, immersionSecondFundamentalForm I f y (X i y) (X i y))
      tr.baseSet :=
    continuousOn_sum_finset Finset.univ fun i _ ↦
      continuous_secondFundamentalForm_eval I hf tr.open_baseSet (hX i) (hX i)
  exact (hcont_sum.congr hHeq).continuousAt
    (tr.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀))

/-- On a smooth manifold `M`, `meanSqNormalCurvature I f` is continuous for every smooth map
`f : M → F`. -/
theorem continuous_meanSqNormalCurvature {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    Continuous (meanSqNormalCurvature I f) := by
  classical
  by_cases hdim : Module.finrank ℝ E = 0
  · have hzero : meanSqNormalCurvature I f = fun _ ↦ (0 : ℝ) :=
      funext (meanSqNormalCurvature_eq_zero_of_finrank_eq_zero I hdim f)
    rw [hzero]
    exact continuous_const
  · have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim
    have hc_ne : (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) ≠ 0 := by
      positivity
    rw [continuous_iff_continuousAt]
    intro x₀
    let e := trivializationAt E (TangentSpace I) x₀
    let c := Module.finBasis ℝ E
    let X : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun i y ↦
      if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ i else 0
    have hX (i : Fin (Module.finrank ℝ E)) :
        ContMDiffOn I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (X i y)) e.baseSet :=
      (e.contMDiffOn_orthonormalBasis (n := ∞) c i).of_le (by simp)
    have hII (i j : Fin (Module.finrank ℝ E)) :
        ContinuousOn (fun y ↦ ‖immersionSecondFundamentalForm I f y
          (X i y) (X j y)‖ ^ 2) e.baseSet :=
      ((continuous_secondFundamentalForm_eval I hf e.open_baseSet (hX i) (hX j)).norm).pow 2
    have hH : ContinuousOn (fun y ↦ ‖immersionMeanCurvature I f y‖ ^ 2)
        e.baseSet :=
      ((continuous_manifoldMeanCurvature I hf).norm.pow 2).continuousOn
    let c4 : ℝ := ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2))⁻¹
    have hcont_expr : ContinuousOn
        (fun y ↦ c4 * (‖immersionMeanCurvature I f y‖ ^ 2 +
          2 * ∑ i, ∑ j, ‖immersionSecondFundamentalForm I f y
            (X i y) (X j y)‖ ^ 2)) e.baseSet :=
      continuousOn_const.mul (hH.add (continuousOn_const.mul
        (continuousOn_sum_finset Finset.univ fun i _ ↦
          continuousOn_sum_finset Finset.univ fun j _ ↦ hII i j)))
    have hagree : Set.EqOn (meanSqNormalCurvature I f)
        (fun y ↦ c4 * (‖immersionMeanCurvature I f y‖ ^ 2 +
          2 * ∑ i, ∑ j, ‖immersionSecondFundamentalForm I f y
            (X i y) (X j y)‖ ^ 2)) e.baseSet := by
      intro y hy
      have hid := meanSqNormalCurvature_eq_of_orthonormalBasis I hf y (e.orthonormalBasis c ⟨y, hy⟩)
      have hid' : (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
          meanSqNormalCurvature I f y =
          ‖immersionMeanCurvature I f y‖ ^ 2 +
            2 * ∑ i, ∑ j, ‖immersionSecondFundamentalForm I f y
              (X i y) (X j y)‖ ^ 2 := by
        convert hid using 3
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [X, hy]
      calc
        meanSqNormalCurvature I f y = c4 * ((Module.finrank ℝ E : ℝ) *
            ((Module.finrank ℝ E : ℝ) + 2) * meanSqNormalCurvature I f y) := by
          dsimp only [c4]
          field_simp [hc_ne]
        _ = _ := by rw [hid']
    exact (hcont_expr.congr hagree).continuousAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀))

/-- On a compact manifold `M`, `meanSqNormalCurvature I f` is integrable against the Riemannian
volume measure for every smooth map `f : M → F`. -/
theorem integrable_meanSqNormalCurvature [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    Integrable (meanSqNormalCurvature I f) (TauCeti.riemannianVolume I M) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact (continuous_meanSqNormalCurvature I hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end MeanSqNormalCurvature

/-! ### 3. Petrunin's Gauss scalar-curvature formula -/

section GaussFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Petrunin's Gauss formula.** For a smooth isometric immersion `f : M → F`, the scalar
curvature of `M` satisfies
`Sc(x) = (3 / 2) * ‖H(x)‖² - (n * (n + 2) / 2) * Ж(x)`,
where `n = finrank ℝ E`, `H(x)` is the mean curvature vector, and `Ж(x)` is the spherical average
of the squared normal curvature. -/
theorem scalarCurvature_eq_gauss_meanSqNormalCurvature
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w))
    (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x =
      (3 / 2 : ℝ) * ‖immersionMeanCurvature I f x‖ ^ 2 -
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) / 2 *
          meanSqNormalCurvature I f x := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hgauss := scalarCurvature_eq_gauss_immersion hf hg x b
  have hmom := meanSqNormalCurvature_eq_of_orthonormalBasis I hf x b
  linarith

end GaussFormula

/-! ### 4. Half-squared-norm Laplacian, gradient, and exponential formula -/

section HalfNormSqLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_half_norm_sq {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) := by
  have hnorm_sq : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖f y‖ ^ 2) :=
    (contDiff_norm_sq ℝ (E := F) (n := ω)).of_le (by simp) |>.comp_contMDiff hf
  exact contMDiff_const.mul hnorm_sq

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma mvfderiv_half_norm_sq_apply {f : M → F} {y : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f y) (v : TangentSpace I y) :
    mvfderiv I (fun z ↦ (1 / 2 : ℝ) * ‖f z‖ ^ 2) y v = inner ℝ (f y) (mvfderiv I f y v) := by
  have hfd : HasFDerivAt (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ (f y)) (f y) := by
    convert (hasStrictFDerivAt_norm_sq (f y)).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    ext w
    simp
  have hcomp : mvfderiv I (fun z ↦ (1 / 2 : ℝ) * ‖f z‖ ^ 2) y v =
      fderiv ℝ (fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (f y) (mvfderiv I f y v) :=
    TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := f)
      (φ := fun z : F ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) hfd.differentiableAt hf v
  rw [hcomp, hfd.fderiv, innerSL_apply_apply]

/-- For a smooth map `f : M → F` satisfying `⟪v, w⟫ = ⟪df_y v, df_y w⟫`, the Laplace–Beltrami
operator of `y ↦ (1 / 2) * ‖f y‖²` equals `finrank ℝ E + ⟪H(x), f(x)⟫`. -/
theorem laplaceBeltrami_half_norm_sq
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w))
    (x : M) :
    TauCeti.Manifold.laplaceBeltrami I (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) x =
      (Module.finrank ℝ E : ℝ) +
        inner ℝ (immersionMeanCurvature I f x) (f x) := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf2 : ∀ y, ContMDiffAt I 𝓘(ℝ, F) 2 f y := fun y ↦ (hf y).of_le (by simp)
  have hfun2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) :=
    (contMDiff_half_norm_sq I hf).of_le (by simp)
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I _ x b]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      TauCeti.Manifold.hessian I (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) x (b i) (b i) =
        1 + inner ℝ (immersionSecondFundamentalForm I f x (b i) (b i)) (f x)
          := by
    let V : Π y : M, TangentSpace I y := extend E (b i)
    have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E (b i)
    have hb_eq : V x = b i := extend_apply_self E (b i)
    have hess := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x (hfun2 x) V V hV
    rw [hb_eq] at hess
    have hinner_fun : (fun y ↦ mvfderiv I (fun z ↦ (1 / 2 : ℝ) * ‖f z‖ ^ 2) y (V y)) =
        fun y ↦ inner ℝ (f y) (mvfderiv I f y (V y)) :=
      funext fun y ↦ mvfderiv_half_norm_sq_apply I ((hf2 y).mdifferentiableAt (by norm_num)) (V y)
    have hd_f : MDiffAt f x := (hf2 x).mdifferentiableAt (by norm_num)
    have hd_dV : MDiffAt (fun y ↦ mvfderiv I f y (V y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf2 x) le_rfl hV
    have hderiv_in := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hd_f hd_dV (b i)
    have hgauss := mvfderiv_mvfderiv_eq_add_immersionSecondFundamentalForm
      (hf2 x) V hV
    rw [hb_eq] at hgauss
    have hgrad_sub : mvfderiv I (fun z ↦ (1 / 2 : ℝ) * ‖f z‖ ^ 2) x
        (CovariantDerivative.leviCivitaConnection I M V x (b i)) =
        inner ℝ (f x) (mvfderiv I f x (CovariantDerivative.leviCivitaConnection I M V x (b i))) :=
      mvfderiv_half_norm_sq_apply I hd_f _
    rw [hess, hinner_fun, hderiv_in, hgauss, hgrad_sub, hb_eq, inner_add_right,
      ← hg x (b i) (b i), real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
      real_inner_comm (f x)]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    finrank_tangentSpace, nsmul_eq_mul, mul_one, ← sum_inner,
    ← immersionMeanCurvature_eq_sum b]

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Helper instance showing the range of `mvfderiv I f x` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_range_mvfderiv (f : M → F) (x : M) :
    (LinearMap.range (mvfderiv I f x).toLinearMap).HasOrthogonalProjection := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let _ : FiniteDimensional ℝ (LinearMap.range (mvfderiv I f x).toLinearMap) :=
    LinearMap.finiteDimensional_range _
  let _ : CompleteSpace (LinearMap.range (mvfderiv I f x).toLinearMap) :=
    FiniteDimensional.completeSpace ℝ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The squared Riemannian gradient norm of `y ↦ (1 / 2) * ‖f y‖²` equals the squared norm of
the tangential projection of `f x`, and `‖f x‖²` splits orthogonally into its tangential and
normal parts. -/
theorem norm_sq_mgradient_half_norm_sq
    {f : M → F} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w =
      inner ℝ (mvfderiv I f y v) (mvfderiv I f y w)) :
    let _ : (LinearMap.range (mvfderiv I f x).toLinearMap).HasOrthogonalProjection :=
      hasOrthogonalProjection_range_mvfderiv I f x
    ‖TauCeti.Manifold.mgradient I (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) x‖ ^ 2 =
        ‖(LinearMap.range (mvfderiv I f x).toLinearMap).starProjection (f x)‖ ^ 2 ∧
      ‖f x‖ ^ 2 =
        ‖(LinearMap.range (mvfderiv I f x).toLinearMap).starProjection (f x)‖ ^ 2 +
          ‖(LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ.starProjection (f x)‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
  let _ : (LinearMap.range (mvfderiv I f x).toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_range_mvfderiv I f x
  let S := LinearMap.range (mvfderiv I f x).toLinearMap
  have hpyth : ‖f x‖ ^ 2 = ‖S.starProjection (f x)‖ ^ 2 + ‖Sᗮ.starProjection (f x)‖ ^ 2 :=
    S.norm_sq_eq_add_norm_sq_starProjection (f x)
  refine ⟨?_, hpyth⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let c : Fin (Module.finrank ℝ (TangentSpace I x)) → F := fun i ↦ mvfderiv I f x (b i)
  have hc_orth : Orthonormal ℝ c := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (mvfderiv I f x (b i)) (mvfderiv I f x (b j)) = if i = j then 1 else 0
    rw [← hg x (b i) (b j)]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  have hspan : S = Submodule.span ℝ (Set.range c) := by
    ext z
    simp only [S, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨fun i ↦ b.repr v i, ?_⟩
      conv_rhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, c]
    · rintro ⟨a, rfl⟩
      exact ⟨∑ i, a i • b i, by simp only [map_sum, map_smul, c]⟩
  have hc_mem (i : Fin (Module.finrank ℝ (TangentSpace I x))) : c i ∈ S := by
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  let bS_vec : Fin (Module.finrank ℝ (TangentSpace I x)) → S := fun i ↦ ⟨c i, hc_mem i⟩
  have hbS_orth : Orthonormal ℝ bS_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp hc_orth) i j
  have hbS_span : ⊤ ≤ Submodule.span ℝ (Set.range bS_vec) := by
    intro v _
    have hv : (v : F) ∈ Submodule.span ℝ (Set.range c) := hspan ▸ v.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨a, ha⟩ := hv
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨a, Subtype.ext (by simpa [bS_vec] using ha)⟩
  let bS : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ S :=
    OrthonormalBasis.mk hbS_orth hbS_span
  have hproj_norm : ‖S.starProjection (f x)‖ ^ 2 =
    ∑ i, inner ℝ (mvfderiv I f x (b i)) (f x) ^ 2 := by
    have hp := bS.orthogonalProjectionOnto_apply_eq_sum (f x)
    have hsum : S.starProjection (f x) = ∑ i, inner ℝ (c i) (f x) • c i := by
      rw [Submodule.starProjection_apply, hp, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [bS, bS_vec]
    rw [hsum, ← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    have horth := orthonormal_iff_ite.mp hc_orth
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      c]
    ring
  have hgrad_norm : ‖TauCeti.Manifold.mgradient I (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) x‖ ^ 2 =
      ∑ i, inner ℝ (mvfderiv I f x (b i)) (f x) ^ 2 := by
    rw [← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm _ (b i), TauCeti.Manifold.inner_mgradient,
      mvfderiv_half_norm_sq_apply I hf (b i), real_inner_comm]
  rw [hgrad_norm, hproj_norm]

/-- For a `C²` isometric immersion `f : M → F`, the mean curvature vector `H(x)` is orthogonal to
the tangent image `range(df_x)`, whence `⟪H(x), w⟫² ≤ ‖H(x)‖² * (‖w‖² - ‖P_T(w)‖²)` for every
ambient vector `w : F`. -/
theorem inner_immersionMeanCurvature_sq_le
    {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w =
      inner ℝ (mvfderiv I f y v) (mvfderiv I f y w))
    (w : F) :
    let _ : (LinearMap.range (mvfderiv I f x).toLinearMap).HasOrthogonalProjection :=
      hasOrthogonalProjection_range_mvfderiv I f x
    inner ℝ (immersionMeanCurvature I f x) w ^ 2 ≤
      ‖immersionMeanCurvature I f x‖ ^ 2 *
        (‖w‖ ^ 2 - ‖(LinearMap.range (mvfderiv I f x).toLinearMap).starProjection w‖ ^ 2) := by
  let _ : (LinearMap.range (mvfderiv I f x).toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_range_mvfderiv I f x
  let S := LinearMap.range (mvfderiv I f x).toLinearMap
  have hH_orth : immersionMeanCurvature I f x ∈ Sᗮ :=
    immersionMeanCurvature_mem_orthogonal hf hg
  have hzero :
      inner ℝ (immersionMeanCurvature I f x) (S.starProjection w) = 0 := by
    rw [real_inner_comm]
    exact hH_orth _ (S.starProjection_apply_mem w)
  have hsplit : w = S.starProjection w + Sᗮ.starProjection w :=
    (S.starProjection_add_starProjection_orthogonal w).symm
  have hinner_eq : inner ℝ (immersionMeanCurvature I f x) w =
      inner ℝ (immersionMeanCurvature I f x) (Sᗮ.starProjection w) := by
    conv_lhs => rw [hsplit]
    rw [inner_add_right, hzero, zero_add]
  have hcs : inner ℝ (immersionMeanCurvature I f x) (Sᗮ.starProjection w) ^ 2 ≤
      ‖immersionMeanCurvature I f x‖ ^ 2 * ‖Sᗮ.starProjection w‖ ^ 2 := by
    have habs := abs_real_inner_le_norm (immersionMeanCurvature I f x)
      (Sᗮ.starProjection w)
    have hsq :
        |inner ℝ (immersionMeanCurvature I f x) (Sᗮ.starProjection w)| ^ 2 ≤
          (‖immersionMeanCurvature I f x‖ * ‖Sᗮ.starProjection w‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [sq_abs, mul_pow] using hsq
  have hpyth : ‖w‖ ^ 2 = ‖S.starProjection w‖ ^ 2 + ‖Sᗮ.starProjection w‖ ^ 2 :=
    S.norm_sq_eq_add_norm_sq_starProjection w
  have hnorm_orth : ‖Sᗮ.starProjection w‖ ^ 2 = ‖w‖ ^ 2 - ‖S.starProjection w‖ ^ 2 := by linarith
  dsimp only
  change inner ℝ (immersionMeanCurvature I f x) w ^ 2 ≤
    ‖immersionMeanCurvature I f x‖ ^ 2 * (‖w‖ ^ 2 - ‖S.starProjection w‖ ^ 2)
  rw [hinner_eq, ← hnorm_orth]
  exact hcs

/-- Exact formula for the Laplace–Beltrami operator of `u y = Real.exp (-(k / 2) * ‖f y‖²)`. -/
theorem laplaceBeltrami_exp_neg_half_norm_sq
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w))
    (k : ℝ) (x : M) :
    let _ : (LinearMap.range (mvfderiv I f x).toLinearMap).HasOrthogonalProjection :=
      hasOrthogonalProjection_range_mvfderiv I f x
    let u : M → ℝ := fun y ↦ Real.exp (-(k / 2) * ‖f y‖ ^ 2)
    TauCeti.Manifold.laplaceBeltrami I u x =
      u x * (-k * inner ℝ (immersionMeanCurvature I f x) (f x) -
        k * (Module.finrank ℝ E : ℝ) +
        k ^ 2 * ‖(LinearMap.range (mvfderiv I f x).toLinearMap).starProjection (f x)‖ ^ 2) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : (LinearMap.range (mvfderiv I f x).toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_range_mvfderiv I f x
  let g : M → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2
  let h : ℝ → ℝ := fun t ↦ Real.exp (-k * t)
  have hu_eq : (fun y ↦ Real.exp (-(k / 2) * ‖f y‖ ^ 2)) = h ∘ g := by
    funext y
    dsimp only [Function.comp_apply, h, g]
    ring_nf
  have hh_cont : ContDiffOn ℝ 2 h Set.univ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hg_cont : ContMDiff I 𝓘(ℝ) 2 g := (contMDiff_half_norm_sq I hf).of_le (by simp)
  have hdh : ∀ t : ℝ, deriv h t = -k * Real.exp (-k * t) := fun t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-k * s)) (Real.exp (-k * t) * (-k * 1)) t :=
      (hasDerivAt_id t |>.const_mul (-k)).exp
    simpa [mul_comm, h] using hd.deriv
  have hddh : deriv (deriv h) (g x) = k ^ 2 * Real.exp (-k * g x) := by
    have hfn : deriv h = fun t ↦ -k * Real.exp (-k * t) := funext hdh
    rw [hfn]
    have hd : HasDerivAt (fun s : ℝ ↦ -k * Real.exp (-k * s))
        (-k * (Real.exp (-k * g x) * (-k * 1))) (g x) :=
      ((hasDerivAt_id (g x) |>.const_mul (-k)).exp).const_mul (-k)
    convert hd.deriv using 1
    ring
  have hlap := TauCeti.Manifold.laplaceBeltrami_comp I isOpen_univ hh_cont hg_cont
    (fun _ ↦ Set.mem_univ _) x
  have hgrad := (norm_sq_mgradient_half_norm_sq I
    ((hf x).mdifferentiableAt (by simp)) hg).1
  have hlap_g := laplaceBeltrami_half_norm_sq I hf hg x
  dsimp only
  rw [hu_eq, hlap, hdh (g x), hddh, hgrad, hlap_g]
  have hexp_eq : Real.exp (-k * g x) = Real.exp (-(k / 2) * ‖f x‖ ^ 2) := by
    dsimp only [g]
    ring_nf
  rw [hexp_eq]
  ring

end HalfNormSqLaplacian

/-! ### 5. Burago–Zalgaller / Fáry average mean curvature and sphere inequalities -/

section AverageMeanCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Integrated divergence identity for the position vector: on a compact boundaryless Riemannian
manifold smoothly and isometrically immersed in `F`,
`∫ ⟪H(x), f(x)⟫ dV = -n · Vol(M)`. -/
theorem integral_inner_meanCurvature_eq_neg_finrank_mul_volume
    [MeasurableSpace M] [BorelSpace M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w =
      inner ℝ (mvfderiv I f y v) (mvfderiv I f y w)) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ∫ x, inner ℝ (immersionMeanCurvature I f x) (f x)
        ∂TauCeti.riemannianVolume I M =
      -(Module.finrank ℝ E : ℝ) * (TauCeti.riemannianVolume I M Set.univ).toReal := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mpr inferInstance
  let φ : M → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2
  have hφ : ContMDiff I 𝓘(ℝ) 2 φ := (contMDiff_half_norm_sq I hf).of_le (by simp)
  have hzero : ∫ x, TauCeti.Manifold.laplaceBeltrami I φ x ∂TauCeti.riemannianVolume I M = 0 :=
    TauCeti.Manifold.integral_laplaceBeltrami_eq_zero hφ (HasCompactSupport.of_compactSpace _)
  have hpt : (fun x ↦ TauCeti.Manifold.laplaceBeltrami I φ x) =
      fun x ↦ (Module.finrank ℝ E : ℝ) +
        inner ℝ (immersionMeanCurvature I f x) (f x) :=
    funext (laplaceBeltrami_half_norm_sq I hf hg)
  have hcont_lap : Continuous (TauCeti.Manifold.laplaceBeltrami I φ) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hφ
  have hint_lap : Integrable (TauCeti.Manifold.laplaceBeltrami I φ)
      (TauCeti.riemannianVolume I M) :=
    hcont_lap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sum : Integrable
      (fun x ↦ (Module.finrank ℝ E : ℝ) +
        inner ℝ (immersionMeanCurvature I f x) (f x))
      (TauCeti.riemannianVolume I M) := by
    rwa [← hpt]
  have hint_inner : Integrable
      (fun x ↦ inner ℝ (immersionMeanCurvature I f x) (f x))
      (TauCeti.riemannianVolume I M) :=
    (hint_sum.sub (integrable_const (Module.finrank ℝ E : ℝ))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [hpt, integral_add (integrable_const _) hint_inner, integral_const, smul_eq_mul,
    measureReal_def] at hzero
  linarith

/-- **Burago–Zalgaller / Fáry inequality ($L^1$ form).** If `f : M → F` is a smooth isometric
immersion of a compact boundaryless manifold into the closed unit ball `‖f x‖ ≤ 1`, then
`n · Vol(M) ≤ ∫ ‖H‖ dV`. -/
theorem finrank_mul_volume_le_integral_norm_meanCurvature
    [MeasurableSpace M] [BorelSpace M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w))
    (hball : ∀ x : M, ‖f x‖ ≤ 1) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    (Module.finrank ℝ E : ℝ) * (TauCeti.riemannianVolume I M Set.univ).toReal ≤
      ∫ x, ‖immersionMeanCurvature I f x‖ ∂TauCeti.riemannianVolume I M := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mpr inferInstance
  have hid := integral_inner_meanCurvature_eq_neg_finrank_mul_volume I hf hg
  have hcont_H : Continuous (fun x ↦ immersionMeanCurvature I f x) :=
    continuous_manifoldMeanCurvature I hf
  have hint_H : Integrable (fun x ↦ ‖immersionMeanCurvature I f x‖)
      (TauCeti.riemannianVolume I M) :=
    hcont_H.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x : M, -inner ℝ (immersionMeanCurvature I f x) (f x) ≤
      ‖immersionMeanCurvature I f x‖ := fun x ↦ by
    calc
      -inner ℝ (immersionMeanCurvature I f x) (f x) =
          inner ℝ (-immersionMeanCurvature I f x) (f x) :=
        (inner_neg_left _ _).symm
      _ ≤ ‖-immersionMeanCurvature I f x‖ * ‖f x‖ :=
          real_inner_le_norm _ _
      _ = ‖immersionMeanCurvature I f x‖ * ‖f x‖ := by rw [norm_neg]
      _ ≤ ‖immersionMeanCurvature I f x‖ * 1 :=
          mul_le_mul_of_nonneg_left (hball x) (norm_nonneg _)
      _ = ‖immersionMeanCurvature I f x‖ := mul_one _
  have hint_neg : Integrable
      (fun x ↦ -inner ℝ (immersionMeanCurvature I f x) (f x))
      (TauCeti.riemannianVolume I M) := by
    have hlap : Continuous (fun x ↦ TauCeti.Manifold.laplaceBeltrami I
        (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) x) :=
      TauCeti.Manifold.continuous_laplaceBeltrami ((contMDiff_half_norm_sq I hf).of_le (by simp))
    have hlap_int : Integrable (fun x ↦ TauCeti.Manifold.laplaceBeltrami I
        (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) x) (TauCeti.riemannianVolume I M) :=
      hlap.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlap_eq : (fun x ↦ TauCeti.Manifold.laplaceBeltrami I
        (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) x) =
        fun x ↦ (Module.finrank ℝ E : ℝ) +
          inner ℝ (immersionMeanCurvature I f x) (f x) :=
      funext (laplaceBeltrami_half_norm_sq I hf hg)
    rw [hlap_eq] at hlap_int
    exact ((hlap_int.sub (integrable_const (Module.finrank ℝ E : ℝ))).neg).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hmono := integral_mono hint_neg hint_H hpt
  rw [integral_neg, hid] at hmono
  linarith

/-- **Burago–Zalgaller / Fáry inequality ($L^2$ form).** If `f : M → F` is a smooth isometric
immersion of a compact boundaryless manifold into the closed unit ball `‖f x‖ ≤ 1`, then
`n² · Vol(M) ≤ ∫ ‖H‖² dV`. -/
theorem finrank_sq_mul_volume_le_integral_norm_sq_meanCurvature
    [MeasurableSpace M] [BorelSpace M]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w))
    (hball : ∀ x : M, ‖f x‖ ≤ 1) :
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    (Module.finrank ℝ E : ℝ) ^ 2 * (TauCeti.riemannianVolume I M Set.univ).toReal ≤
      ∫ x, ‖immersionMeanCurvature I f x‖ ^ 2
        ∂TauCeti.riemannianVolume I M := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have _ : IsFiniteMeasure (TauCeti.riemannianVolume I M) :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mpr inferInstance
  have hl1 := finrank_mul_volume_le_integral_norm_meanCurvature I hf hg hball
  have hcont_H : Continuous (fun x ↦ immersionMeanCurvature I f x) :=
    continuous_manifoldMeanCurvature I hf
  have hint_norm : Integrable (fun x ↦ ‖immersionMeanCurvature I f x‖)
      (TauCeti.riemannianVolume I M) :=
    hcont_H.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_sq : Integrable (fun x ↦ ‖immersionMeanCurvature I f x‖ ^ 2)
      (TauCeti.riemannianVolume I M) :=
    (hcont_H.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x : M, 2 * (Module.finrank ℝ E : ℝ) *
        ‖immersionMeanCurvature I f x‖ - (Module.finrank ℝ E : ℝ) ^ 2 ≤
      ‖immersionMeanCurvature I f x‖ ^ 2 := fun x ↦ by
    have hsq : 0 ≤ (‖immersionMeanCurvature I f x‖ -
        (Module.finrank ℝ E : ℝ)) ^ 2 := sq_nonneg _
    linarith
  have hint_lhs : Integrable
      (fun x ↦ 2 * (Module.finrank ℝ E : ℝ) *
        ‖immersionMeanCurvature I f x‖ - (Module.finrank ℝ E : ℝ) ^ 2)
      (TauCeti.riemannianVolume I M) :=
    (hint_norm.const_mul _).sub (integrable_const _)
  have hmono := integral_mono hint_lhs hint_sq hpt
  rw [integral_sub (hint_norm.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, measureReal_def] at hmono
  have hn0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  nlinarith [hl1]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- **Pointwise spherical immersion bound.** If `f : M → F` is a smooth isometric immersion whose
image lies in the unit sphere `‖f y‖ = 1`, then `n ≤ ‖H(x)‖` and `n² ≤ ‖H(x)‖²` everywhere. -/
theorem finrank_le_norm_meanCurvature_of_norm_eq_one
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w))
    (hsphere : ∀ y : M, ‖f y‖ = 1) (x : M) :
    (Module.finrank ℝ E : ℝ) ≤ ‖immersionMeanCurvature I f x‖ ∧
      (Module.finrank ℝ E : ℝ) ^ 2 ≤ ‖immersionMeanCurvature I f x‖ ^ 2 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hconst : (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) = fun _ ↦ (1 / 2 : ℝ) := by
    funext y
    rw [hsphere y]
    norm_num
  have hlap := laplaceBeltrami_half_norm_sq I hf hg x
  rw [hconst, TauCeti.Manifold.laplaceBeltrami_const] at hlap
  have hinner : -inner ℝ (immersionMeanCurvature I f x) (f x) =
      (Module.finrank ℝ E : ℝ) := by linarith
  have hbound : (Module.finrank ℝ E : ℝ) ≤ ‖immersionMeanCurvature I f x‖ := by
    calc
      (Module.finrank ℝ E : ℝ) = -inner ℝ (immersionMeanCurvature I f x) (f x) :=
        hinner.symm
      _ = inner ℝ (-immersionMeanCurvature I f x) (f x) :=
        (inner_neg_left _ _).symm
      _ ≤ ‖-immersionMeanCurvature I f x‖ * ‖f x‖ := real_inner_le_norm _ _
      _ = ‖immersionMeanCurvature I f x‖ := by
        rw [norm_neg, hsphere x, mul_one]
  refine ⟨hbound, ?_⟩
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbound 2

end AverageMeanCurvature

/-! ### 6. Geodesic ambient velocity and acceleration -/

section GeodesicAcceleration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Along any global geodesic `γ : ℝ → M` with unit initial speed, the ambient curve `f ∘ γ` under
a smooth isometric immersion `f : M → F` is everywhere differentiable with unit-speed velocity
`mvfderiv I f (γ t) (curveVelocity I γ t)`. -/
theorem hasDerivAt_comp_geodesic
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = inner ℝ (mvfderiv I f y v) (mvfderiv I f y w))
    {γ : ℝ → M} (hγ : TauCeti.Manifold.IsGeodesicCurve I γ)
    (hunit : ‖TauCeti.Manifold.curveVelocity I γ 0‖ = 1) :
    (∀ t : ℝ, HasDerivAt (f ∘ γ) (mvfderiv I f (γ t) (TauCeti.Manifold.curveVelocity I γ t)) t) ∧
      (∀ t : ℝ, ‖mvfderiv I f (γ t) (TauCeti.Manifold.curveVelocity I γ t)‖ = 1) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgeo := (TauCeti.Manifold.isGeodesicCurve_iff).mp hγ
  have hγ_mdiff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := fun t ↦
    hgeo.1.mdifferentiableAt (by norm_num)
  refine ⟨fun t ↦ TauCeti.Manifold.hasDerivAt_comp_curve ((hf (γ t)).mdifferentiableAt (by simp))
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_mdiff t)), fun t ↦ ?_⟩
  rw [norm_eq_sqrt_real_inner, ← hg (γ t) _ _, ← norm_eq_sqrt_real_inner,
    hγ.norm_curveVelocity_eq t 0, hunit]

/-- Along any global geodesic `γ : ℝ → M` and smooth map `f : M → F`, the ambient velocity
`t ↦ df(γ'(t))` is continuous and everywhere differentiable with derivative equal to the diagonal
second fundamental form `II_{γ(t)}(γ'(t), γ'(t))`. -/
theorem hasDerivAt_deriv_comp_geodesic
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {γ : ℝ → M} (hγ : TauCeti.Manifold.IsGeodesicCurve I γ) :
    Continuous (fun t : ℝ ↦ mvfderiv I f (γ t) (TauCeti.Manifold.curveVelocity I γ t)) ∧
      ∀ t : ℝ, HasDerivAt
        (fun s : ℝ ↦ mvfderiv I f (γ s) (TauCeti.Manifold.curveVelocity I γ s))
        (immersionSecondFundamentalForm I f (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) (TauCeti.Manifold.curveVelocity I γ t)) t := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgeo := (TauCeti.Manifold.isGeodesicCurve_iff).mp hγ
  have hγ2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ := hgeo.1
  have hγ_mdiff : ∀ t : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := fun t ↦
    hγ2.mdifferentiableAt (by norm_num)
  have hlift_cont : Continuous (TauCeti.Manifold.curveVelocityLift I γ) :=
    ContMDiff.continuous_curveVelocityLift (hγ2.of_le (by norm_num))
  have hmv_cont : Continuous (fun p : TangentBundle I M ↦ mvfderiv I f p.1 p.2) :=
    (hf.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous
  have hcont : Continuous
      (fun t : ℝ ↦ mvfderiv I f (γ t) (TauCeti.Manifold.curveVelocity I γ t)) := by
    have hcomp : (fun t : ℝ ↦ mvfderiv I f (γ t) (TauCeti.Manifold.curveVelocity I γ t)) =
        (fun p : TangentBundle I M ↦ mvfderiv I f p.1 p.2) ∘
          TauCeti.Manifold.curveVelocityLift I γ := by
      funext t
      rw [Function.comp_apply, TauCeti.Manifold.curveVelocityLift_apply]
    rw [hcomp]
    exact hmv_cont.comp hlift_cont
  refine ⟨hcont, fun t ↦ ?_⟩
  let e := trivializationAt E (TangentSpace I) (γ t)
  let b := Module.finBasis ℝ E
  let X : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := e.localFrame b
  have hbase : γ t ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hnear : ∀ᶠ r in 𝓝 t, γ r ∈ e.baseSet :=
    (hγ_mdiff t).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)
  have hframe (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (X i)) (γ t) :=
    (((e.isLocalFrameOn_localFrame_baseSet I 1 b).contMDiffOn i).mdifferentiableOn
      one_ne_zero).mdifferentiableAt (e.open_baseSet.mem_nhds hbase)
  have hvel_coord : DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ (TauCeti.Manifold.curveVelocity I γ) (γ t)) t :=
    TauCeti.Manifold.differentiableAt_sectionCoord_curveVelocity γ
      hγ2.contMDiffOn isOpen_univ (Set.mem_univ t)
  have hX_coord (i : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ (fun r ↦ X i (γ r)) (γ t)) t :=
    TauCeti.Manifold.differentiableAt_sectionCoord γ _ ((hframe i).comp t (hγ_mdiff t)) hbase
  let a : Fin (Module.finrank ℝ E) → ℝ → ℝ := fun i r ↦
    b.repr (TauCeti.Manifold.sectionCoord ℝ (F := E) γ
      (TauCeti.Manifold.curveVelocity I γ) (γ t) r) i
  have ha (i : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ (a i) t :=
    (LinearMap.toContinuousLinearMap (b.coord i)).differentiableAt.comp t hvel_coord
  have hexp (r : ℝ) (hr : γ r ∈ e.baseSet) :
      ∑ i, a i r • X i (γ r) = TauCeti.Manifold.curveVelocity I γ r := by
    change ∑ i, b.repr (TauCeti.Manifold.sectionCoord ℝ (F := E) γ
      (TauCeti.Manifold.curveVelocity I γ) (γ t) r) i • e.localFrame b i (γ r) =
      TauCeti.Manifold.curveVelocity I γ r
    rw [TauCeti.Manifold.sectionCoord_apply]
    exact (b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hr _).symm
  have hXi_deriv (i : Fin (Module.finrank ℝ E)) :
      HasDerivAt (fun r ↦ mvfderiv I f (γ r) (X i (γ r)))
        (mvfderiv I (fun y ↦ mvfderiv I f y (X i y)) (γ t) (TauCeti.Manifold.curveVelocity I γ t))
        t := by
    have hXi_cont : ContMDiffAt I 𝓘(ℝ, F) 1 (fun y ↦ mvfderiv I f y (X i y)) (γ t) := by
      have hm := (hf.contMDiff_mvfderiv_apply (m := 1) (by simp)).contMDiffAt
        (x := TotalSpace.mk' E (γ t) (X i (γ t)))
      have hX1 : ContMDiffAt I I.tangent 1 (fun y ↦ TotalSpace.mk' E y (X i y)) (γ t) :=
        ((e.isLocalFrameOn_localFrame_baseSet I 1 b).contMDiffOn i).contMDiffAt
          (e.open_baseSet.mem_nhds hbase)
      exact hm.comp (γ t) hX1
    exact TauCeti.Manifold.hasDerivAt_comp_curve (hXi_cont.mdifferentiableAt one_ne_zero)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_mdiff t))
  have hsum_deriv : HasDerivAt
      (fun r ↦ ∑ i, a i r • mvfderiv I f (γ r) (X i (γ r)))
      (∑ i, (deriv (a i) t • mvfderiv I f (γ t) (X i (γ t)) +
        a i t • mvfderiv I (fun y ↦ mvfderiv I f y (X i y)) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t))) t :=
    (HasDerivAt.fun_sum fun i _ ↦ (ha i).hasDerivAt.smul (hXi_deriv i)).congr_deriv (by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_comm])
  have hcongr_ev : (fun r ↦ ∑ i, a i r • mvfderiv I f (γ r) (X i (γ r))) =ᶠ[𝓝 t]
      fun r ↦ mvfderiv I f (γ r) (TauCeti.Manifold.curveVelocity I γ r) := by
    filter_upwards [hnear] with r hr
    rw [← hexp r hr, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ (a i r) (X i (γ r))).symm
  have hderiv_eq : HasDerivAt
      (fun r ↦ mvfderiv I f (γ r) (TauCeti.Manifold.curveVelocity I γ r))
      (∑ i, (deriv (a i) t • mvfderiv I f (γ t) (X i (γ t)) +
        a i t • mvfderiv I (fun y ↦ mvfderiv I f y (X i y)) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t))) t :=
    hsum_deriv.congr_of_eventuallyEq hcongr_ev.symm
  have hacc_zero : CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M)
      γ (TauCeti.Manifold.curveVelocity I γ) t = 0 := by
    rw [← CovariantDerivative.acceleration_def]
    exact hgeo.2 t
  have hvel_ev : (fun r ↦ ∑ i, a i r • X i (γ r)) =ᶠ[𝓝 t]
      TauCeti.Manifold.curveVelocity I γ :=
    hnear.mono fun r hr ↦ hexp r hr
  have hterm_coord (i : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ (fun r ↦ a i r • X i (γ r)) (γ t)) t := by
    rw [TauCeti.Manifold.sectionCoord_fun_smul]
    exact (ha i).smul (hX_coord i)
  have halong_eq :
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M) γ
          (TauCeti.Manifold.curveVelocity I γ) t =
        ∑ i, (deriv (a i) t • X i (γ t) +
          a i t • CovariantDerivative.leviCivitaConnection I M (X i) (γ t)
            (TauCeti.Manifold.curveVelocity I γ t)) := by
    calc
      CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M) γ
          (TauCeti.Manifold.curveVelocity I γ) t =
        CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M) γ
          (fun r ↦ ∑ i, a i r • X i (γ r)) t :=
        CovariantDerivative.alongCurve_congr (CovariantDerivative.leviCivitaConnection I M) γ
          _ hvel_ev.symm
      _ = ∑ i, CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M) γ
          (fun r ↦ a i r • X i (γ r)) t :=
        CovariantDerivative.alongCurve_sum _ γ Finset.univ _ fun i _ ↦ hterm_coord i
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [CovariantDerivative.alongCurve_smul _ γ _ _ (ha i) (hX_coord i),
          CovariantDerivative.alongCurve_pullback _ γ (X i)
            (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_mdiff t)) (hframe i)]
  have hlin_zero : mvfderiv I f (γ t)
      (∑ i, (deriv (a i) t • X i (γ t) +
        a i t • CovariantDerivative.leviCivitaConnection I M (X i) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t))) = 0 := by
    rw [← halong_eq, hacc_zero, map_zero]
  have hf2 : ContMDiffAt I 𝓘(ℝ, F) 2 f (γ t) := (hf (γ t)).of_le (by simp)
  have hgauss (i : Fin (Module.finrank ℝ E)) :
      mvfderiv I (fun y ↦ mvfderiv I f y (X i y)) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) =
        mvfderiv I f (γ t) (CovariantDerivative.leviCivitaConnection I M (X i) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t)) +
        immersionSecondFundamentalForm I f (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) (X i (γ t)) := by
    let V : Π y : M, TangentSpace I y := extend E (TauCeti.Manifold.curveVelocity I γ t)
    have hV : V (γ t) = TauCeti.Manifold.curveVelocity I γ t := extend_apply_self E _
    simpa only [hV] using mvfderiv_mvfderiv_eq_add_immersionSecondFundamentalForm
      hf2 V (hframe i)
  have hsum_eq : ∑ i, (deriv (a i) t • mvfderiv I f (γ t) (X i (γ t)) +
        a i t • mvfderiv I (fun y ↦ mvfderiv I f y (X i y)) (γ t)
          (TauCeti.Manifold.curveVelocity I γ t)) =
      immersionSecondFundamentalForm I f (γ t)
        (TauCeti.Manifold.curveVelocity I γ t) (TauCeti.Manifold.curveVelocity I γ t) := by
    have hsplit : ∑ i, (deriv (a i) t • mvfderiv I f (γ t) (X i (γ t)) +
          a i t • mvfderiv I (fun y ↦ mvfderiv I f y (X i y)) (γ t)
            (TauCeti.Manifold.curveVelocity I γ t)) =
        mvfderiv I f (γ t)
          (∑ i, (deriv (a i) t • X i (γ t) +
            a i t • CovariantDerivative.leviCivitaConnection I M (X i) (γ t)
              (TauCeti.Manifold.curveVelocity I γ t))) +
        ∑ i, a i t • immersionSecondFundamentalForm I f (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) (X i (γ t)) := by
      simp only [hgauss, smul_add, map_sum, map_add, map_smul, Finset.sum_add_distrib]
      abel
    rw [hsplit, hlin_zero, zero_add]
    have hbilin : ∑ i, a i t • immersionSecondFundamentalForm I f (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) (X i (γ t)) =
        immersionSecondFundamentalForm I f (γ t)
          (TauCeti.Manifold.curveVelocity I γ t) (∑ i, a i t • X i (γ t)) := by
      simp only [← map_smul, ← map_sum]
    rw [hbilin, hexp t hbase]
  exact hsum_eq ▸ hderiv_eq

end GeodesicAcceleration

end RiemannianGeometry
end
