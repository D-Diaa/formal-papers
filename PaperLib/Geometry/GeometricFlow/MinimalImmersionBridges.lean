/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlow.MinimalCMCSubmanifolds
public import PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass

import PaperLib.Geometry.Riemannian.SecondFundamentalForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Willmore, Hawking Mass, and Biharmonic Bridges for Minimal Immersions

Bridges under standard Lean axioms connecting `C^2` isometric and minimal immersions to the
Euclidean covariant-derivative second fundamental form, the Willmore energy, the Hawking quasi-local
mass, harmonic maps, biharmonic maps, and biminimal immersions.

## Main results

* `PaperLib.Geometry.GeometricFlow.manifoldSecondFundamentalForm_eq_covariantDerivative`,
  `PaperLib.Geometry.GeometricFlow.immersionMeanCurvature_eq_manifoldMeanCurvature`,
  `PaperLib.Geometry.GeometricFlow.manifoldMeanCurvature_eq_zero_of_isMinimalImmersion`:
  agreement of the ambient bilinear second fundamental form and mean curvature vector with
  `CovariantDerivative.manifoldSecondFundamentalForm` and
  `CovariantDerivative.manifoldMeanCurvature` for $C^2$ isometric immersions into finite-dimensional
  Euclidean spaces, and vanishing for minimal immersions.
* `PaperLib.Geometry.GeometricFlow.willmoreEnergy_eq_quarter_integral_meanCurvatureNormSq`,
  `PaperLib.Geometry.GeometricFlow.willmoreEnergy_eq_zero_of_isMinimalImmersion`,
  `PaperLib.Geometry.GeometricFlow.manifoldHawkingMass_of_isMinimalImmersion`: Willmore energy
  formula $\frac{1}{4}\int_N |H_f|^2\,dV_N$ on compact Riemannian manifolds, vanishing of Willmore
  energy, and Hawking mass reduction $\sqrt{\mathrm{Vol}(N)/(16\pi)}$ for minimal immersions.
* `PaperLib.Geometry.GeometricFlow.isHarmonicMap_of_isMinimalImmersion`,
  `PaperLib.Geometry.GeometricFlow.bitensionField_eq_zero_of_isMinimalImmersion`,
  `PaperLib.Geometry.GeometricFlow.isBiharmonicMap_of_isMinimalImmersion`,
  `PaperLib.Geometry.GeometricFlow.isBiminimalImmersion_of_isMinimalImmersion`,
  `PaperLib.Geometry.GeometricFlow.not_isProperBiharmonicMap_of_isMinimalImmersion`: bridges
  from smooth minimal immersions to harmonic maps, vanishing bitension field, biharmonic maps,
  biminimal immersions, and non-properness.

## References

* S. W. Hawking, *Gravitational radiation in an expanding universe*, J. Math. Phys. 9 (1968),
  598–604, DOI `10.1063/1.1664615`.
* J. Eells and J. H. Sampson, *Harmonic mappings of Riemannian manifolds*, Amer. J. Math. 86
  (1964), 109–160, DOI `10.2307/2373037`.
* G. Jiang, *2-harmonic maps and their first and second variational formulas*, Note Mat. 28
  (2009), suppl. 1, 209–232, DOI `10.1285/i15900932v28n1supplp209`.
* R. Caddeo, S. Montaldo, and C. Oniciuc, *Biharmonic submanifolds of $S^3$*, Internat. J. Math.
  12 (2001), 867–876, DOI `10.1142/s0129167x01001027`.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, DOI `10.1007/978-1-4757-2201-7`.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018,
  DOI `10.1007/978-3-319-91755-9`.

## Tags

minimal immersion, second fundamental form, Willmore energy, Hawking mass, harmonic map,
biharmonic map, biminimal immersion
-/

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Module
open PaperLib.Geometry.MinimalSurface
  PaperLib.CurvatureFlows PaperLib.Geometry.Riemannian Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace PaperLib.Geometry.GeometricFlow

private lemma alongCurve_leviCivita_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (γ : ℝ → F) (V : ∀ t : ℝ, TangentSpace 𝓘(ℝ, F) (γ t)) (t : ℝ) :
    alongCurve (leviCivitaConnection 𝓘(ℝ, F) F) γ V t =
      deriv (fun s : ℝ ↦ (V s : F)) t := by
  rw [← alongCurveWithin_univ, alongCurveWithin_apply, alongCurveInChartWithin_apply,
    christoffelMap_leviCivita_model_space]
  simp only [TangentBundle.symmL_model_space, zero_apply, add_zero, derivWithin_univ]
  have hcoord : sectionCoord ℝ (F := F) γ V (γ t) = fun s ↦ (V s : F) := by
    ext s
    rw [sectionCoord_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  rw [hcoord]
  rfl

public section

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [I_N.Boundaryless] [T2Space N]
  [IsManifold I_N ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I_N x)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun x : N ↦ TangentSpace I_N x)]

/-- For a $C^2$ isometric immersion into a finite-dimensional real inner product space `F`, the
ambient bilinear second fundamental form agrees with
`CovariantDerivative.manifoldSecondFundamentalForm`. -/
theorem manifoldSecondFundamentalForm_eq_covariantDerivative {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : N → F}
    (hf : IsIsometricImmersion I_N 𝓘(ℝ, F) 2 f) (x : N) (u v : TangentSpace I_N x) :
    TauCeti.Manifold.manifoldSecondFundamentalForm I_N 𝓘(ℝ, F) f x u v =
      CovariantDerivative.manifoldSecondFundamentalForm I_N f x u v := by
  let Y : ∀ y : N, TangentSpace I_N y := FiberBundle.extend E_N v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I_N E_N v
  have hYx : Y x = v := FiberBundle.extend_apply_self E_N v
  have hY_c1 : ContMDiffAt I_N I_N.tangent 1 (T% Y) x :=
    FiberBundle.contMDiffAt_extend (k := 1) I_N E_N v
  have hγ_md : HasMFDerivAt 𝓘(ℝ, ℝ) I_N (maximalGeodesic I_N N x u) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u) :=
    (isGeodesicCurveOnFrom_maximalGeodesic x u).hasMFDerivAt_zero
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)
  have hmfY_md : MDifferentiableAt I_N 𝓘(ℝ, F)
      (fun y ↦ mvfderiv I_N f y (Y y)) x := by
    have hcomp : ContMDiffAt I_N 𝓘(ℝ, F) 1 (fun y ↦ mvfderiv I_N f y (Y y)) x :=
      ((hf.contMDiff.contMDiff_mvfderiv_apply (m := 1) (by norm_num)).contMDiffAt
        (x := ⟨x, Y x⟩)).comp x hY_c1
    exact hcomp.mdifferentiableAt one_ne_zero
  have hamb : ambientCovDerivAlong I_N 𝓘(ℝ, F) f Y x u =
      mvfderiv I_N (fun y ↦ mvfderiv I_N f y (Y y)) x u := by
    rw [ambientCovDerivAlong_def, alongCurve_leviCivita_model_space]
    have hcomp : HasDerivAt ((fun y ↦ mvfderiv I_N f y (Y y)) ∘ maximalGeodesic I_N N x u)
        (mvfderiv I_N (fun y ↦ mvfderiv I_N f y (Y y)) x u) 0 := by
      have hm : HasMFDerivAt I_N 𝓘(ℝ, F) (fun y ↦ mvfderiv I_N f y (Y y))
          (maximalGeodesic I_N N x u 0)
          (mfderiv I_N 𝓘(ℝ, F) (fun y ↦ mvfderiv I_N f y (Y y))
            (maximalGeodesic I_N N x u 0)) := by
        rw [maximalGeodesic_zero]
        exact hmfY_md.hasMFDerivAt
      have hfd : HasFDerivAt ((fun y ↦ mvfderiv I_N f y (Y y)) ∘ maximalGeodesic I_N N x u)
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (mvfderiv I_N (fun y ↦ mvfderiv I_N f y (Y y)) x u)) 0 := by
        have h1 := hm.comp 0 hγ_md
        have h2 := hasMFDerivAt_iff_hasFDerivAt.mp h1
        refine h2.congr_fderiv ?_
        ext
        change (mfderiv I_N 𝓘(ℝ, F) (fun y ↦ mvfderiv I_N f y (Y y))
            (maximalGeodesic I_N N x u 0)
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u 1) : F) =
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (mvfderiv I_N (fun y ↦ mvfderiv I_N f y (Y y)) x u)) 1 : F)
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
        have h0 : maximalGeodesic I_N N x u 0 = x := maximalGeodesic_zero x u
        revert h0
        generalize maximalGeodesic I_N N x u 0 = y
        rintro rfl
        rfl
      exact hfd.hasDerivAt.congr_deriv (by simp)
    have hfun : (fun s ↦ (mfderiv I_N 𝓘(ℝ, F) f (maximalGeodesic I_N N x u s)
        (Y (maximalGeodesic I_N N x u s)) : F)) =
        (fun y ↦ mvfderiv I_N f y (Y y)) ∘ maximalGeodesic I_N N x u := by
      ext s; rfl
    rw [hfun, hcomp.deriv]
  have hgauss := CovariantDerivative.mvfderiv_mvfderiv_eq_add_manifoldSecondFundamentalForm
    hf.contMDiff.contMDiffAt (fun _ ↦ u) hY
  let K : Submodule ℝ (TangentSpace 𝓘(ℝ, F) (f x)) :=
    LinearMap.range (mfderiv I_N 𝓘(ℝ, F) f x).toLinearMap
  have hmem_orth : (CovariantDerivative.manifoldSecondFundamentalForm I_N f x u v :
        TangentSpace 𝓘(ℝ, F) (f x)) ∈ Kᗮ :=
    CovariantDerivative.manifoldSecondFundamentalForm_mem_orthogonal hf.contMDiff.contMDiffAt
      (fun y w₁ w₂ ↦ (hf.inner_mfderiv y w₁ w₂).symm) u v
  rw [← hYx, manifoldSecondFundamentalForm_eq_of_section hf.contMDiff.contMDiffAt hY u, hamb,
    hgauss, hYx]
  let t₁ : TangentSpace 𝓘(ℝ, F) (f x) :=
    mfderiv I_N 𝓘(ℝ, F) f x (leviCivitaConnection I_N N Y x u)
  let t₂ : TangentSpace 𝓘(ℝ, F) (f x) :=
    CovariantDerivative.manifoldSecondFundamentalForm I_N f x u v
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, F) (f x)) := inferInstance
  have : Kᗮ.HasOrthogonalProjection := inferInstance
  change Kᗮ.starProjection (t₁ + t₂) = t₂
  rw [map_add]
  have htan : Kᗮ.starProjection t₁ = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal K ⟨leviCivitaConnection I_N N Y x u, rfl⟩
  rw [htan, zero_add]
  have hmem_t₂ : t₂ ∈ Kᗮ := hmem_orth
  exact Submodule.starProjection_eq_self_iff.mpr hmem_t₂

/-- For a $C^2$ isometric immersion into a finite-dimensional real inner product space `F`,
`immersionMeanCurvature` coincides with `CovariantDerivative.manifoldMeanCurvature`. -/
theorem immersionMeanCurvature_eq_manifoldMeanCurvature {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : N → F}
    (hf : IsIsometricImmersion I_N 𝓘(ℝ, F) 2 f) (x : N) :
    immersionMeanCurvature I_N 𝓘(ℝ, F) f x =
      CovariantDerivative.manifoldMeanCurvature I_N f x := by
  rw [immersionMeanCurvature_def, CovariantDerivative.manifoldMeanCurvature_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [immersionSecondFundamentalFormDiag_def,
    ← manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
      hf.contMDiff.contMDiffAt,
    manifoldSecondFundamentalForm_eq_covariantDerivative I_N hf x]

/-- Every minimal immersion into a finite-dimensional Euclidean space has vanishing
`CovariantDerivative.manifoldMeanCurvature`. -/
theorem manifoldMeanCurvature_eq_zero_of_isMinimalImmersion {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {f : N → F}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := 𝓘(ℝ, F)) f) (x : N) :
    CovariantDerivative.manifoldMeanCurvature I_N f x = 0 := by
  have hmin := (isMinimalImmersion_iff (I_N := I_N) (I_M := 𝓘(ℝ, F))).mp hf
  rw [← immersionMeanCurvature_eq_manifoldMeanCurvature I_N hmin.1 x, hmin.2 x]
  rfl

/-- On a compact smooth boundaryless manifold, the Willmore energy of any $C^2$ isometric
immersion into Euclidean space equals $\frac{1}{4} \int_N |H_f|^2\,dV_N$. -/
theorem willmoreEnergy_eq_quarter_integral_meanCurvatureNormSq [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N]
    [IsContinuousRiemannianBundle E_N (fun x : N ↦ TangentSpace I_N x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : N → F} (hf : IsIsometricImmersion I_N 𝓘(ℝ, F) 2 f) :
    willmoreEnergy I_N f =
      (1 / 4 : ℝ) * ∫ x, meanCurvatureNormSq I_N 𝓘(ℝ, F) f x ∂riemannianVolume I_N N := by
  rw [willmoreEnergy_def]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [meanCurvatureNormSq_apply, immersionMeanCurvature_eq_manifoldMeanCurvature I_N hf x]
  let vF : F := CovariantDerivative.manifoldMeanCurvature I_N f x
  let vT : TangentSpace 𝓘(ℝ, F) (f x) := vF
  change ‖vF‖ ^ 2 = ‖vT‖ ^ 2
  rw [← real_inner_self_eq_norm_sq vF, ← real_inner_self_eq_norm_sq vT]
  rfl

/-- Every compact minimal immersion into Euclidean space has zero Willmore energy. -/
theorem willmoreEnergy_eq_zero_of_isMinimalImmersion [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N]
    [IsContinuousRiemannianBundle E_N (fun x : N ↦ TangentSpace I_N x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : N → F} (hf : IsMinimalImmersion (I_N := I_N) (I_M := 𝓘(ℝ, F)) f) :
    willmoreEnergy I_N f = 0 :=
  willmoreEnergy_eq_zero_of_manifoldMeanCurvature_eq_zero
    (manifoldMeanCurvature_eq_zero_of_isMinimalImmersion I_N hf)

/-- Hawking mass reduction for compact minimal immersions into Euclidean space. -/
theorem manifoldHawkingMass_of_isMinimalImmersion [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N]
    [IsContinuousRiemannianBundle E_N (fun x : N ↦ TangentSpace I_N x)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {f : N → F} (hf : IsMinimalImmersion (I_N := I_N) (I_M := 𝓘(ℝ, F)) f) :
    let _ : IsManifold I_N 1 N := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    manifoldHawkingMass I_N f = √(riemannianTotalVolume I_N N / (16 * Real.pi)) ∧
      0 ≤ manifoldHawkingMass I_N f :=
  manifoldHawkingMass_of_manifoldMeanCurvature_eq_zero
    (manifoldMeanCurvature_eq_zero_of_isMinimalImmersion I_N hf)

variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [I_M.Boundaryless] [T2Space M]
  [IsManifold I_M ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I_M y)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun y : M ↦ TangentSpace I_M y)]

omit [T2Space M] in
/-- Every smooth minimal isometric immersion is a harmonic map (`tensionField = 0`). -/
theorem isHarmonicMap_of_isMinimalImmersion {f : C^∞⟮I_N, N; I_M, M⟯}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) :
    IsHarmonicMap I_N I_M f := by
  rw [isHarmonicMap_iff]
  exact ⟨hf.isIsometricImmersion.contMDiff,
    ((isMinimalImmersion_iff_tensionField_eq_zero I_N I_M).mp hf).2⟩

/-- Every smooth minimal isometric immersion has identically vanishing bitension field. -/
theorem bitensionField_eq_zero_of_isMinimalImmersion {f : C^∞⟮I_N, N; I_M, M⟯}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) (x : N) :
    bitensionField I_N I_M f x = 0 :=
  isBiharmonicMap_iff.mp (isHarmonicMap_of_isMinimalImmersion I_N I_M hf).isBiharmonicMap x

/-- Every smooth minimal isometric immersion is biharmonic. -/
theorem isBiharmonicMap_of_isMinimalImmersion {f : C^∞⟮I_N, N; I_M, M⟯}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) :
    IsBiharmonicMap I_N I_M f :=
  (isHarmonicMap_of_isMinimalImmersion I_N I_M hf).isBiharmonicMap

/-- Every smooth minimal isometric immersion is a biminimal immersion. -/
theorem isBiminimalImmersion_of_isMinimalImmersion {f : C^∞⟮I_N, N; I_M, M⟯}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) :
    IsBiminimalImmersion I_N I_M f := by
  have hiso : IsIsometricImmersion I_N I_M ∞ f :=
    (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
      ⟨f.contMDiff, fun x u v ↦ hf.isIsometricImmersion.inner_mfderiv x u v⟩
  exact (isHarmonicMap_of_isMinimalImmersion I_N I_M hf).isBiminimalImmersion hiso

/-- No smooth minimal isometric immersion is a proper biharmonic map. -/
theorem not_isProperBiharmonicMap_of_isMinimalImmersion {f : C^∞⟮I_N, N; I_M, M⟯}
    (hf : IsMinimalImmersion (I_N := I_N) (I_M := I_M) f) :
    ¬IsProperBiharmonicMap I_N I_M f := fun hprop ↦
  (isProperBiharmonicMap_iff.mp hprop).2 (isHarmonicMap_of_isMinimalImmersion I_N I_M hf)

end

private example (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) x) :
    IsMinimalImmersion (I_N := 𝓘(ℝ, ℝ)) (I_M := 𝓘(ℝ, ℝ))
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) ∧
      TauCeti.Manifold.manifoldSecondFundamentalForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) x u v =
        CovariantDerivative.manifoldSecondFundamentalForm 𝓘(ℝ, ℝ)
          (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) x u v ∧
      IsHarmonicMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) ∧
      IsBiharmonicMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) ∧
      IsBiminimalImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) ∧
      ¬IsProperBiharmonicMap 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯) := by
  let f : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ContMDiffMap.id
  have hf_coe : (f : ℝ → ℝ) = id := rfl
  have hiso : IsIsometricImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 f :=
    (isIsometricImmersion_iff_contMDiff_inner_mfderiv (by simp)).mpr
      ⟨contMDiff_id, fun y w₁ w₂ ↦ by rw [hf_coe, mfderiv_id]; rfl⟩
  have hrange : ∀ y : ℝ,
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f y).toLinearMap = ⊤ := by
    intro y
    rw [hf_coe, mfderiv_id]
    exact LinearMap.range_id
  have hmin : IsMinimalImmersion (I_N := 𝓘(ℝ, ℝ)) (I_M := 𝓘(ℝ, ℝ)) f := by
    refine (isMinimalImmersion_iff (I_N := 𝓘(ℝ, ℝ)) (I_M := 𝓘(ℝ, ℝ))).mpr ⟨hiso, fun y ↦ ?_⟩
    rw [immersionMeanCurvature_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [immersionSecondFundamentalFormDiag_def,
      ← manifoldSecondFundamentalForm_self_eq_starProjection_acceleration
        hiso.contMDiff.contMDiffAt]
    have hmem := manifoldSecondFundamentalForm_mem_orthogonal (I_M := 𝓘(ℝ, ℝ))
      (I_N := 𝓘(ℝ, ℝ)) f y
      ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ℝ) y)) i)
      ((stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, ℝ) y)) i)
    rw [hrange y, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  exact ⟨hmin,
    manifoldSecondFundamentalForm_eq_covariantDerivative 𝓘(ℝ, ℝ) hiso x u v,
    isHarmonicMap_of_isMinimalImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) hmin,
    isBiharmonicMap_of_isMinimalImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) hmin,
    isBiminimalImmersion_of_isMinimalImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) hmin,
    not_isProperBiharmonicMap_of_isMinimalImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) hmin⟩

end PaperLib.Geometry.GeometricFlow
