/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume
public import TauCeti.Geometry.Manifold.Riemannian.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

import PaperLib.Analysis.NonlinearPotentialPDE.TolksdorfLieberman
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Boundary.Collar.Local
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry

/-!
# First `p`-Laplace Eigenvalue on Closed Smooth Riemannian Manifolds

Intrinsic metric-indexed first positive `p`-Laplace eigenvalue `\lambda_{1,p}(M, g)` on closed
(compact, connected, boundaryless) smooth Riemannian manifolds `(M, g)` modeled on any
boundaryless `ModelWithCorners \mathbb{R} E H` with `1 \le \mathrm{finrank}_{\mathbb{R}} E`.

Variational bounds, Riemannian diffeomorphism pullback invariance, constant-metric rescaling
homogeneity, strict positivity (`Manifold.metricFirstPLaplaceEigenvalue_pos`,
`Manifold.circle_metricFirstPLaplaceEigenvalue_pos`), and existence and `C¹`/`C²` regularity of a
normalized first `p`-Laplace eigenfunction (`Manifold.exists_firstPLaplaceEigenfunction_closed`)
are proved under standard Lean axioms via `TauCeti.Manifold.lindqvist_firstNeumannPLaplaceEigenpair`
and `TauCeti.Manifold.tolksdorfLieberman_neumannPLaplaceRegularity`.

## Main declarations

* `Manifold.metricFirstPLaplaceEigenvalue`, `Manifold.metricFirstPLaplaceEigenvalue_def`,
  `Manifold.metricFirstPLaplaceEigenvalue_nonneg`, `Manifold.metricPLaplaceEnergy`,
  `Manifold.metricPLaplaceEnergy_def`, `Manifold.metricPLaplaceEnergy_neg`,
  `Manifold.metricPLaplaceEnergy_nonneg`, `Manifold.metricPLaplaceRayleigh`,
  `Manifold.metricPLaplaceRayleigh_def`, `Manifold.metricPLaplaceRayleigh_neg`,
  `Manifold.metricPLaplaceRayleigh_nonneg`,
  `Manifold.metricFirstPLaplaceEigenvalue_le_metricPLaplaceRayleigh`
* `Manifold.pLaplaceBeltrami_comp_diffeomorph`,
  `Manifold.measurePreserving_riemannianVolume_of_diffeomorph`,
  `Manifold.firstNeumannPLaplaceEigenvalue_eq_of_diffeomorph`,
  `Manifold.isWeakNeumannPLaplaceEigenpair_mgradient_comp_diffeomorph`,
  `Manifold.metricFirstPLaplaceEigenvalue_eq_withMetric`,
  `Manifold.metricFirstPLaplaceEigenvalue_eq_firstNeumannPLaplaceEigenvalue`,
  `Manifold.metricFirstPLaplaceEigenvalue_pullback`
* `Manifold.metricFirstPLaplaceEigenvalue_rescale_const`
* `Manifold.metricFirstPLaplaceEigenvalue_pos`,
  `Manifold.exists_firstPLaplaceEigenfunction_closed`,
  `Manifold.circle_metricFirstPLaplaceEigenvalue_pos`
-/

public section

noncomputable section

namespace Manifold

open Bundle Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

/-! ### 1. Intrinsic Metric-Indexed First `p`-Laplace Eigenvalue -/

section MetricEigenvalue
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Intrinsic first positive `p`-Laplace eigenvalue `\lambda_{1,p}(M, g)` of a smooth metric `g`. -/
def metricFirstPLaplaceEigenvalue
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) : ℝ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  firstNeumannPLaplaceEigenvalue (M := M) I p

/-- Unfolding lemma for `metricFirstPLaplaceEigenvalue`. -/
theorem metricFirstPLaplaceEigenvalue_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) :
    metricFirstPLaplaceEigenvalue g p =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
       let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       firstNeumannPLaplaceEigenvalue (M := M) I p) := by rw [metricFirstPLaplaceEigenvalue]

/-- `metricFirstPLaplaceEigenvalue g p` is nonnegative. -/
theorem metricFirstPLaplaceEigenvalue_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) :
    0 ≤ metricFirstPLaplaceEigenvalue g p := by
  rw [metricFirstPLaplaceEigenvalue_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  exact firstNeumannPLaplaceEigenvalue_nonneg (M := M) I p
end MetricEigenvalue

section SmoothMetricEnergyAndRayleigh
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Intrinsic `p`-Dirichlet energy `∫ ‖∇_g u‖_g^p dV_g` of `u` with respect to `g`. -/
def metricPLaplaceEnergy
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (u : M → ℝ) : ℝ :=
  ∫ x, metricGradNorm g u x ^ p ∂metricRiemannianVolume I M g

/-- Unfolding lemma for `metricPLaplaceEnergy`. -/
theorem metricPLaplaceEnergy_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (u : M → ℝ) :
    metricPLaplaceEnergy g p u = ∫ x, metricGradNorm g u x ^ p ∂metricRiemannianVolume I M g := by
  rw [metricPLaplaceEnergy]

/-- `metricPLaplaceEnergy` is invariant under negation of `u`. -/
@[simp]
theorem metricPLaplaceEnergy_neg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (u : M → ℝ) :
    metricPLaplaceEnergy g p (-u) = metricPLaplaceEnergy g p u := by
  rw [metricPLaplaceEnergy_def, metricPLaplaceEnergy_def]
  congr 1; ext x; congr 1
  rw [metricGradNorm_def, metricGradNorm_def, metricGradNormSq_def, metricGradNormSq_def]
  dsimp only
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [mgradient_neg, norm_neg]

/-- `metricPLaplaceEnergy g p u` is nonnegative. -/
theorem metricPLaplaceEnergy_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (u : M → ℝ) :
    0 ≤ metricPLaplaceEnergy g p u := by
  rw [metricPLaplaceEnergy_def]
  exact integral_nonneg fun x ↦ Real.rpow_nonneg (metricGradNorm_nonneg g u x) p

/-- Intrinsic `p`-Rayleigh quotient `(∫ ‖∇_g u‖_g^p dV_g) / (∫ |u|^p dV_g)`. -/
def metricPLaplaceRayleigh
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (u : M → ℝ) : ℝ :=
  (∫ x, metricGradNorm g u x ^ p ∂metricRiemannianVolume I M g) /
    (∫ x, |u x| ^ p ∂metricRiemannianVolume I M g)

/-- Unfolding lemma for `metricPLaplaceRayleigh`. -/
theorem metricPLaplaceRayleigh_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (u : M → ℝ) :
    metricPLaplaceRayleigh g p u = (∫ x, metricGradNorm g u x ^ p ∂metricRiemannianVolume I M g) /
      (∫ x, |u x| ^ p ∂metricRiemannianVolume I M g) := by rw [metricPLaplaceRayleigh]

/-- `metricPLaplaceRayleigh` is invariant under negation of `u`. -/
@[simp]
theorem metricPLaplaceRayleigh_neg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (u : M → ℝ) :
    metricPLaplaceRayleigh g p (-u) = metricPLaplaceRayleigh g p u := by
  rw [metricPLaplaceRayleigh_def, metricPLaplaceRayleigh_def, ← metricPLaplaceEnergy_def,
    ← metricPLaplaceEnergy_def, metricPLaplaceEnergy_neg]
  congr 1; simp only [Pi.neg_apply, abs_neg]

/-- `metricPLaplaceRayleigh g p u` is nonnegative. -/
theorem metricPLaplaceRayleigh_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) (u : M → ℝ) :
    0 ≤ metricPLaplaceRayleigh g p u := by
  rw [metricPLaplaceRayleigh_def]
  exact div_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (metricGradNorm_nonneg g u x) p)
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg (u x)) p)

/-- Variational upper bound on `metricFirstPLaplaceEigenvalue g p` by `metricPLaplaceRayleigh g p u`
for any `C¹` function `u` with `0 < ∫ |u|^p dV_g` and zero signed-power mean. -/
theorem metricFirstPLaplaceEigenvalue_le_metricPLaplaceRayleigh [CompactSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {p : ℝ} (hp : 1 < p)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hpos : 0 < ∫ x, |u x| ^ p ∂metricRiemannianVolume I M g)
    (hmean : (∫ x, signedPower p (u x) ∂metricRiemannianVolume I M g) = 0) :
    metricFirstPLaplaceEigenvalue g p ≤ metricPLaplaceRayleigh g p u := by
  rw [metricFirstPLaplaceEigenvalue_def, metricPLaplaceRayleigh_def, metricRiemannianVolume_def]
  rw [metricRiemannianVolume_def] at hpos hmean
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hgW := hasWeakMGradientLp_of_contMDiff (I := I) (M := M) (zero_lt_one.trans hp) hu
  have hle := firstNeumannPLaplaceEigenvalue_le_pRayleighQuotient (zero_lt_one.trans hp) hu <|
    (mem_neumannZeroMeanCone_iff I p u).mpr
      ⟨⟨mgradient I u, hgW⟩, hpos, hgW.integrable_signedPower hp, hmean⟩
  rw [pRayleighQuotient_def] at hle; dsimp only
  rwa [show (fun x ↦ metricGradNorm g u x ^ p) = fun x ↦ ‖mgradient I u x‖ ^ p from funext fun x ↦
    by rw [metricGradNorm_def, metricGradNormSq_def]
       exact congrArg (· ^ p) (Real.sqrt_sq (norm_nonneg _))]
end SmoothMetricEnergyAndRayleigh

/-! ### 2. Smooth Riemannian Diffeomorphism Invariance -/

section DiffeomorphismInvariance

section DiffeoHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

private def pullbackVec (Φ : M ≃ₘ^1⟮I, J⟯ N) (gr : (y : N) → TangentSpace J y) (x : M) :
    TangentSpace I x := (mfderiv I J Φ x).inverse (gr (Φ x))
private lemma mfderiv_pullbackVec (Φ : M ≃ₘ^1⟮I, J⟯ N) (gr : (y : N) → TangentSpace J y) (x : M) :
    mfderiv I J Φ x (pullbackVec Φ gr x) = gr (Φ x) :=
  (Φ.isInvertible_mfderiv (x := x) one_ne_zero).self_apply_inverse (gr (Φ x))

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

private lemma inner_mfderiv_symm_of_diffeomorph (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (y : N) (v w : TangentSpace J y) :
    ⟪mfderiv J I Φ.symm y v, mfderiv J I Φ.symm y w⟫_ℝ = ⟪v, w⟫_ℝ := by
  obtain ⟨x, rfl⟩ : ∃ x : M, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  have h := hinner x (mfderiv J I Φ.symm (Φ x) v) (mfderiv J I Φ.symm (Φ x) w)
  rw [Φ.symm_apply_apply x]; rw [Φ.mfderiv_apply_mfderiv_symm_apply one_ne_zero x v,
    Φ.mfderiv_apply_mfderiv_symm_apply one_ne_zero x w] at h; exact h.symm
private lemma norm_mfderiv_diffeomorph (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (x : M) (v : TangentSpace I x) : ‖mfderiv I J Φ x v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner]
private lemma norm_pullbackVec (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (gr : (y : N) → TangentSpace J y) (x : M) : ‖pullbackVec Φ gr x‖ = ‖gr (Φ x)‖ := by
  rw [← norm_mfderiv_diffeomorph Φ hinner x, mfderiv_pullbackVec]
private lemma pLaplaceVec_mfderiv_diffeomorph (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (p : ℝ) (x : M) (ξ : TangentSpace I x) :
    mfderiv I J Φ x (TauCeti.PDE.pLaplaceVec p ξ) =
      TauCeti.PDE.pLaplaceVec p (mfderiv I J Φ x ξ) := by
  rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.pLaplaceVec_def, map_smul,
    norm_mfderiv_diffeomorph Φ hinner]

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [FiniteDimensional ℝ F] [IsManifold J 1 N]

private lemma mfderiv_mgradient_comp_diffeomorph (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {v : N → ℝ} (x : M) : mfderiv I J Φ x (mgradient I (v ∘ Φ) x) = mgradient J v (Φ x) := by
  by_cases hv : MDifferentiableAt J 𝓘(ℝ) v (Φ x)
  · refine (eq_mgradient_iff (I := J) (f := v) (x := Φ x)).mpr fun w ↦ ?_
    rw [← (Φ.isInvertible_mfderiv (x := x) one_ne_zero).self_apply_inverse w, hinner,
      inner_mgradient, mvfderiv, mfderiv_comp x hv (Φ.mdifferentiable one_ne_zero x)]; rfl
  · have hnv : ¬ MDifferentiableAt I 𝓘(ℝ) (v ∘ Φ) x := fun h ↦ hv <| by
      have h' := MDifferentiableAt.comp_of_eq (I := J) (I' := I) (I'' := 𝓘(ℝ))
        (Φ x) h (Φ.symm.mdifferentiable one_ne_zero (Φ x)) (Φ.symm_apply_apply x)
      rwa [show (v ∘ Φ) ∘ Φ.symm = v from funext fun y ↦ congrArg v (Φ.apply_symm_apply y)] at h'
    rw [mgradient_eq_zero_iff.mpr (by
        rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnv]; rfl),
      mgradient_eq_zero_iff.mpr (by rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hv]; rfl),
      map_zero]

/-- Naturality of `pLaplaceBeltrami` under `C^∞` Riemannian isometries. -/
theorem pLaplaceBeltrami_comp_diffeomorph [IsManifold I 2 M] [IsManifold J 2 N]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    {p : ℝ} {u : N → ℝ} {x : M} (hu : ContMDiffAt J 𝓘(ℝ) 2 u (Φ x)) :
    pLaplaceBeltrami I p (u ∘ Φ) x = pLaplaceBeltrami J p u (Φ x) := by
  have hiso : TauCeti.IsLocalRiemannianIsometry I J Φ :=
    ⟨Φ.contMDiff, fun z ↦ Φ.isInvertible_mfderiv (x := z) (by simp), hinner⟩
  have hgrad := hiso.mfderiv_mgradient_comp (hu.mdifferentiableAt (by simp))
  have hnorm : ‖mgradient I (u ∘ Φ) x‖ = ‖mgradient J u (Φ x)‖ := by
    rw [← hgrad, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  obtain ⟨L, hL⟩ := Φ.isInvertible_mfderiv (x := x) (by simp)
  let b' := b.map
    { toLinearEquiv := L.toLinearEquiv
      norm_map' := fun v ↦ by
        change ‖(L : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) v‖ = ‖v‖
        rw [hL, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner] }
  have hlap : laplaceBeltrami I (u ∘ Φ) x = laplaceBeltrami J u (Φ x) := by
    rw [laplaceBeltrami_eq_sum_hessian I (u ∘ Φ) x b,
      laplaceBeltrami_eq_sum_hessian J u (Φ x) b']
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show b' i = mfderiv I J Φ x (b i) by
        change (L : TangentSpace I x →L[ℝ] TangentSpace J (Φ x)) (b i) = _; rw [hL],
        hiso.hessian_comp hu]
  rw [pLaplaceBeltrami_def, pLaplaceBeltrami_def, hnorm, hlap, hiso.hessian_comp hu, hgrad]
end DiffeoHelpers

section VolumeAndEigenvalueDiffeo
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

/-- A `C¹` diffeomorphism from a boundaryless manifold `M` preserving the Riemannian inner products
preserves the Riemannian volume measure, even across different model spaces `E` and `F`. -/
theorem measurePreserving_riemannianVolume_of_diffeomorph [I.Boundaryless] (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    MeasurePreserving Φ (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume J N) := by
  by_cases hm : IsEmpty M
  · have : IsEmpty N := ⟨fun y ↦ hm.false (Φ.symm y)⟩
    exact ⟨Φ.continuous.measurable, by ext s _; simp [Set.eq_empty_of_isEmpty s]⟩
  rw [not_isEmpty_iff] at hm; obtain ⟨x₀⟩ := hm
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by
    obtain ⟨L, _⟩ := Φ.isInvertible_mfderiv (x := x₀) one_ne_zero; exact L.toLinearEquiv.finrank_eq
  let _ := extChartAtMeasurableSpaceE (E := E); let _ := extChartAtBorelSpaceE (E := E)
  let bE := Module.finBasis ℝ E; refine ⟨Φ.continuous.measurable, ?_⟩
  let V : N → Set N := fun y ↦ (chartAt H' y).source ∩ Φ.symm ⁻¹' (chartAt H (Φ.symm y)).source
  have hV_open : ∀ y, IsOpen (V y) := fun y ↦
    (chartAt H' y).open_source.inter ((chartAt H (Φ.symm y)).open_source.preimage Φ.symm.continuous)
  obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover V fun y ↦
    (hV_open y).mem_nhds ⟨mem_chart_source H' y, mem_chart_source H (Φ.symm y)⟩
  refine Measure.ext_of_biUnion_eq_univ ht hcover fun y₀ _ ↦ ?_; ext s hs
  let B := s ∩ V y₀; let α := Φ.symm y₀; let A := Φ ⁻¹' B
  have hB : MeasurableSet B := hs.inter (hV_open y₀).measurableSet
  have hA : MeasurableSet A := hB.preimage Φ.continuous.measurable
  have hAα : A ⊆ (chartAt H α).source := fun x hx ↦ by
    have := hx.2.2; simpa only [mem_preimage, Φ.symm_apply_apply] using this
  have hAα' : A ⊆ (extChartAt I α).source := by rwa [extChartAt_source]
  let f : E → N := Φ ∘ (extChartAt I α).symm
  have hsymm_md : ∀ x ∈ A, MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α x) :=
    fun x hx ↦ by
      have hw := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := α)
        ((extChartAt I α).map_source (hAα' hx))
      rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at hw
  have hfs : f '' (extChartAt I α '' A) = B := by
    rw [image_image]; ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simp only [f, Function.comp_apply, (extChartAt I α).left_inv (hAα' hx)]
      exact hx
    · intro hy; have hmem : Φ.symm y ∈ A := by simpa [A, Φ.apply_symm_apply] using hy
      exact ⟨Φ.symm y, hmem, by
        simp only [f, Function.comp_apply, (extChartAt I α).left_inv (hAα' hmem),
          Φ.apply_symm_apply]⟩
  have hcov := bE.setLIntegral_riemannianVolume_image_of_injOn (I := J) (M := N) (f := f)
    hdim (hA.image_extChartAt α hAα')
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
        simp only [f, Function.comp_apply, (extChartAt I α).left_inv (hAα' hx),
          (extChartAt I α).left_inv (hAα' hx')] at h; rw [Φ.injective h])
    (fun z ⟨x, hx, hzx⟩ ↦ hzx ▸ (Φ.mdifferentiable one_ne_zero x).comp_of_eq (extChartAt I α x)
      (hsymm_md x hx) ((extChartAt I α).left_inv (hAα' hx)))
    (fun _ ↦ 1)
  rw [hfs, setLIntegral_one] at hcov
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    Measure.map_apply Φ.continuous.measurable hB, TauCeti.riemannianVolume_apply_of_subset hAα,
    TauCeti.chartRiemannianVolume_apply α hA, inter_eq_left.2 hAα', hcov]
  refine setLIntegral_congr_fun (hA.image_extChartAt α hAα') fun z ⟨x, hx, hzx⟩ ↦ ?_; subst hzx
  rw [mul_one, (extChartAt I α).left_inv (hAα' hx), TauCeti.riemannianJacobian_eq_sqrt_det_gram,
    TauCeti.chartVolumeDensity_def]; congr 3; ext i j
  have hcomp := mfderiv_comp (extChartAt I α x)
    (Φ.mdifferentiable one_ne_zero ((extChartAt I α).symm (extChartAt I α x))) (hsymm_md x hx)
  have hcomp_app (k : Fin (Module.finrank ℝ E)) :
      (mfderiv 𝓘(ℝ, E) J (Φ ∘ (extChartAt I α).symm) (extChartAt I α x))
        (bE k : TangentSpace 𝓘(ℝ, E) (extChartAt I α x)) =
      (mfderiv I J Φ ((extChartAt I α).symm (extChartAt I α x)))
        ((mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α x))
          (bE k : TangentSpace 𝓘(ℝ, E) (extChartAt I α x))) :=
    DFunLike.congr_fun hcomp (bE k : TangentSpace 𝓘(ℝ, E) (extChartAt I α x))
  have hfr : ∀ k, (mfderiv 𝓘(ℝ, E) I (extChartAt I α).symm (extChartAt I α x))
      (bE k : TangentSpace 𝓘(ℝ, E) (extChartAt I α x)) =
      Riemannian.Tensor.chartLocalFrame (I := I) α k x := fun k ↦ by
    have htr := TangentBundle.symmL_trivializationAt (I := I) (hAα hx)
    rw [I.range_eq_univ, mfderivWithin_univ] at htr
    rw [Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α (hAα hx),
      Trivialization.basisAt, Module.Basis.map_apply, Trivialization.linearEquivAt_symm_apply,
      ← Trivialization.symmL_apply (R := ℝ) _
        (by simpa [TangentBundle.trivializationAt_baseSet] using hAα hx), htr]; rfl
  have h_in : ∀ {y : M} (_ : y = x) (u₁ v₁ : TangentSpace I y) (u₂ v₂ : TangentSpace I x),
      (u₁ : E) = (u₂ : E) → (v₁ : E) = (v₂ : E) →
      @inner ℝ (TangentSpace I y) _ u₁ v₁ = @inner ℝ (TangentSpace I x) _ u₂ v₂ := by
    rintro _ rfl _ _ _ _ rfl rfl; rfl
  simp only [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply]
  change ⟪Riemannian.Tensor.chartLocalFrame (I := I) α i x,
      Riemannian.Tensor.chartLocalFrame (I := I) α j x⟫_ℝ =
    ⟪(mfderiv 𝓘(ℝ, E) J (Φ ∘ (extChartAt I α).symm) (extChartAt I α x))
        (bE i : TangentSpace 𝓘(ℝ, E) (extChartAt I α x)),
      (mfderiv 𝓘(ℝ, E) J (Φ ∘ (extChartAt I α).symm) (extChartAt I α x))
        (bE j : TangentSpace 𝓘(ℝ, E) (extChartAt I α x))⟫_ℝ
  rw [hcomp_app i, hcomp_app j, hinner]
  exact (h_in ((extChartAt I α).left_inv (hAα' hx)) _ _ _ _ (hfr i) (hfr j)).symm

private lemma measurePreserving_symm_of_diffeomorph (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hmp : MeasurePreserving Φ (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume J N)) :
    MeasurePreserving Φ.symm (TauCeti.riemannianVolume J N) (TauCeti.riemannianVolume I M) :=
  ⟨Φ.symm.continuous.measurable, by
    rw [← hmp.map_eq, Measure.map_map Φ.symm.continuous.measurable Φ.continuous.measurable,
      show ⇑Φ.symm ∘ ⇑Φ = id from funext Φ.symm_apply_apply, Measure.map_id]⟩

private lemma hasWeakMGradientLp_comp_diffeomorph (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hmp : MeasurePreserving Φ (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume J N))
    {p : ℝ} {u : N → ℝ} {gr : (y : N) → TangentSpace J y} (h : HasWeakMGradientLp J p u gr) :
    HasWeakMGradientLp I p (u ∘ Φ) (pullbackVec Φ gr) := by
  have hemb : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  rw [hasWeakMGradientLp_iff] at h ⊢
  obtain ⟨hu_lp, hgr_lp, uSeq, huSeq, hint_u, hint_g, hconv_u, hconv_g⟩ := h
  have hnorm_diff : ∀ k x, ‖mgradient I (uSeq k ∘ Φ) x - pullbackVec Φ gr x‖ =
      ‖mgradient J (uSeq k) (Φ x) - gr (Φ x)‖ := fun k x ↦ by
    rw [← norm_mfderiv_diffeomorph Φ hinner x, map_sub,
      mfderiv_mgradient_comp_diffeomorph Φ hinner x, mfderiv_pullbackVec]
  refine ⟨hemb.memLp_map_measure_iff.mp (hmp.map_eq ▸ hu_lp),
    by simpa only [Function.comp_def, norm_pullbackVec Φ hinner gr] using
      (hemb.memLp_map_measure_iff.mp (hmp.map_eq ▸ hgr_lp)),
    fun k ↦ uSeq k ∘ Φ, fun k ↦ (huSeq k).comp (Φ.contMDiff.of_le le_rfl),
    fun k ↦ show Integrable ((fun y ↦ |uSeq k y - u y| ^ p) ∘ Φ) _ from
      hemb.integrable_map_iff.mp (hmp.map_eq ▸ hint_u k),
    fun k ↦ by simp_rw [hnorm_diff k]
               exact show Integrable ((fun y ↦ ‖mgradient J (uSeq k) y - gr y‖ ^ p) ∘ Φ) _ from
                 hemb.integrable_map_iff.mp (hmp.map_eq ▸ hint_g k),
    by simp_rw [← hmp.integral_comp hemb (fun y ↦ |uSeq _ y - u y| ^ p)] at hconv_u; exact hconv_u,
    by simp_rw [hnorm_diff]
       simp_rw [← hmp.integral_comp hemb (fun y ↦ ‖mgradient J (uSeq _) y - gr y‖ ^ p)] at hconv_g
       exact hconv_g⟩

private lemma rayleigh_pullback_exists (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hmp : MeasurePreserving Φ (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume J N))
    (p : ℝ) (u : N → ℝ) (gr : (y : N) → TangentSpace J y)
    (hu : u ∈ neumannZeroMeanCone (M := N) J p) (hgr : HasWeakMGradientLp J p u gr) :
    ∃ u' ∈ neumannZeroMeanCone (M := M) I p, ∃ gr' : (x : M) → TangentSpace I x,
      HasWeakMGradientLp I p u' gr' ∧
      pRayleighQuotientOf I p u' gr' = pRayleighQuotientOf J p u gr := by
  have hemb : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  obtain ⟨_, hpos, hint, hmean⟩ := (mem_neumannZeroMeanCone_iff J p u).mp hu
  have hgr' := hasWeakMGradientLp_comp_diffeomorph Φ hinner hmp hgr
  have hint_u : (∫ x, |(u ∘ Φ) x| ^ p ∂TauCeti.riemannianVolume I M) =
      ∫ y, |u y| ^ p ∂TauCeti.riemannianVolume J N := hmp.integral_comp hemb (fun y ↦ |u y| ^ p)
  have hint_sp : (∫ x, signedPower p ((u ∘ Φ) x) ∂TauCeti.riemannianVolume I M) =
      ∫ y, signedPower p (u y) ∂TauCeti.riemannianVolume J N :=
    hmp.integral_comp hemb (fun y ↦ signedPower p (u y))
  refine ⟨u ∘ Φ, (mem_neumannZeroMeanCone_iff I p _).mpr ⟨⟨pullbackVec Φ gr, hgr'⟩,
      hint_u.symm ▸ hpos, show Integrable ((fun y ↦ signedPower p (u y)) ∘ Φ) _ from
        hemb.integrable_map_iff.mp (hmp.map_eq ▸ hint), hint_sp.trans hmean⟩,
    pullbackVec Φ gr, hgr', ?_⟩
  rw [pRayleighQuotientOf_def, pRayleighQuotientOf_def,
    show (fun x ↦ ‖pullbackVec Φ gr x‖ ^ p) = fun x ↦ ‖gr (Φ x)‖ ^ p from
      funext fun x ↦ congrArg (· ^ p) (norm_pullbackVec Φ hinner gr x),
    hmp.integral_comp hemb (fun y ↦ ‖gr y‖ ^ p), hint_u]

/-- A volume-preserving `C¹` Riemannian isometry preserves `firstNeumannPLaplaceEigenvalue`. -/
theorem firstNeumannPLaplaceEigenvalue_eq_of_diffeomorph (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hmp : MeasurePreserving Φ (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume J N))
    (p : ℝ) :
    firstNeumannPLaplaceEigenvalue (M := M) I p = firstNeumannPLaplaceEigenvalue (M := N) J p := by
  have hinner_s := inner_mfderiv_symm_of_diffeomorph Φ hinner
  have hmp_s := measurePreserving_symm_of_diffeomorph Φ hmp
  rw [firstNeumannPLaplaceEigenvalue_def, firstNeumannPLaplaceEigenvalue_def]
  congr 1; ext r; constructor
  · rintro ⟨u', hu', gr', hgr', rfl⟩
    obtain ⟨u, hu, gr, hgr, heq⟩ := rayleigh_pullback_exists Φ.symm hinner_s hmp_s p u' gr' hu' hgr'
    exact ⟨u, hu, gr, hgr, heq.symm⟩
  · rintro ⟨u, hu, gr, hgr, rfl⟩
    obtain ⟨u', hu', gr', hgr', heq⟩ := rayleigh_pullback_exists Φ hinner hmp p u gr hu hgr
    exact ⟨u', hu', gr', hgr', heq.symm⟩

/-- Pulling back a `C¹` weak Neumann `p`-Laplace eigenpair `(u, mgradient J u)` along a
volume-preserving `C¹` Riemannian isometry `Φ : M ≃ₘ^1⟮I, J⟯ N`. -/
theorem isWeakNeumannPLaplaceEigenpair_mgradient_comp_diffeomorph (Φ : M ≃ₘ^1⟮I, J⟯ N)
    (hinner : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J Φ x v, mfderiv I J Φ x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hmp : MeasurePreserving Φ (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume J N))
    {p lam : ℝ} {u : N → ℝ} (h : IsWeakNeumannPLaplaceEigenpair J p lam u (mgradient J u)) :
    IsWeakNeumannPLaplaceEigenpair I p lam (u ∘ Φ) (mgradient I (u ∘ Φ)) := by
  have hemb : MeasurableEmbedding Φ := Φ.toHomeomorph.measurableEmbedding
  have hinner_s := inner_mfderiv_symm_of_diffeomorph Φ hinner
  have hmp_s := measurePreserving_symm_of_diffeomorph Φ hmp
  have hmg : pullbackVec Φ (mgradient J u) = mgradient I (u ∘ Φ) := funext fun x ↦
    (Φ.isInvertible_mfderiv (x := x) one_ne_zero).injective <|
      (mfderiv_pullbackVec Φ (mgradient J u) x).trans
        (mfderiv_mgradient_comp_diffeomorph Φ hinner x).symm
  rw [isWeakNeumannPLaplaceEigenpair_iff] at h ⊢
  refine ⟨hmg ▸ hasWeakMGradientLp_comp_diffeomorph Φ hinner hmp h.1, fun φ gφ hφ ↦ ?_⟩
  let gφ' := pullbackVec Φ.symm gφ
  obtain ⟨hint1, hint2, heq⟩ :=
    h.2 (φ ∘ Φ.symm) gφ' (hasWeakMGradientLp_comp_diffeomorph Φ.symm hinner_s hmp_s hφ)
  have hL : ∀ x, inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I (u ∘ Φ) x)) (gφ x) =
      inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient J u (Φ x))) (gφ' (Φ x)) := fun x ↦ by
    have hgφx : gφ' (Φ x) = mfderiv I J Φ x (gφ x) :=
      (Φ.symm.isInvertible_mfderiv (x := Φ x) one_ne_zero).injective <| by
        have h1 := mfderiv_pullbackVec Φ.symm gφ (Φ x)
        have h2 := Φ.mfderiv_symm_apply_mfderiv_apply one_ne_zero x (gφ x)
        have hx : Φ.symm (Φ x) = x := Φ.symm_apply_apply x; rw [h1, h2]; rw [hx]
    rw [hgφx, ← hinner x, pLaplaceVec_mfderiv_diffeomorph Φ hinner p x,
      mfderiv_mgradient_comp_diffeomorph Φ hinner x]
  have hR : ∀ x, signedPower p ((u ∘ Φ) x) * φ x =
      signedPower p (u (Φ x)) * (φ ∘ Φ.symm) (Φ x) := fun x ↦ by
    simp only [Function.comp_apply, Φ.symm_apply_apply]
  refine ⟨(funext hL) ▸ show Integrable
      ((fun y ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient J u y)) (gφ' y)) ∘ Φ) _ from
      hemb.integrable_map_iff.mp (hmp.map_eq ▸ hint1),
    (funext hR) ▸ show Integrable ((fun y ↦ signedPower p (u y) * (φ ∘ Φ.symm) y) ∘ Φ) _ from
      hemb.integrable_map_iff.mp (hmp.map_eq ▸ hint2), ?_⟩
  simp_rw [hL, hR]
  rw [hmp.integral_comp hemb (fun y ↦ inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient J u y))
    (gφ' y)), hmp.integral_comp hemb (fun y ↦ signedPower p (u y) * (φ ∘ Φ.symm) y), heq]
end VolumeAndEigenvalueDiffeo

section MetricComparisonAndWithMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- `metricFirstPLaplaceEigenvalue g p` equals `firstNeumannPLaplaceEigenvalue` on
`TauCeti.WithMetric g`. -/
theorem metricFirstPLaplaceEigenvalue_eq_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : ℝ) :
    metricFirstPLaplaceEigenvalue g p =
      firstNeumannPLaplaceEigenvalue (M := TauCeti.WithMetric g) I p := by
  rw [metricFirstPLaplaceEigenvalue_def]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hmp : MeasurePreserving (WithMetric.diffeomorph g 1)
      (TauCeti.riemannianVolume I (TauCeti.WithMetric g)) (TauCeti.riemannianVolume I M) := by
    rw [WithMetric.coe_diffeomorph]; exact WithMetric.measurePreserving_ofWithMetric g
  exact (firstNeumannPLaplaceEigenvalue_eq_of_diffeomorph (WithMetric.diffeomorph g 1)
    (fun x v w ↦ by rw [WithMetric.inner_def, WithMetric.coe_diffeomorph]; rfl) hmp p).symm

/-- When `g` agrees fibrewise with an installed `RiemannianBundle`,
`metricFirstPLaplaceEigenvalue g p` equals `firstNeumannPLaplaceEigenvalue I p`. -/
theorem metricFirstPLaplaceEigenvalue_eq_firstNeumannPLaplaceEigenvalue
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (p : ℝ) :
    metricFirstPLaplaceEigenvalue g p = firstNeumannPLaplaceEigenvalue (M := M) I p := by
  rw [metricFirstPLaplaceEigenvalue_eq_withMetric]
  have hinner0 : ∀ (x : TauCeti.WithMetric g) (v w : TangentSpace I x),
      ⟪mfderiv I I WithMetric.ofWithMetric x v,
        mfderiv I I WithMetric.ofWithMetric x w⟫_ℝ = ⟪v, w⟫_ℝ := fun x v w ↦ by
    rw [WithMetric.inner_def]
    exact (hg x.ofWithMetric (mfderiv I I WithMetric.ofWithMetric x v)
      (mfderiv I I WithMetric.ofWithMetric x w)).symm
  have hmp : MeasurePreserving (WithMetric.diffeomorph g 1)
      (TauCeti.riemannianVolume I (TauCeti.WithMetric g)) (TauCeti.riemannianVolume I M) := by
    rw [WithMetric.coe_diffeomorph]
    simpa only [WithMetric.coe_homeomorph] using
      (WithMetric.homeomorph g).measurePreserving_riemannianVolume (I := I) (I' := I)
        (fun x v w ↦ by rw [WithMetric.coe_homeomorph]; exact hinner0 x v w)
  exact firstNeumannPLaplaceEigenvalue_eq_of_diffeomorph (WithMetric.diffeomorph g 1)
    (fun x v w ↦ by rw [WithMetric.coe_diffeomorph]; exact hinner0 x v w) hmp p

/-- Pulling back a smooth metric along a smooth diffeomorphism into a boundaryless manifold
preserves `metricFirstPLaplaceEigenvalue`. -/
theorem metricFirstPLaplaceEigenvalue_pullback
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]
    (g : ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hf : ContMDiff I J ((∞ : ℕ∞ω) + 1) Φ)
    (hinj : ∀ x, Function.Injective (mfderiv I J Φ x)) (p : ℝ) :
    metricFirstPLaplaceEigenvalue (g.pullback Φ hf hinj) p = metricFirstPLaplaceEigenvalue g p := by
  let g' := g.pullback Φ hf hinj
  rw [metricFirstPLaplaceEigenvalue_eq_withMetric g', metricFirstPLaplaceEigenvalue_eq_withMetric g]
  let Ψ : TauCeti.WithMetric g' ≃ₘ^1⟮I, J⟯ TauCeti.WithMetric g :=
    { toFun := fun x ↦ WithMetric.toWithMetric g (Φ x.ofWithMetric)
      invFun := fun y ↦ WithMetric.toWithMetric g' (Φ.symm y.ofWithMetric)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      contMDiff_toFun := WithMetric.contMDiff_toWithMetric.comp
        ((Φ.contMDiff.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric)
      contMDiff_invFun := WithMetric.contMDiff_toWithMetric.comp
        ((Φ.symm.contMDiff.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric) }
  have hinner : ∀ (x : TauCeti.WithMetric g') (v w : TangentSpace I x),
      ⟪mfderiv I J Ψ x v, mfderiv I J Ψ x w⟫_ℝ = ⟪v, w⟫_ℝ := fun x v w ↦ by
    have hΨx : Ψ x = WithMetric.toWithMetric g (Φ x.ofWithMetric) := rfl
    have hm : mfderiv I J Ψ x = mfderiv J J (WithMetric.toWithMetric g) (Φ x.ofWithMetric) ∘L
        mfderiv I J Φ x.ofWithMetric ∘L mfderiv I I WithMetric.ofWithMetric x := by
      have hΦd : MDifferentiable I J Φ := Φ.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
      have h1 := mfderiv_comp x (WithMetric.contMDiff_toWithMetric (g := g).mdifferentiable
        one_ne_zero _) ((hΦd x.ofWithMetric).comp x (WithMetric.contMDiff_ofWithMetric (g := g'
          ).mdifferentiable one_ne_zero x))
      have h2 := mfderiv_comp x (hΦd x.ofWithMetric)
        (WithMetric.contMDiff_ofWithMetric (g := g').mdifferentiable one_ne_zero x)
      exact h1.trans (by rw [h2]; rfl)
    rw [hm, WithMetric.inner_def (g := g), WithMetric.inner_def (g := g'),
      ContMDiffRiemannianMetric.pullback_inner, hΨx]
    simp only [ContinuousLinearMap.comp_apply]
    rw [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g),
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g)]
  have hmp_s := measurePreserving_riemannianVolume_of_diffeomorph Ψ.symm
    (inner_mfderiv_symm_of_diffeomorph Ψ hinner)
  exact firstNeumannPLaplaceEigenvalue_eq_of_diffeomorph Ψ hinner
    (measurePreserving_symm_of_diffeomorph Ψ.symm hmp_s) p
end MetricComparisonAndWithMetric

end DiffeomorphismInvariance

/-! ### 3. Exact Constant-Rescaling Identity -/

section ConstantRescale
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

private lemma rescale_const_rayleigh_push [LindelofSpace M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {c : ℝ} (hc : 0 < c)
    (p : ℝ) (u' : TauCeti.WithMetric g → ℝ) (gr' : (x : TauCeti.WithMetric g) → TangentSpace I x)
    (hu' : u' ∈ neumannZeroMeanCone (M := TauCeti.WithMetric g) I p)
    (hgr' : HasWeakMGradientLp I p u' gr') :
    let gc := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
    ∃ u ∈ neumannZeroMeanCone (M := TauCeti.WithMetric gc) I p,
      ∃ gr : (y : TauCeti.WithMetric gc) → TangentSpace I y, HasWeakMGradientLp I p u gr ∧
        pRayleighQuotientOf I p u gr = c ^ (-p / 2) * pRayleighQuotientOf I p u' gr' := by
  set gc := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  set α : ℝ := c ^ ((Module.finrank ℝ E : ℝ) / 2); have hα_pos : 0 < α := Real.rpow_pos_of_pos hc _
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
  have hc_pow : Real.sqrt c * c⁻¹ = c ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one c, ← Real.rpow_add hc]; congr 1; ring
  have hpow_p : (c ^ (-(1 / 2 : ℝ))) ^ p = c ^ (-p / 2) := by
    rw [← Real.rpow_mul hc.le]; congr 1; ring
  let ι : TauCeti.WithMetric g → TauCeti.WithMetric gc :=
    fun x ↦ WithMetric.toWithMetric gc x.ofWithMetric
  let ι_inv : TauCeti.WithMetric gc → TauCeti.WithMetric g :=
    fun y ↦ WithMetric.toWithMetric g y.ofWithMetric
  have hι_c1 : ContMDiff I I 1 ι :=
    (WithMetric.contMDiff_toWithMetric (g := gc)).comp WithMetric.contMDiff_ofWithMetric
  have hι_inv_c1 : ContMDiff I I 1 ι_inv :=
    (WithMetric.contMDiff_toWithMetric (g := g)).comp WithMetric.contMDiff_ofWithMetric
  have hι_emb : MeasurableEmbedding ι := .of_measurable_inverse hι_c1.continuous.measurable
    (by rw [range_eq_univ.2 fun y ↦ ⟨ι_inv y, rfl⟩]; exact .univ)
    hι_inv_c1.continuous.measurable fun _ ↦ rfl
  set dVg := TauCeti.riemannianVolume I (TauCeti.WithMetric g)
  set dVgc := TauCeti.riemannianVolume I (TauCeti.WithMetric gc)
  have hvol : dVgc = (ENNReal.ofReal α • dVg).map ι := by
    rw [show dVgc = TauCeti.riemannianVolume I (TauCeti.WithMetric gc) from rfl,
      WithMetric.riemannianVolume_rescale, withDensity_const]
  have hint_eq : ∀ f : TauCeti.WithMetric gc → ℝ, ∫ y, f y ∂dVgc = α * ∫ x, f (ι x) ∂dVg :=
    fun f ↦ by rw [hvol, hι_emb.integral_map, integral_smul_measure,
      ENNReal.toReal_ofReal hα_pos.le, smul_eq_mul]
  let u : TauCeti.WithMetric gc → ℝ := u' ∘ ι_inv
  let gr : (y : TauCeti.WithMetric gc) → TangentSpace I y :=
    fun y ↦ c⁻¹ • mfderiv I I ι (ι_inv y) (gr' (ι_inv y))
  have hnorm_sc : ∀ (x : TauCeti.WithMetric g) (v : TangentSpace I (ι x)),
      ‖v‖ = Real.sqrt c * ‖mfderiv I I ι_inv (ι x) v‖ := fun x v ↦ by
    have hof : mfderiv I I WithMetric.ofWithMetric x (mfderiv I I ι_inv (ι x) v) =
        mfderiv I I WithMetric.ofWithMetric (ι x) v := by
      rw [show ι_inv = WithMetric.toWithMetric g ∘ WithMetric.ofWithMetric from rfl,
        mfderiv_comp (ι x)
          (WithMetric.contMDiff_toWithMetric (g := g).mdifferentiable one_ne_zero _)
          (WithMetric.contMDiff_ofWithMetric (g := gc).mdifferentiable one_ne_zero _),
        ContinuousLinearMap.comp_apply]
      exact WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x.ofWithMetric _
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, WithMetric.inner_rescale,
      WithMetric.inner_def, hof, Real.sqrt_mul hc.le]
  have hcomp_id : ∀ (x : TauCeti.WithMetric g) (v : TangentSpace I x),
      mfderiv I I ι_inv (ι x) (mfderiv I I ι x v) = v := fun x v ↦ by
    have hd := mfderiv_comp x (hι_inv_c1.mdifferentiable one_ne_zero (ι x))
      (hι_c1.mdifferentiable one_ne_zero x)
    rw [show ι_inv ∘ ι = id from rfl, mfderiv_id] at hd; exact (DFunLike.congr_fun hd v).symm
  have hnorm_gr : ∀ x : TauCeti.WithMetric g, ‖gr (ι x)‖ = c ^ (-(1 / 2 : ℝ)) * ‖gr' x‖ :=
    fun x ↦ by dsimp only [gr]; rw [hnorm_sc x, map_smul, hcomp_id, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), ← mul_assoc, hc_pow]
  have hgrad_sc : ∀ (v : TauCeti.WithMetric g → ℝ) (x : TauCeti.WithMetric g),
      mfderiv I I ι_inv (ι x) (mgradient I (v ∘ ι_inv) (ι x)) = c⁻¹ • mgradient I v x :=
    fun v x ↦ by
      rw [show ι_inv = WithMetric.toWithMetric g ∘ WithMetric.ofWithMetric from rfl,
        mfderiv_comp (ι x)
          (WithMetric.contMDiff_toWithMetric (g := g).mdifferentiable one_ne_zero _)
          (WithMetric.contMDiff_ofWithMetric (g := gc).mdifferentiable one_ne_zero _),
        ContinuousLinearMap.comp_apply]
      change (mfderiv I I (WithMetric.toWithMetric g) x.ofWithMetric)
        ((mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric gc x.ofWithMetric))
          (mgradient I ((v ∘ WithMetric.toWithMetric g) ∘ WithMetric.ofWithMetric)
            (WithMetric.toWithMetric gc x.ofWithMetric))) = _
      rw [WithMetric.mfderiv_ofWithMetric_mgradient_rescale (g := g) (hf := contMDiff_const)
        (hf_pos := fun _ ↦ hc) (v ∘ WithMetric.toWithMetric g) x.ofWithMetric, map_smul,
        WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric]; rfl
  have hW : HasWeakMGradientLp I p u gr := by
    rw [hasWeakMGradientLp_iff] at hgr' ⊢
    obtain ⟨hu_lp, hgr_lp, vSeq, hvSeq, hint_v, hint_g', hconv_v, hconv_g'⟩ := hgr'
    have hdg : ∀ k (x : TauCeti.WithMetric g), ‖mgradient I (vSeq k ∘ ι_inv) (ι x) - gr (ι x)‖ ^ p
        = c ^ (-p / 2) * ‖mgradient I (vSeq k) x - gr' x‖ ^ p := fun k x ↦ by
      have hsub : mfderiv I I ι_inv (ι x) (mgradient I (vSeq k ∘ ι_inv) (ι x) - gr (ι x)) =
          c⁻¹ • (mgradient I (vSeq k) x - gr' x) := by
        dsimp only [gr]; rw [map_sub, hgrad_sc, map_smul, hcomp_id, smul_sub]
      rw [hnorm_sc x, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), ← mul_assoc,
        hc_pow, Real.mul_rpow (Real.rpow_pos_of_pos hc _).le (norm_nonneg _), hpow_p]
    refine ⟨by change MemLp u _ dVgc; rw [hvol, hι_emb.memLp_map_measure_iff]
               exact hu_lp.smul_measure ENNReal.ofReal_ne_top,
      by change MemLp _ _ dVgc; rw [hvol, hι_emb.memLp_map_measure_iff]
         simpa only [Function.comp_def, hnorm_gr] using
           (hgr_lp.const_mul (c ^ (-(1 / 2 : ℝ)))).smul_measure ENNReal.ofReal_ne_top,
      fun k ↦ vSeq k ∘ ι_inv, fun k ↦ (hvSeq k).comp hι_inv_c1,
      fun k ↦ by change Integrable _ dVgc; rw [hvol, hι_emb.integrable_map_iff,
        integrable_smul_measure hα_ne0 ENNReal.ofReal_ne_top]; exact hint_v k,
      fun k ↦ by change Integrable _ dVgc; rw [hvol, hι_emb.integrable_map_iff,
        integrable_smul_measure hα_ne0 ENNReal.ofReal_ne_top]
                 exact ((hint_g' k).const_mul _).congr
                   (Eventually.of_forall fun x ↦ (hdg k x).symm),
      by change Tendsto (fun k ↦ ∫ y, |(vSeq k ∘ ι_inv) y - u y| ^ p ∂dVgc) atTop (𝓝 0)
         have hv_eq : ∀ k, (∫ x, |(vSeq k ∘ ι_inv) (ι x) - u (ι x)| ^ p ∂dVg) =
             ∫ x, |vSeq k x - u' x| ^ p ∂TauCeti.riemannianVolume I (TauCeti.WithMetric g) :=
           fun _ ↦ rfl
         simp_rw [hint_eq, hv_eq]
         simpa only [mul_zero] using hconv_v.const_mul α,
      by change Tendsto (fun k ↦ ∫ y, ‖mgradient I (vSeq k ∘ ι_inv) y - gr y‖ ^ p ∂dVgc) atTop (𝓝 0)
         have hg_eq : ∀ k, (∫ x, ‖mgradient I (vSeq k) x - gr' x‖ ^ p ∂dVg) =
             ∫ x, ‖mgradient I (vSeq k) x - gr' x‖ ^ p
               ∂TauCeti.riemannianVolume I (TauCeti.WithMetric g) := fun _ ↦ rfl
         simp_rw [hint_eq, hdg, integral_const_mul, hg_eq, ← mul_assoc]
         simpa only [mul_zero] using hconv_g'.const_mul (α * c ^ (-p / 2))⟩
  obtain ⟨_, hpos, hint, hmean⟩ := (mem_neumannZeroMeanCone_iff I p u').mp hu'
  refine ⟨u, (mem_neumannZeroMeanCone_iff I p u).mpr ⟨⟨gr, hW⟩,
      by change 0 < ∫ y, |u y| ^ p ∂dVgc; rw [hint_eq]; exact mul_pos hα_pos hpos,
      by change Integrable _ dVgc; rw [hvol, hι_emb.integrable_map_iff,
        integrable_smul_measure hα_ne0 ENNReal.ofReal_ne_top]; exact hint,
      by change (∫ y, signedPower p (u y) ∂dVgc) = 0; rw [hint_eq]
         change α * ∫ x, signedPower p (u' x) ∂dVg = 0; rw [hmean, mul_zero]⟩, gr, hW, ?_⟩
  rw [pRayleighQuotientOf_def, pRayleighQuotientOf_def]
  change (∫ y, ‖gr y‖ ^ p ∂dVgc) / (∫ y, |u y| ^ p ∂dVgc) =
    c ^ (-p / 2) * ((∫ x, ‖gr' x‖ ^ p ∂dVg) / (∫ x, |u' x| ^ p ∂dVg))
  rw [hint_eq (fun y ↦ ‖gr y‖ ^ p), hint_eq (fun y ↦ |u y| ^ p),
    show (fun x ↦ ‖gr (ι x)‖ ^ p) = fun x ↦ c ^ (-p / 2) * ‖gr' x‖ ^ p from funext fun x ↦ by
      rw [hnorm_gr, Real.mul_rpow (Real.rpow_pos_of_pos hc _).le (norm_nonneg _), hpow_p],
    integral_const_mul, mul_div_mul_left _ _ hα_pos.ne', mul_div_assoc]; rfl

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

private lemma metricFirstPLaplaceEigenvalue_rescale_const_le
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {c : ℝ} (hc : 0 < c)
    (p : ℝ) : metricFirstPLaplaceEigenvalue (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) p ≤
      c ^ (-p / 2) * metricFirstPLaplaceEigenvalue g p := by
  set gc := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  have hcp_pos : 0 < c ^ (-p / 2) := Real.rpow_pos_of_pos hc _
  rw [metricFirstPLaplaceEigenvalue_eq_withMetric gc, metricFirstPLaplaceEigenvalue_eq_withMetric g,
    firstNeumannPLaplaceEigenvalue_def, firstNeumannPLaplaceEigenvalue_def]
  set S_g := {r : ℝ | ∃ u' ∈ neumannZeroMeanCone (M := TauCeti.WithMetric g) I p,
    ∃ gr', HasWeakMGradientLp I p u' gr' ∧ r = pRayleighQuotientOf I p u' gr'}
  set S_gc := {r : ℝ | ∃ u ∈ neumannZeroMeanCone (M := TauCeti.WithMetric gc) I p,
    ∃ gr, HasWeakMGradientLp I p u gr ∧ r = pRayleighQuotientOf I p u gr}
  rcases S_g.eq_empty_or_nonempty with hSg | hSg
  · by_cases hSgc : S_gc = ∅
    · simp [hSg, hSgc]
    · exfalso; obtain ⟨_, u, hu, gr, hgr, -⟩ := Set.nonempty_iff_ne_empty.mpr hSgc
      obtain ⟨u₀, hu₀, g₀, hg₀, -⟩ := rescale_const_rayleigh_push gc (inv_pos.mpr hc) p u gr hu hgr
      have hne : ({r : ℝ | ∃ u' ∈ neumannZeroMeanCone (M := TauCeti.WithMetric (gc.rescale
          (fun _ ↦ c⁻¹) contMDiff_const fun _ ↦ inv_pos.mpr hc)) I p,
          ∃ gr', HasWeakMGradientLp I p u' gr' ∧ r = pRayleighQuotientOf I p u' gr'}).Nonempty :=
        ⟨_, u₀, hu₀, g₀, hg₀, rfl⟩
      rw [g.rescale_inv_rescale] at hne; exact hne.ne_empty hSg
  · rw [← div_le_iff₀' hcp_pos]; refine le_csInf hSg ?_; rintro _ ⟨u', hu', gr', hgr', rfl⟩
    obtain ⟨u, hu, gr, hgr, heq⟩ := rescale_const_rayleigh_push g hc p u' gr' hu' hgr'
    rw [div_le_iff₀' hcp_pos, ← heq]
    exact csInf_le ⟨0, by rintro _ ⟨u, _, gr, _, rfl⟩; exact pRayleighQuotientOf_nonneg I p u gr⟩
      ⟨u, hu, gr, hgr, rfl⟩

/-- **Exact constant-rescaling identity**: rescaling a smooth metric `g` by `c > 0` scales
`metricFirstPLaplaceEigenvalue g p` by `c ^ (-p / 2)`. -/
theorem metricFirstPLaplaceEigenvalue_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {c : ℝ} (hc : 0 < c)
    (p : ℝ) : metricFirstPLaplaceEigenvalue (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) p =
      c ^ (-p / 2) * metricFirstPLaplaceEigenvalue g p := by
  refine le_antisymm (metricFirstPLaplaceEigenvalue_rescale_const_le g hc p) ?_
  have hback := metricFirstPLaplaceEigenvalue_rescale_const_le
    (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc) (inv_pos.mpr hc) p
  rw [g.rescale_inv_rescale, Real.inv_rpow hc.le] at hback
  have hcp : 0 < c ^ (-p / 2) := Real.rpow_pos_of_pos hc _
  have hmul := mul_le_mul_of_nonneg_left hback hcp.le
  rwa [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul] at hmul
end ConstantRescale

/-! ### 4. Half-Space Interior Model Transport and Closed-Manifold Existence & Regularity -/

section HalfSpaceModelTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

private def HalfSpaceCopy (_I : ModelWithCorners ℝ E H) (M : Type*) := M

namespace HalfSpaceCopy
variable (I : ModelWithCorners ℝ E H) (M : Type*)

private instance instTopologicalSpace [TopologicalSpace M] :
    TopologicalSpace (HalfSpaceCopy I M) := inferInstanceAs (TopologicalSpace M)
private instance instCompactSpace [TopologicalSpace M] [CompactSpace M] :
    CompactSpace (HalfSpaceCopy I M) := inferInstanceAs (CompactSpace M)
private instance instConnectedSpace [TopologicalSpace M] [ConnectedSpace M] :
    ConnectedSpace (HalfSpaceCopy I M) := inferInstanceAs (ConnectedSpace M)
private instance instT2Space [TopologicalSpace M] [T2Space M] :
    T2Space (HalfSpaceCopy I M) := inferInstanceAs (T2Space M)
private instance instMeasurableSpace [TopologicalSpace M] :
    MeasurableSpace (HalfSpaceCopy I M) := borel _
private instance instBorelSpace [TopologicalSpace M] :
    BorelSpace (HalfSpaceCopy I M) := ⟨rfl⟩

private def homeomorph [TopologicalSpace M] : M ≃ₜ HalfSpaceCopy I M where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

variable [FiniteDimensional ℝ E]

private def emb (n : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanHalfSpace (n + 1)) :=
  (TauCeti.EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
    (TauCeti.EuclideanHalfSpace.interiorEmbedding n)
private lemma emb_target (n : ℕ) :
    (emb n).target = {y : EuclideanHalfSpace (n + 1) | 0 < y.1 0} := by
  rw [emb, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    TauCeti.EuclideanHalfSpace.range_interiorEmbedding]
private lemma contMDiff_emb (n : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) ∞ (emb n) := by
  let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  let fwd : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun v ↦
    TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
      (TauCeti.euclideanHalfSpaceBoundaryProj n v, Real.exp (p0 v))
  have hfwd_cd : ContDiff ℝ ∞ fwd := (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n).contDiff.comp
    ((TauCeti.euclideanHalfSpaceBoundaryProj n).contDiff.prodMk
      (Real.contDiff_exp.comp p0.contDiff))
  have hfwd_eq : ∀ v, fwd v = (𝓡∂ (n + 1)) (emb n v) := fun v ↦ by
    ext i; rw [modelWithCornersEuclideanHalfSpace_apply, emb, congrFun
      ((TauCeti.EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n
        ).toOpenPartialHomeomorph_apply _) v]
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [fwd, p0]
  exact ((𝓡∂ (n + 1)).contMDiffOn_symm.comp_contMDiff hfwd_cd.contMDiff
    fun v ↦ ⟨emb n v, (hfwd_eq v).symm⟩).congr fun v ↦ by
      simp only [Function.comp_apply, hfwd_eq, ModelWithCorners.left_inv]
private lemma contMDiffOn_emb_symm (n : ℕ) : ContMDiffOn (𝓡∂ (n + 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ (emb n).symm (emb n).target := by
  let p0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  let invMap : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun z ↦
    TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n
      (TauCeti.euclideanHalfSpaceBoundaryProj n z, Real.log (p0 z))
  have hinv_cd : ContDiffOn ℝ ∞ invMap {z | 0 < z 0} :=
    (TauCeti.euclideanHalfSpaceBoundaryNormalEquiv n).contDiff.comp_contDiffOn
      ((TauCeti.euclideanHalfSpaceBoundaryProj n).contDiff.contDiffOn.prodMk
        ((Real.contDiffOn_log (n := ∞)).comp p0.contDiff.contDiffOn fun _ hz ↦ ne_of_gt hz))
  refine ((contMDiffOn_iff_contDiffOn.mpr hinv_cd).comp (𝓡∂ (n + 1)).contMDiff.contMDiffOn
    (s := (emb n).target) fun _ hy ↦ by rwa [emb_target] at hy).congr fun y hy ↦ ?_
  rw [emb_target] at hy
  have hrec : emb n (invMap ((𝓡∂ (n + 1)) y)) = y := by
    apply Subtype.ext; ext i; rw [emb, congrFun
      ((TauCeti.EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n
        ).toOpenPartialHomeomorph_apply _) _]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [TauCeti.EuclideanHalfSpace.interiorEmbedding_coe_apply_zero]
      simp [invMap, p0, Real.exp_log hy]
    · rw [TauCeti.EuclideanHalfSpace.interiorEmbedding_coe_apply_succ]; simp [invMap]
  change (emb n).symm y = invMap ((𝓡∂ (n + 1)) y); conv_lhs => rw [← hrec]
  exact (emb n).left_inv (by rw [emb, IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)

variable {I M}
variable (E) in
private def modelMap (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] :
    OpenPartialHomeomorph E (EuclideanHalfSpace (n + 1)) :=
  ((ContinuousLinearEquiv.ofFinrankEq (by rw [Fact.out (p := Module.finrank ℝ E = n + 1),
    finrank_euclideanSpace_fin]) : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
    ).toHomeomorph.toOpenPartialHomeomorph).trans (emb n)
private lemma modelMap_source (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] :
    (modelMap E n).source = univ := by
  simp [modelMap, emb, IsOpenEmbedding.toOpenPartialHomeomorph_source]
private lemma modelMap_target (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] :
    (modelMap E n).target = {y : EuclideanHalfSpace (n + 1) | 0 < y.1 0} := by
  simp [modelMap, emb_target]
private lemma contMDiff_modelMap (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiff 𝓘(ℝ, E) (𝓡∂ (n + 1)) ∞ (modelMap E n) :=
  (contMDiff_emb n).comp (ContinuousLinearEquiv.ofFinrankEq _).contDiff.contMDiff
private lemma contMDiffOn_modelMap_symm (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)] :
    ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, E) ∞ (modelMap E n).symm (modelMap E n).target := by
  rw [show (modelMap E n).target = (emb n).target by rw [modelMap_target, emb_target]]
  exact (ContinuousLinearEquiv.ofFinrankEq _).symm.contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_emb_symm n)

variable (I)
private def chart [TopologicalSpace M] [I.Boundaryless] (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
    (c : OpenPartialHomeomorph M H) :
    OpenPartialHomeomorph (HalfSpaceCopy I M) (EuclideanHalfSpace (n + 1)) :=
  (((homeomorph I M).symm.transOpenPartialHomeomorph c).trans
    I.toHomeomorph.toOpenPartialHomeomorph).trans (modelMap E n)
private lemma chart_source [TopologicalSpace M] [I.Boundaryless] (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] (c : OpenPartialHomeomorph M H) :
    (chart I n c).source = (homeomorph I M).symm ⁻¹' c.source := by simp [chart, modelMap_source]
private lemma chart_target_subset [TopologicalSpace M] [I.Boundaryless] (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] (c : OpenPartialHomeomorph M H) :
    (chart I n c).target ⊆ (modelMap E n).target := fun _ hy ↦ by
  simp only [chart, OpenPartialHomeomorph.trans_target, mem_inter_iff] at hy; exact hy.1

private instance instChartedSpace [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (HalfSpaceCopy I M) where
  atlas := chart I n '' atlas H M
  chartAt x := chart I n (chartAt H ((homeomorph I M).symm x))
  mem_chart_source x := by rw [chart_source]; exact mem_chart_source H ((homeomorph I M).symm x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H _)

private instance instIsManifold [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless]
    [IsManifold I ∞ M] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] :
    IsManifold (𝓡∂ (n + 1)) ∞ (HalfSpaceCopy I M) := by
  refine isManifold_of_contDiffOn (𝓡∂ (n + 1)) ∞ (HalfSpaceCopy I M) ?_
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  have hcomp : c₁.symm.trans c₂ ∈ contDiffGroupoid ∞ I := (contDiffGroupoid ∞ I).compatible hc₁ hc₂
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
  have hcd_mid : ContDiffOn ℝ ∞ (I ∘ (c₁.symm.trans c₂) ∘ I.symm)
      (I.symm ⁻¹' (c₁.symm.trans c₂).source) := by
    simpa only [contDiffPregroupoid, I.range_eq_univ, inter_univ] using hcomp.1
  have hcm_trans : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞
      ((chart I n c₁).symm.trans (chart I n c₂))
      ((chart I n c₁).symm.trans (chart I n c₂)).source :=
    ((contMDiff_modelMap (E := E) n).comp_contMDiffOn <| (contMDiffOn_iff_contDiffOn.mpr hcd_mid
      ).comp ((contMDiffOn_modelMap_symm (E := E) n).mono fun y hy ↦ by
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
        exact chart_target_subset I n c₁ hy.1)
      fun y hy ↦ by
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
        have h1 : y ∈ (chart I n c₁).target := hy.1
        have h2 : (chart I n c₁).symm y ∈ (chart I n c₂).source := hy.2
        simp only [chart, OpenPartialHomeomorph.trans_target,
          Homeomorph.toOpenPartialHomeomorph_target, Homeomorph.transOpenPartialHomeomorph_target,
          mem_inter_iff, mem_preimage] at h1
        rw [chart_source] at h2; exact ⟨h1.2.2, h2⟩).congr fun _ _ ↦ rfl
  exact contMDiffOn_iff_contDiffOn.mp <| (𝓡∂ (n + 1)).contMDiff.comp_contMDiffOn <|
    hcm_trans.comp ((𝓡∂ (n + 1)).contMDiffOn_symm.mono inter_subset_right) fun _ hy ↦ hy.1

private def diffeomorph [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] (n : ℕ)
    [Fact (Module.finrank ℝ E = n + 1)] [IsManifold I ∞ M] :
    M ≃ₘ^∞⟮I, 𝓡∂ (n + 1)⟯ HalfSpaceCopy I M where
  toEquiv := (homeomorph I M).toEquiv
  contMDiff_toFun x := by
    let c := chartAt H x
    have hcm_symm : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (chart I n c).symm (chart I n c).target
      := contMDiffOn_chart_symm (I := 𝓡∂ (n + 1)) (x := homeomorph I M x)
    refine ((hcm_symm.comp ((contMDiff_modelMap (E := E) n).comp_contMDiffOn
      (contMDiffOn_extChartAt (I := I) (x := x))) fun z hz ↦ (chart I n c).map_source
        (by rw [chart_source]; exact hz)).congr fun z hz ↦
          ((chart I n c).left_inv (by rw [chart_source]; exact hz)).symm).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source H x))
  contMDiff_invFun y := by
    let x := (homeomorph I M).symm y; let c := chartAt H x
    have hcm_chart : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (chart I n c) (chart I n c).source :=
      contMDiffOn_chart (I := 𝓡∂ (n + 1)) (x := y)
    have hrec : ∀ z, (modelMap E n).symm (chart I n c z) =
        extChartAt I x ((homeomorph I M).symm z) := fun _ ↦
      (modelMap E n).left_inv (by simp [modelMap_source])
    refine (((contMDiffOn_extChartAt_symm (I := I) (x := x)).comp
      ((contMDiffOn_modelMap_symm (E := E) n).comp hcm_chart
        fun z hz ↦ chart_target_subset I n c ((chart I n c).map_source hz))
      fun z hz ↦ by
        rw [chart_source] at hz; rw [mem_preimage, Function.comp_apply, hrec]
        exact (extChartAt I x).map_source (by rwa [extChartAt_source])).congr fun z hz ↦ by
      rw [chart_source] at hz
      change (homeomorph I M).symm z = (extChartAt I x).symm ((modelMap E n).symm (chart I n c z))
      rw [hrec, (extChartAt I x).left_inv (by rwa [extChartAt_source])]).contMDiffAt
      ((chart I n c).open_source.mem_nhds (mem_chart_source _ y))
end HalfSpaceCopy

end HalfSpaceModelTransport

section ClosedManifoldEigenpair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

private lemma pLaplaceBeltrami_smul_pos {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡∂ (n + 1)) y)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : N ↦ TangentSpace (𝓡∂ (n + 1)) y)]
    {p c : ℝ} (hc : 0 < c) {v : N → ℝ} {y : N} (hv : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v y) :
    pLaplaceBeltrami (𝓡∂ (n + 1)) p (c • v) y =
      c ^ (p - 1) * pLaplaceBeltrami (𝓡∂ (n + 1)) p v y := by
  have hG : MDiffAt (T% (mgradient (𝓡∂ (n + 1)) v)) y := by
    let _ : IsManifold (𝓡∂ (n + 1)) ((1 : ℕ∞ω) + 1) N := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡∂ (n + 1)) 2 N)
    exact (contMDiffAt_mgradient (I := 𝓡∂ (n + 1)) (n := 1)
      (by simpa only [one_add_one_eq_two] using hv)).mdifferentiableAt (by simp)
  have hhess : ∀ u w : TangentSpace (𝓡∂ (n + 1)) y,
      hessian (𝓡∂ (n + 1)) (c • v) y u w = c * hessian (𝓡∂ (n + 1)) v y u w := fun u w ↦ by
    simp only [hessian_def, mgradient_smul, (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) N
      ).isCovariantDerivativeOnUniv.smul_const c hG, smul_apply, real_inner_smul_left]
  have hlap : laplaceBeltrami (𝓡∂ (n + 1)) (c • v) y = c * laplaceBeltrami (𝓡∂ (n + 1)) v y := by
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡∂ (n + 1)) y)
    rw [laplaceBeltrami_eq_sum_hessian (𝓡∂ (n + 1)) (c • v) y b,
      laplaceBeltrami_eq_sum_hessian (𝓡∂ (n + 1)) v y b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hhess (b i) (b i)
  rw [pLaplaceBeltrami_def, pLaplaceBeltrami_def,
    show mgradient (𝓡∂ (n + 1)) (c • v) y = c • mgradient (𝓡∂ (n + 1)) v y by
      rw [mgradient_smul]; rfl,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg _), hlap, hhess,
    hessian_smul_left, hessian_smul_right, mul_pow,
    show c * (c * (c * hessian (𝓡∂ (n + 1)) v y (mgradient (𝓡∂ (n + 1)) v y)
        (mgradient (𝓡∂ (n + 1)) v y))) / (c ^ 2 * ‖mgradient (𝓡∂ (n + 1)) v y‖ ^ 2) =
      c * (hessian (𝓡∂ (n + 1)) v y (mgradient (𝓡∂ (n + 1)) v y) (mgradient (𝓡∂ (n + 1)) v y) /
        ‖mgradient (𝓡∂ (n + 1)) v y‖ ^ 2) by
      by_cases h0 : ‖mgradient (𝓡∂ (n + 1)) v y‖ = 0 <;> [simp [h0]; field_simp [hc.ne', h0]]]
  have hc_pow : c ^ (p - 2) * c = c ^ (p - 1) := by
    rw [← Real.rpow_add_one hc.ne' (p - 2)]; congr 1; ring
  linear_combination
    (‖mgradient (𝓡∂ (n + 1)) v y‖ ^ (p - 2) * (laplaceBeltrami (𝓡∂ (n + 1)) v y +
      (p - 2) * (hessian (𝓡∂ (n + 1)) v y (mgradient (𝓡∂ (n + 1)) v y)
        (mgradient (𝓡∂ (n + 1)) v y) / ‖mgradient (𝓡∂ (n + 1)) v y‖ ^ 2))) * hc_pow

/-- **Strict positivity of the first `p`-Laplace eigenvalue on closed Riemannian manifolds**. -/
theorem metricFirstPLaplaceEigenvalue_pos
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 1 < p) (hdim : 1 ≤ Module.finrank ℝ E) :
    0 < metricFirstPLaplaceEigenvalue g p := by
  set n := Module.finrank ℝ E - 1
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨(Nat.sub_add_cancel hdim).symm⟩
  let Φ : M ≃ₘ^∞⟮I, 𝓡∂ (n + 1)⟯ HalfSpaceCopy I M := HalfSpaceCopy.diffeomorph I n
  have hΦs : ContMDiff (𝓡∂ (n + 1)) I ((∞ : ℕ∞ω) + 1) Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  have hinj : ∀ y, Function.Injective (mfderiv (𝓡∂ (n + 1)) I Φ.symm y) :=
    fun y ↦ (Φ.symm.isInvertible_mfderiv (x := y) (by simp)).injective
  let g' := g.pullback Φ.symm hΦs hinj
  rw [← metricFirstPLaplaceEigenvalue_pullback g Φ.symm hΦs hinj p,
    metricFirstPLaplaceEigenvalue_def]
  let _ : RiemannianBundle (fun y : HalfSpaceCopy I M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    ⟨g'.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : HalfSpaceCopy I M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    Bundle.instIsContMDiffRiemannianBundle g'
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : HalfSpaceCopy I M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    Bundle.instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
  exact (lindqvist_firstNeumannPLaplaceEigenpair (n := n) (M := HalfSpaceCopy I M) hp).1

/-- **Existence and `C¹`/`C²` regularity of a normalized first `p`-Laplace eigenfunction on any
closed smooth Riemannian manifold**. -/
theorem exists_firstPLaplaceEigenfunction_closed
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 1 < p) (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) 1 u ∧
      (∫ x, |u x| ^ p ∂metricRiemannianVolume I M g) = 1 ∧
      (∫ x, signedPower p (u x) ∂metricRiemannianVolume I M g) = 0 ∧
      metricPLaplaceEnergy g p u = metricFirstPLaplaceEigenvalue g p ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
         ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContMDiffRiemannianBundle g
       let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
         Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
       IsWeakNeumannPLaplaceEigenpair I p (metricFirstPLaplaceEigenvalue g p) u (mgradient I u) ∧
       ∀ x : M, mgradient I u x ≠ 0 → ContMDiffAt I 𝓘(ℝ) 2 u x ∧
         pLaplaceBeltrami I p u x =
           -(metricFirstPLaplaceEigenvalue g p) * signedPower p (u x)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  set n := Module.finrank ℝ E - 1
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨(Nat.sub_add_cancel hdim).symm⟩
  let Φ : M ≃ₘ^∞⟮I, 𝓡∂ (n + 1)⟯ HalfSpaceCopy I M := HalfSpaceCopy.diffeomorph I n
  let Φ1 : M ≃ₘ^1⟮I, 𝓡∂ (n + 1)⟯ HalfSpaceCopy I M :=
    ⟨Φ.toEquiv, Φ.contMDiff.of_le (by simp), Φ.symm.contMDiff.of_le (by simp)⟩
  let g' := g.pullback Φ.symm (Φ.symm.contMDiff.of_le (by simp))
    (fun y ↦ (Φ.symm.isInvertible_mfderiv (x := y) (by simp)).injective)
  let _ : RiemannianBundle (fun y : HalfSpaceCopy I M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    ⟨g'.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : HalfSpaceCopy I M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    Bundle.instIsContMDiffRiemannianBundle g'
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun y : HalfSpaceCopy I M ↦ TangentSpace (𝓡∂ (n + 1)) y) :=
    Bundle.instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
  have hinner1 : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I (𝓡∂ (n + 1)) Φ1 x v, mfderiv I (𝓡∂ (n + 1)) Φ1 x w⟫_ℝ = ⟪v, w⟫_ℝ :=
    inner_mfderiv_symm_of_diffeomorph Φ1.symm fun y v w ↦ (g.pullback_inner Φ.symm _ _ y v w).symm
  have hmp := measurePreserving_riemannianVolume_of_diffeomorph Φ1 hinner1
  have hemb : MeasurableEmbedding Φ1 := Φ1.toHomeomorph.measurableEmbedding
  have hlam_eq : firstNeumannPLaplaceEigenvalue (M := HalfSpaceCopy I M) (𝓡∂ (n + 1)) p =
      metricFirstPLaplaceEigenvalue g p := by
    rw [metricFirstPLaplaceEigenvalue_def]
    exact (firstNeumannPLaplaceEigenvalue_eq_of_diffeomorph Φ1 hinner1 hmp p).symm
  obtain ⟨-, ⟨u₀, hu₀_cone, hu₀_eig, -⟩, -⟩ :=
    lindqvist_firstNeumannPLaplaceEigenpair (n := n) (M := HalfSpaceCopy I M) hp
  obtain ⟨v, hv_ae, hv_c1, hv_eig, -, -, hv_c2, -⟩ :=
    tolksdorfLieberman_neumannPLaplaceRegularity (n := n) (M := HalfSpaceCopy I M) hp hu₀_eig
  set dV' := TauCeti.riemannianVolume (𝓡∂ (n + 1)) (HalfSpaceCopy I M)
  have hv_pos : 0 < ∫ y, |v y| ^ p ∂dV' := by
    rw [integral_congr_ae (hv_ae.mono fun y hy ↦ by rw [hy])]
    exact ((mem_neumannZeroMeanCone_iff (𝓡∂ (n + 1)) p u₀).mp hu₀_cone).2.1
  have hv_mean : (∫ y, signedPower p (v y) ∂dV') = 0 := by
    rw [integral_congr_ae (hv_ae.mono fun y hy ↦ by rw [hy])]
    exact ((mem_neumannZeroMeanCone_iff (𝓡∂ (n + 1)) p u₀).mp hu₀_cone).2.2.2
  have hp0 : 0 < p := zero_lt_one.trans hp
  set c : ℝ := (∫ y, |v y| ^ p ∂dV') ^ (-(1 / p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hv_pos _
  set v₁ : HalfSpaceCopy I M → ℝ := c • v
  have hv₁_norm : (∫ y, |v₁ y| ^ p ∂dV') = 1 := by
    rw [show (fun y ↦ |v₁ y| ^ p) = fun y ↦ c ^ p * |v y| ^ p from funext fun y ↦ by
      simp only [v₁, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc_pos]
      exact Real.mul_rpow hc_pos.le (abs_nonneg _), integral_const_mul, ← Real.rpow_mul hv_pos.le,
      show -(1 / p) * p = -1 by field_simp [hp0.ne'], Real.rpow_neg_one, inv_mul_cancel₀ hv_pos.ne']
  have hv₁_mean : (∫ y, signedPower p (v₁ y) ∂dV') = 0 := by
    rw [show (fun y ↦ signedPower p (v₁ y)) = fun y ↦ signedPower p c * signedPower p (v y) from
      funext fun y ↦ signedPower_mul p c (v y), integral_const_mul, hv_mean, mul_zero]
  have hv₁_eig : IsWeakNeumannPLaplaceEigenpair (𝓡∂ (n + 1)) p
      (metricFirstPLaplaceEigenvalue g p) v₁ (mgradient (𝓡∂ (n + 1)) v₁) := by
    rw [← hlam_eq, show v₁ = c • v from rfl, mgradient_smul]; exact hv_eig.smul hp c
  have hu_eig : IsWeakNeumannPLaplaceEigenpair I p (metricFirstPLaplaceEigenvalue g p)
      (v₁ ∘ Φ) (mgradient I (v₁ ∘ Φ)) :=
    isWeakNeumannPLaplaceEigenpair_mgradient_comp_diffeomorph Φ1 hinner1 hmp hv₁_eig
  have hu_norm : (∫ x, |(v₁ ∘ Φ) x| ^ p ∂metricRiemannianVolume I M g) = 1 := by
    rw [metricRiemannianVolume_def]
    exact (hmp.integral_comp hemb (fun y ↦ |v₁ y| ^ p)).trans hv₁_norm
  have hu_mean : (∫ x, signedPower p ((v₁ ∘ Φ) x) ∂metricRiemannianVolume I M g) = 0 := by
    rw [metricRiemannianVolume_def]
    exact (hmp.integral_comp hemb (fun y ↦ signedPower p (v₁ y))).trans hv₁_mean
  have hu_energy : metricPLaplaceEnergy g p (v₁ ∘ Φ) = metricFirstPLaplaceEigenvalue g p := by
    rw [metricPLaplaceEnergy_def, metricRiemannianVolume_def]; dsimp only
    rw [show (fun x ↦ metricGradNorm g (v₁ ∘ Φ) x ^ p) = fun x ↦ ‖mgradient I (v₁ ∘ Φ) x‖ ^ p from
      funext fun x ↦ by rw [metricGradNorm_def, metricGradNormSq_def]
                        exact congrArg (· ^ p) (Real.sqrt_sq (norm_nonneg _)),
      hu_eig.energy_eq hp, ← metricRiemannianVolume_def, hu_norm, mul_one]
  refine ⟨v₁ ∘ Φ, ((contMDiff_const (c := c)).mul hv_c1).comp (Φ.contMDiff.of_le (by simp)),
    hu_norm, hu_mean, hu_energy, hu_eig, fun x hgx ↦ ?_⟩
  have hgv : mgradient (𝓡∂ (n + 1)) v (Φ x) ≠ 0 := fun h0 ↦ hgx <|
    (Φ1.isInvertible_mfderiv (x := x) one_ne_zero).injective <|
      (mfderiv_mgradient_comp_diffeomorph Φ1 hinner1 (v := v₁) x).trans <| by
        change (mgradient (𝓡∂ (n + 1)) (c • v)) (Φ x) = _; rw [mgradient_smul]; simp [h0]
  obtain ⟨hc2, hpde⟩ := hv_c2 (Φ x) hgv
  have hc2_v1 : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v₁ (Φ x) := (contMDiffAt_const (c := c)).mul hc2
  refine ⟨hc2_v1.comp x (Φ.contMDiffAt.of_le (by simp)), ?_⟩
  rw [pLaplaceBeltrami_comp_diffeomorph Φ hinner1 hc2_v1, pLaplaceBeltrami_smul_pos hc_pos hc2,
    hpde, hlam_eq]
  change c ^ (p - 1) * (-metricFirstPLaplaceEigenvalue g p * signedPower p (v (Φ x))) =
    -metricFirstPLaplaceEigenvalue g p * signedPower p (c * v (Φ x))
  rw [signedPower_mul, signedPower_of_nonneg hp hc_pos.le]; ring
end ClosedManifoldEigenpair

/-! ### 5. Round Metric Witness on `Circle` -/

section CircleWitness
/-- On `Circle` with its smooth round metric,
`metricFirstPLaplaceEigenvalue` is strictly positive for every `1 < p`. -/
theorem circle_metricFirstPLaplaceEigenvalue_pos {p : ℝ} (hp : 1 < p) :
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
    let _ : MeasurableSpace Circle := borel Circle
    let _ : BorelSpace Circle := ⟨rfl⟩
    let gS1 : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
        (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
      (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
    0 < metricFirstPLaplaceEigenvalue gS1 p := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  let _ : MeasurableSpace Circle := borel Circle
  let _ : BorelSpace Circle := ⟨rfl⟩
  let _ : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  have hsurj : Function.Surjective Circle.exp := fun z ↦ ⟨Complex.arg (z : ℂ), by
    apply Subtype.ext; rw [Circle.coe_exp]
    simpa only [Circle.norm_coe z, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (z : ℂ)⟩
  let _ : ConnectedSpace Circle := connectedSpace_iff_univ.mpr <| by
    rw [← hsurj.range_eq, ← image_univ]
    exact isConnected_univ.image Circle.exp Circle.exp.continuous.continuousOn
  let gS1 : ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
  exact metricFirstPLaplaceEigenvalue_pos (I := 𝓡 1) (M := Circle) gS1 hp
    (by rw [finrank_euclideanSpace_fin])
end CircleWitness

end Manifold

end
