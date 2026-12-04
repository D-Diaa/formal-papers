/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Horofunction.Compactification
public import PaperLib.Geometry.Riemannian.BarrierLaplacian
public import PaperLib.Geometry.Riemannian.BonnetMyers
public import PaperLib.Geometry.Riemannian.BusemannFunction
public import PaperLib.Geometry.Riemannian.ConjugateIndex
public import PaperLib.Geometry.Riemannian.HessianComparison
public import PaperLib.Geometry.Riemannian.JacobianComparison
public import PaperLib.Geometry.Riemannian.Systole.Defs
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Geometry.Riemannian.SpaceForm
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Connected.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.PiecewisePath
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.Basic
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Convexity
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Space
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.PiecewisePath
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

/-!
# Geodesic, Jacobi, Laplacian, Busemann, and Systole Comparison Theorems

Develops Riemannian comparison geometry on normal balls and complete manifolds from `Mathlib`,
`TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry` placeholders:
- Exact identifications between the model trigonometric functions (`modelSine`, `modelCosine`,
  `modelCotangent`) and the Jacobi-comparison curvature functions (`curvatureSine`,
  `curvatureCosine`, `curvatureCotangent`).
- Riemannian Laplacian comparison on normal balls for both the distance function `dist p` and the
  everywhere-smooth radial comparison potential `radialPotentialOnNormalBall`, including at the
  ball center `p`.
- Upper sectional curvature lower bounds on `firstConjugateTime` and `conjugateRadius` (the
  Rauch / conjugate-point comparison bound `π / √κ`), mean curvature and radial area density
  comparison under Ricci lower bounds without completeness, Bishop–Gromov volume ratio
  comparison, and packaged Bonnet–Myers compactness/diameter/fundamental-group finiteness.
- Bridges linking `TauCeti.busemannFun`, `Metric.busemannRay`, `Metric.horofunctionMap`,
  `Metric.busemannPoint`, `Metric.busemannRayPoint`, Calabi barrier-superharmonicity, vanishing
  Abresch–Gromoll excess `Metric.busemannExcess`, and `riemannianSystole = coveringDeckSystole`
  for regular Riemannian coverings by simply connected manifolds.
- Non-degenerate Euclidean witnesses, a negative-curvature sharpness counterexample in `ℝ³`, and
  a constant-curvature space-form normal-ball Laplacian witness across all dimensions and
  curvatures.

## Main declarations

- `PaperLib.RiemannianComparison.modelCosine_eq_curvatureCosine`,
  `PaperLib.RiemannianComparison.modelCotangent_eq_curvatureCotangent`
- `PaperLib.RiemannianComparison.laplaceBeltrami_dist_ge_curvatureCotangent`,
  `PaperLib.RiemannianComparison.laplaceBeltrami_dist_ge_modelCotangent`,
  `PaperLib.RiemannianComparison.radialLaplacianLowerBound`,
  `PaperLib.RiemannianComparison.radialLaplacianLowerBound_def`,
  `PaperLib.RiemannianComparison.radialLaplacianLowerBound_eq_of_inRadialComparisonDomain`,
  `PaperLib.RiemannianComparison.laplaceBeltrami_radialPotentialOnNormalBall_self`,
  `PaperLib.RiemannianComparison.laplaceBeltrami_radialPotentialOnNormalBall_ge`,
  `PaperLib.RiemannianComparison.laplaceBeltrami_radialPotentialOnNormalBall_ge_of_ne`
- `PaperLib.RiemannianComparison.firstConjugateTime_ge_of_sectionalCurvature_le`,
  `PaperLib.RiemannianComparison.conjugateRadius_ge_of_sectionalCurvature_le`
- `PaperLib.RiemannianComparison.geodesicSphereMeanCurvature_le_modelCotangent`,
  `PaperLib.RiemannianComparison.radialAreaDensity_le_modelSine_pow_before_conjugate`,
  `PaperLib.RiemannianComparison.riemannianVolume_ball_ratio_le_modelBallVolume`,
  `PaperLib.RiemannianComparison.diam_le_and_finite_fundamentalGroup_of_ricciTensor_ge`
- `PaperLib.RiemannianComparison.busemannFun_eq_busemannRay`,
  `PaperLib.RiemannianComparison.tendsto_horofunctionMap_busemannFun`,
  `PaperLib.RiemannianComparison.busemannPoint_apply_eq_busemannFun`,
  `PaperLib.RiemannianComparison.busemannRayPoint_apply_eq_busemannFun`,
  `PaperLib.RiemannianComparison.isBarrierSuperharmonic_busemannRay_of_ricciTensor_nonneg`,
  `PaperLib.RiemannianComparison.busemannExcess_eq_zero_of_ricciTensor_nonneg`
- `PaperLib.RiemannianComparison.riemannianSystole_le_coveringDeckSystole`,
  `PaperLib.RiemannianComparison.coveringDeckSystole_le_riemannianSystole`,
  `PaperLib.RiemannianComparison.riemannianSystole_eq_coveringDeckSystole`
- `PaperLib.RiemannianComparison.laplaceBeltrami_dist_euclideanSpace_eq`,
  `PaperLib.RiemannianComparison.laplaceBeltrami_radialPotentialOnNormalBall_euclideanSpace_eq`,
  `PaperLib.RiemannianComparison.not_laplaceBeltrami_dist_ge_euclideanSpace_of_neg`
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open PaperLib.Riemannian TauCeti TauCeti.Deck TauCeti.Manifold TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace
  Topology

namespace PaperLib.RiemannianComparison

/-! ### 1. Model trigonometric identities -/

section ModelTrig

/-- The model cosine `modelCosine K r` agrees pointwise with `curvatureCosine K r`. -/
theorem modelCosine_eq_curvatureCosine (K r : ℝ) :
    modelCosine K r = curvatureCosine K r :=
  (hasDerivAt_modelSine K r).unique
    ((hasDerivAt_curvatureSine K r).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ modelSine_eq_curvatureSine K t))

/-- The model cotangent `modelCotangent K r` agrees pointwise with `curvatureCotangent K r`. -/
theorem modelCotangent_eq_curvatureCotangent (K r : ℝ) :
    modelCotangent K r = curvatureCotangent K r := by
  have hmc : modelCotangent K r = modelCosine K r / modelSine K r := rfl
  rw [hmc, curvatureCotangent_def, modelCosine_eq_curvatureCosine, modelSine_eq_curvatureSine]

end ModelTrig

/-! ### 2. Riemannian Laplacian comparison on normal balls -/

section LaplacianComparison

private theorem hessian_eq_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} {q : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f q)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g q) (hfg : f =ᶠ[𝓝 q] g)
    (v w : TangentSpace I q) :
    hessian I f q v w = hessian I g q v w := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGf : MDiffAt (T% (mgradient I f)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) q :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hg)).mdifferentiableAt
      one_ne_zero
  have hgrad_ev : mgradient I f =ᶠ[𝓝 q] mgradient I g := by
    filter_upwards [hfg.eventuallyEq_nhds] with x hx
    refine @ext_inner_right ℝ (TangentSpace I x) _ _ _ _ _ fun u ↦ ?_
    rw [inner_mgradient, inner_mgradient, hx.mvfderiv_eq]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hGf hGg Filter.univ_mem hgrad_ev
  rw [hessian_def, hessian_def, hcov]

private theorem laplaceBeltrami_eq_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f g : M → ℝ} {q : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f q)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g q) (hfg : f =ᶠ[𝓝 q] g) :
    laplaceBeltrami I f q = laplaceBeltrami I g q := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [laplaceBeltrami_eq_sum_hessian I f q (stdOrthonormalBasis ℝ (TangentSpace I q)),
    laplaceBeltrami_eq_sum_hessian I g q (stdOrthonormalBasis ℝ (TangentSpace I q))]
  exact Finset.sum_congr rfl fun i _ ↦ hessian_eq_of_eventuallyEq hf hg hfg _ _

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Riemannian Laplacian comparison for the distance function (curvature-cotangent form).**
On a normal ball `Metric.ball p r` (`z ≠ p`) with `0 < b → dist p z < π / √b` and radial
sectional curvature bounded above by `b` along the minimizing radial geodesic from `p` to `z`,
`((dim M : ℝ) - 1) * curvatureCotangent b (dist p z) ≤ laplaceBeltrami I (dist p) z`. -/
theorem laplaceBeltrami_dist_ge_curvatureCotangent {p z : M} {r b : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (hdom : 0 < b → dist p z < Real.pi / Real.sqrt b)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b) :
    ((Module.finrank ℝ E : ℝ) - 1) * curvatureCotangent b (dist p z) ≤
      laplaceBeltrami I (dist p) z := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let basis := stdOrthonormalBasis ℝ (TangentSpace I z)
  have hsum :
      ∑ i, curvatureCotangent b (dist p z) *
          (‖basis i‖ ^ 2 - (inner ℝ (mgradient I (dist p) z) (basis i)) ^ 2) ≤
        ∑ i, hessian I (dist p) z (basis i) (basis i) :=
    Finset.sum_le_sum fun i _ ↦
      hessian_dist_ge_curvatureCotangent_sub_sq hU hz hnez hdom hK (basis i)
  rw [← laplaceBeltrami_eq_sum_hessian I (dist p) z basis, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at hsum
  have hnorm_sum : ∑ i, ‖basis i‖ ^ 2 = (Module.finrank ℝ E : ℝ) := by
    have h1 : ∀ i, ‖basis i‖ ^ 2 = (1 : ℝ) := fun i ↦ by
      rw [(basis.orthonormal).1 i, one_pow]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      TauCeti.finrank_tangentSpace]
  have hgrad_sum :
      ∑ i, (inner ℝ (mgradient I (dist p) z) (basis i)) ^ 2 = 1 := by
    calc
      ∑ i, (inner ℝ (mgradient I (dist p) z) (basis i)) ^ 2
        = ‖mgradient I (dist p) z‖ ^ 2 := by
            simpa only [real_inner_comm] using basis.sum_sq_inner_left (mgradient I (dist p) z)
      _ = 1 := by rw [norm_mgradient_dist_eq_one hU hz hnez, one_pow]
  rw [hnorm_sum, hgrad_sum, mul_comm] at hsum
  exact hsum

/-- **Riemannian Laplacian comparison for the distance function (model-cotangent form).** -/
theorem laplaceBeltrami_dist_ge_modelCotangent {p z : M} {r b : ℝ}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hz : z ∈ Metric.ball p r) (hnez : z ≠ p)
    (hdom : 0 < b → dist p z < Real.pi / Real.sqrt b)
    (hK : let v := riemannianLog I M p (Metric.ball 0 r) z
      let u := ‖v‖⁻¹ • v
      ∀ t ∈ Ioo (0 : ℝ) (dist p z),
        ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
          LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
          (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
            (riemannianExp I M p (t • u)) w
            (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b) :
    ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent b (dist p z) ≤
      laplaceBeltrami I (dist p) z := by
  rw [modelCotangent_eq_curvatureCotangent]
  exact laplaceBeltrami_dist_ge_curvatureCotangent hU hz hnez hdom hK

omit [I.Boundaryless] [MetricSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- Model Laplacian lower bound `n * φ_b''(t)` for the smooth radial comparison potential in
dimension `n`. -/
def radialLaplacianLowerBound (n : ℕ) (b t : ℝ) : ℝ :=
  (n : ℝ) * radialDistancePotentialSecondDeriv b t

omit [I.Boundaryless] [MetricSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- Definitional unfolding of `radialLaplacianLowerBound`. -/
theorem radialLaplacianLowerBound_def (n : ℕ) (b t : ℝ) :
    radialLaplacianLowerBound n b t = (n : ℝ) * radialDistancePotentialSecondDeriv b t := by
  unfold radialLaplacianLowerBound
  rfl

omit [I.Boundaryless] [MetricSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- Away from `0` in `InRadialComparisonDomain b t`, `radialLaplacianLowerBound n b t` splits into
the tangential mean-curvature term `(n - 1) φ_b'(t) C_b(t)` plus the radial term `φ_b''(t)`. -/
theorem radialLaplacianLowerBound_eq_of_inRadialComparisonDomain (n : ℕ) {b t : ℝ}
    (hdom : InRadialComparisonDomain b t) :
    radialLaplacianLowerBound n b t =
      ((n : ℝ) - 1) * radialDistancePotentialDeriv b t * curvatureCotangent b t +
        radialDistancePotentialSecondDeriv b t := by
  rw [radialLaplacianLowerBound_def]
  have hsplit : (n : ℝ) * radialDistancePotentialSecondDeriv b t =
      ((n : ℝ) - 1) * radialDistancePotentialSecondDeriv b t +
        radialDistancePotentialSecondDeriv b t := by ring
  rw [hsplit, radialDistancePotentialSecondDeriv_eq_deriv_mul_curvatureCotangent hdom]
  ring

omit [IsRiemannianManifold I M] in
/-- At the center `p` of a normal ball, `laplaceBeltrami` of `radialPotentialOnNormalBall` equals
`radialLaplacianLowerBound (Module.finrank ℝ E) b 0`. -/
theorem laplaceBeltrami_radialPotentialOnNormalBall_self {b r : ℝ} {p : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) :
    laplaceBeltrami I (radialPotentialOnNormalBall I M b p r) p =
      radialLaplacianLowerBound (Module.finrank ℝ E) b 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let basis := stdOrthonormalBasis ℝ (TangentSpace I p)
  rw [laplaceBeltrami_eq_sum_hessian I _ p basis, radialLaplacianLowerBound_def]
  have hterm : ∀ i : Fin (Module.finrank ℝ (TangentSpace I p)),
      hessian I (radialPotentialOnNormalBall I M b p r) p (basis i) (basis i) =
        radialDistancePotentialSecondDeriv b 0 := fun i ↦ by
    rw [hessian_radialPotentialOnNormalBall_self hU (basis i), (basis.orthonormal).1 i, one_pow,
      mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    TauCeti.finrank_tangentSpace]

/-- **Unified Laplacian comparison for `radialPotentialOnNormalBall` on the entire normal ball**
(including at the center `p`). -/
theorem laplaceBeltrami_radialPotentialOnNormalBall_ge {b r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hr : InRadialComparisonDomain b r)
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b)
    (hq : q ∈ Metric.ball p r) :
    radialLaplacianLowerBound (Module.finrank ℝ E) b (dist p q) ≤
      laplaceBeltrami I (radialPotentialOnNormalBall I M b p r) q := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let basis := stdOrthonormalBasis ℝ (TangentSpace I q)
  rw [laplaceBeltrami_eq_sum_hessian I _ q basis, radialLaplacianLowerBound_def]
  have hsum :
      ∑ _i : Fin (Module.finrank ℝ (TangentSpace I q)),
          radialDistancePotentialSecondDeriv b (dist p q) ≤
        ∑ i : Fin (Module.finrank ℝ (TangentSpace I q)),
          hessian I (radialPotentialOnNormalBall I M b p r) q (basis i) (basis i) :=
    Finset.sum_le_sum fun i _ ↦ by
      have hcomp := hessian_radialPotentialOnNormalBall_ge hU hr hK hq (basis i)
      rwa [(basis.orthonormal).1 i, one_pow, mul_one] at hcomp
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    TauCeti.finrank_tangentSpace] using hsum

/-- **Off-center Laplacian comparison for `radialPotentialOnNormalBall`** in the expanded
`((dim M - 1) φ_b' C_b + φ_b'')` form for `q ∈ Metric.ball p r`, `q ≠ p`. -/
theorem laplaceBeltrami_radialPotentialOnNormalBall_ge_of_ne {b r : ℝ} {p q : M}
    (hU : IsNormalDomain I M p (Metric.ball 0 r)) (hr : InRadialComparisonDomain b r)
    (hK : ∀ u : TangentSpace I p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
      ∀ w : TangentSpace I (riemannianExp I M p (t • u)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (t • u)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • u)) t) ≤ b)
    (hq : q ∈ Metric.ball p r) (hne : q ≠ p) :
    ((Module.finrank ℝ E : ℝ) - 1) * radialDistancePotentialDeriv b (dist p q) *
        curvatureCotangent b (dist p q) + radialDistancePotentialSecondDeriv b (dist p q) ≤
      laplaceBeltrami I (radialPotentialOnNormalBall I M b p r) q := by
  have hpos : 0 < dist p q := dist_pos.mpr hne.symm
  have hlt : dist p q < r := by simpa only [dist_comm] using Metric.mem_ball.mp hq
  rw [← radialLaplacianLowerBound_eq_of_inRadialComparisonDomain (Module.finrank ℝ E)
    (hr.mono_right hpos hlt.le)]
  exact laplaceBeltrami_radialPotentialOnNormalBall_ge hU hr hK hq

end LaplacianComparison

/-! ### 3. Conjugate-time comparison, mean curvature, volume doubling, and Bonnet–Myers -/

section ConjugateAndRicciComparison

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Conjugate-point comparison (Rauch lower bound on the first conjugate time).**
Along a unit-speed radial geodesic `γ(s) = exp_p(s • v)` from `p` on a boundaryless `C^∞`
Riemannian manifold, if every radial sectional curvature containing `γ'(s)` is at most `κ` for
`0 < s < π / √κ` (or all `s > 0` when `κ ≤ 0`), then no conjugate point occurs before `π / √κ`
(and no conjugate point occurs at all when `κ ≤ 0`). -/
theorem firstConjugateTime_ge_of_sectionalCurvature_le [I.Boundaryless]
    (p : M) {v : TangentSpace I p} (hv : ‖v‖ = 1) (κ : ℝ)
    (hK : ∀ s : ℝ, 0 < s → (0 < κ → s < Real.pi / Real.sqrt κ) →
      ∀ w : TangentSpace I (riemannianExp I M p (s • v)),
        LinearIndependent ℝ ![w, curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • v)) s] →
        (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
          (riemannianExp I M p (s • v)) w
          (curveVelocity I (fun τ : ℝ ↦ riemannianExp I M p (τ • v)) s) ≤ κ) :
    (if 0 < κ then ENNReal.ofReal (Real.pi / Real.sqrt κ) else ⊤) ≤
      firstConjugateTime I M p v := by
  rw [firstConjugateTime_def]
  refine le_iInf₂ fun t ⟨ht, hconj⟩ ↦ ?_
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  by_contra hnot
  have hlt : 0 < κ → t < Real.pi / Real.sqrt κ := fun hκ ↦ by
    split_ifs at hnot
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ))).mp
      (lt_of_not_ge hnot)
  rcases isConjugateOn_iff.mp hconj with ⟨_, _, _, V, hV, hV0, hVt, s₀, hs₀, hVs₀⟩
  have hγ : IsGeodesicCurveOn I γ (Icc 0 t) := hV.isGeodesicCurveOn
  have h0_mem : (0 : ℝ) ∈ Icc 0 t := left_mem_Icc.mpr ht.le
  have ht_mem : t ∈ Icc 0 t := right_mem_Icc.mpr ht.le
  let W : endpointJacobiFieldSpace hγ 0 t :=
    ⟨hV.toJacobiFieldSpace, by simp [h0_mem, ht_mem, hV0, hVt]⟩
  have hV_orth : ∀ s ∈ Icc (0 : ℝ) t, ⟪V s, curveVelocityWithin I γ (Icc 0 t) s⟫_ℝ = 0 :=
    fun s hs ↦ by
      have horth := inner_endpointJacobiFieldSpace_velocity_eq_zero W isPreconnected_Icc
        h0_mem ht_mem ht.ne hs
      simpa only [W, hV.toJacobiFieldSpace_apply hs] using horth
  have hnorm0 : ‖curveVelocityWithin I γ (Icc 0 t) 0‖ = 1 := by
    have hγ0 : γ 0 = p := by simp only [γ, zero_smul, riemannianExp_zero]
    rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc ht 0 h0_mem)
      ((contMDiffAt_riemannianExp_smul_zero p v).mdifferentiableAt (by simp)
        |>.mdifferentiableWithinAt), curveVelocityWithin_univ]
    have hvel := curveVelocity_riemannianExp_smul_zero p v
    have hcongr : ∀ {x y : M} (h : x = y) (u : TangentSpace I x) (w : TangentSpace I y),
        HEq u w → ‖u‖ = ‖w‖ := by
      rintro x _ rfl u w heq
      cases heq
      rfl
    rw [hcongr hγ0 _ v (heq_of_eq hvel), hv]
  have hspeed_within : ∀ s ∈ Icc (0 : ℝ) t, ‖curveVelocityWithin I γ (Icc 0 t) s‖ = 1 :=
    fun s hs ↦ by
      rw [← hγ.norm_curveVelocityWithin_eq isPreconnected_Icc h0_mem hs, hnorm0]
  have hR_bound : ∀ s ∈ Ioo (0 : ℝ) t,
      ⟪(leviCivitaConnection I M).curvatureTensor (γ s) (V s)
        (curveVelocityWithin I γ (Icc 0 t) s) (curveVelocityWithin I γ (Icc 0 t) s),
        V s⟫_ℝ ≤ κ * ‖V s‖ ^ 2 := fun s hs ↦ by
    have hvel_eq : curveVelocityWithin I γ (Icc 0 t) s = curveVelocity I γ s :=
      curveVelocityWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hspeed : ‖curveVelocity I γ s‖ = 1 := by
      rw [← hvel_eq]
      exact hspeed_within s (Ioo_subset_Icc_self hs)
    have hKs := hK s hs.1 (fun hκ ↦ hs.2.trans (hlt hκ))
    have hnum := ((leviCivitaConnection I M).forall_sectionalCurvature_le_fixed_iff
      (isMetricCompatible_leviCivitaConnection I) (γ s) (curveVelocity I γ s) κ).mp hKs (V s)
    have hdet : (Matrix.gram ℝ ![V s, curveVelocity I γ s]).det = ‖V s‖ ^ 2 := by
      rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hspeed, one_pow, mul_one, ← hvel_eq, hV_orth s (Ioo_subset_Icc_self hs),
        zero_pow two_ne_zero, sub_zero]
    rw [hvel_eq, ← hdet]
    exact hnum
  have hsine_pos : ∀ s ∈ Ioc (0 : ℝ) t, 0 < curvatureSine κ s := fun s hs ↦
    curvatureSine_pos hs.1 fun hκ ↦ hs.2.trans_lt (hlt hκ)
  have hlog_deriv : ∀ b ∈ Ioc (0 : ℝ) t,
      curvatureCotangent κ b * ‖V b‖ ^ 2 ≤
        ⟪alongCurveWithin (leviCivitaConnection I M) γ V (Icc 0 t) b, V b⟫_ℝ := fun b hb ↦ by
    have hcomp := hV.curvatureCotangent_mul_norm_sq_le_inner_alongCurveWithin_self
      hb.1.le (Icc_subset_Icc_right hb.2) hV0
      (fun hκ ↦ by simpa only [sub_zero] using hb.2.trans_lt (hlt hκ))
      (fun s hs ↦ hR_bound s ⟨hs.1, hs.2.trans_le hb.2⟩)
    rw [sub_zero] at hcomp
    dsimp only [γ]
    exact hcomp
  let f : ℝ → ℝ := fun s ↦ ‖V s‖ ^ 2 / curvatureSine κ s ^ 2
  have hf_cont : ContinuousOn f (Ioc 0 t) := by
    refine ContinuousOn.div ?_ ?_ fun s hs ↦ pow_ne_zero 2 (hsine_pos s hs).ne'
    · intro s hs
      exact (hV.hasDerivWithinAt_norm_sq (Ioc_subset_Icc_self hs)).continuousWithinAt.mono
        Ioc_subset_Icc_self
    · exact ((continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_curvatureSine κ s).continuousAt).pow 2).continuousOn
  have hf_deriv : ∀ s ∈ interior (Ioc (0 : ℝ) t),
      HasDerivWithinAt f
        (2 * (⟪alongCurveWithin (leviCivitaConnection I M) γ V (Icc 0 t) s, V s⟫_ℝ -
          curvatureCotangent κ s * ‖V s‖ ^ 2) / curvatureSine κ s ^ 2)
        (interior (Ioc (0 : ℝ) t)) s := fun s hs ↦ by
    rw [interior_Ioc] at hs
    have hnum_d : HasDerivWithinAt (fun r ↦ ‖V r‖ ^ 2)
        (2 * ⟪alongCurveWithin (leviCivitaConnection I M) γ V (Icc 0 t) s, V s⟫_ℝ) (Ioo 0 t) s :=
      (hV.hasDerivWithinAt_norm_sq (Ioo_subset_Icc_self hs)).mono Ioo_subset_Icc_self
    have hden_d : HasDerivWithinAt (fun r ↦ curvatureSine κ r ^ 2)
        (2 * curvatureSine κ s * curvatureCosine κ s) (Ioo 0 t) s := by
      have hd := (hasDerivAt_curvatureSine κ s).pow 2
      have hds : HasDerivAt (fun r ↦ curvatureSine κ r ^ 2)
          (2 * curvatureSine κ s * curvatureCosine κ s) s := by
        convert hd using 1
        ring
      exact hds.hasDerivWithinAt
    have hs_pos := hsine_pos s (Ioo_subset_Ioc_self hs)
    have hdiv := hnum_d.div hden_d (pow_ne_zero 2 hs_pos.ne')
    rw [interior_Ioc]
    refine hdiv.congr_deriv ?_
    rw [curvatureCotangent_def]
    field_simp [hs_pos.ne']
  have hf_nonneg : ∀ s ∈ interior (Ioc (0 : ℝ) t),
      0 ≤ 2 * (⟪alongCurveWithin (leviCivitaConnection I M) γ V (Icc 0 t) s, V s⟫_ℝ -
        curvatureCotangent κ s * ‖V s‖ ^ 2) / curvatureSine κ s ^ 2 := fun s hs ↦ by
    rw [interior_Ioc] at hs
    have hs_ioc : s ∈ Ioc (0 : ℝ) t := Ioo_subset_Ioc_self hs
    exact div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (hlog_deriv s hs_ioc)))
      (sq_nonneg _)
  have hf_mono : MonotoneOn f (Ioc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 t) hf_cont hf_deriv hf_nonneg
  have hf_t : f t = 0 := by simp [f, hVt]
  have hV_zero_Icc : ∀ s ∈ Icc (0 : ℝ) t, V s = 0 := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · exact hV0
    · have hle : f s ≤ f t := hf_mono ⟨hs_pos, hs.2⟩ (right_mem_Ioc.mpr ht) hs.2
      rw [hf_t] at hle
      have hnn : 0 ≤ f s := div_nonneg (sq_nonneg _) (sq_nonneg _)
      have hf0 : f s = 0 := le_antisymm hle hnn
      have hnorm0 : ‖V s‖ ^ 2 = 0 :=
        (div_eq_zero_iff.mp hf0).resolve_right (pow_ne_zero 2 (hsine_pos s ⟨hs_pos, hs.2⟩).ne')
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  exact hVs₀ (hV_zero_Icc s₀ hs₀)

/-- **Global Rauch lower bound on `conjugateRadius`.**
On a boundaryless `C^∞` Riemannian manifold whose sectional curvature is everywhere bounded above
by `κ`, the conjugate radius is at least `π / √κ` when `κ > 0`, and `⊤` when `κ ≤ 0`. -/
theorem conjugateRadius_ge_of_sectionalCurvature_le [I.Boundaryless] (κ : ℝ)
    (hK : ∀ (x : M) (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v ≤ κ) :
    (if 0 < κ then ENNReal.ofReal (Real.pi / Real.sqrt κ) else ⊤) ≤ conjugateRadius I M := by
  rw [conjugateRadius_def]
  refine le_iInf₂ fun p v ↦ firstConjugateTime_ge_of_sectionalCurvature_le p
    (mem_sphere_zero_iff_norm.mp v.2) κ fun s _ _ w hli ↦ hK _ w _ hli

private theorem norm_curveVelocity_expRay_eq_one [I.Boundaryless]
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ}
    (hdom : r • v ∈ expDomain I M p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) r) :
    ‖curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t‖ = 1 := by
  have hsub : Icc (0 : ℝ) r ⊆ geodesicInterval I M p v :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr hdom)
  have ht_geo : t ∈ geodesicInterval I M p v := hsub ht
  have hev : (fun s ↦ riemannianExp I M p (s • v)) =ᶠ[𝓝 t] maximalGeodesic I M p v := by
    filter_upwards [isOpen_geodesicInterval.mem_nhds ht_geo] with s _
    exact riemannianExp_smul p v s
  have hpt : riemannianExp I M p (t • v) = maximalGeodesic I M p v t :=
    riemannianExp_smul p v t
  have hvel : curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t =
      curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t := by
    rw [hev.curveVelocity_eq,
      curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht_geo)]
  have hcongr : ∀ {x y : M} (h : x = y) (u : TangentSpace I x) (w : TangentSpace I y),
      HEq u w → ‖u‖ = ‖w‖ := by
    rintro x _ rfl u w heq
    cases heq
    rfl
  rw [hcongr hpt _ _ (heq_of_eq hvel), norm_curveVelocityWithin_maximalGeodesic ht_geo, hv]

/-- **Mean curvature comparison under a Ricci lower bound (without completeness).**
Along a unit-speed radial geodesic `γ(t) = exp_p(t • v)` strictly before `firstConjugateTime`, if
`Ric ≥ (n - 1) k g` and `0 < k → r < π / √k`, then
`geodesicSphereMeanCurvature I M p v r ≤ ((n : ℝ) - 1) * modelCotangent k r`. -/
theorem geodesicSphereMeanCurvature_le_modelCotangent [I.Boundaryless]
    (hdim : 1 ≤ Module.finrank ℝ E) {k : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (hk : 0 < k → r < Real.pi / Real.sqrt k) :
    geodesicSphereMeanCurvature I M p v r ≤
      ((Module.finrank ℝ E : ℝ) - 1) * modelCotangent k r := by
  have hle := geodesicSphereMeanCurvature_le hdim hv hr hdom hlt k hk
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..r, (modelSine k t / modelSine k r) ^ 2 *
      ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
        (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
        ((Module.finrank ℝ E : ℝ) - 1) * k) := by
    refine intervalIntegral.integral_nonneg hr.le fun t ht ↦ mul_nonneg (sq_nonneg _) ?_
    have hnorm := norm_curveVelocity_expRay_eq_one hv hdom ht
    have hric := hRic (riemannianExp I M p (t • v))
      (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
    rw [hnorm, one_pow, mul_one] at hric
    linarith
  linarith

/-- **Radial area density comparison before the first conjugate time (without completeness).**
Under `Ric ≥ (n - 1) k g` and `0 < k → r < π / √k`, for `0 < r` before `firstConjugateTime`,
`radialAreaDensity I M p v r ≤ (modelSine k r) ^ (n - 1)`. -/
theorem radialAreaDensity_le_modelSine_pow_before_conjugate [I.Boundaryless]
    (hdim : 1 ≤ Module.finrank ℝ E) {k : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {p : M} {v : TangentSpace I p} (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r)
    (hdom : r • v ∈ expDomain I M p) (hlt : ENNReal.ofReal r < firstConjugateTime I M p v)
    (hk : 0 < k → r < Real.pi / Real.sqrt k) :
    radialAreaDensity I M p v r ≤ (modelSine k r) ^ (Module.finrank ℝ E - 1) := by
  have hle := radialAreaDensity_le_exp_integral hdim hv hr hdom hlt k hk
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
      (modelSine k t / modelSine k τ) ^ 2 *
        ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
          (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
          (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
          ((Module.finrank ℝ E : ℝ) - 1) * k) := by
    refine intervalIntegral.integral_nonneg hr.le fun τ hτ ↦ ?_
    refine intervalIntegral.integral_nonneg hτ.1 fun t ht ↦ mul_nonneg (sq_nonneg _) ?_
    have hnorm := norm_curveVelocity_expRay_eq_one hv hdom ⟨ht.1, ht.2.trans hτ.2⟩
    have hric := hRic (riemannianExp I M p (t • v))
      (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
    rw [hnorm, one_pow, mul_one] at hric
    linarith
  have hexp_le : Real.exp (-∫ τ in (0 : ℝ)..r, ∫ t in (0 : ℝ)..τ,
      (modelSine k t / modelSine k τ) ^ 2 *
        ((leviCivitaConnection I M).ricciTensor (riemannianExp I M p (t • v))
          (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t)
          (curveVelocity I (fun s ↦ riemannianExp I M p (s • v)) t) -
          ((Module.finrank ℝ E : ℝ) - 1) * k)) ≤ 1 :=
    (Real.exp_le_exp.mpr (neg_nonpos.mpr hint_nn)).trans_eq Real.exp_zero
  have hs_nn : 0 ≤ (modelSine k r) ^ (Module.finrank ℝ E - 1) :=
    pow_nonneg (modelSine_pos hr hk).le _
  calc
    radialAreaDensity I M p v r
      ≤ _ * (modelSine k r) ^ (Module.finrank ℝ E - 1) := hle
    _ ≤ 1 * (modelSine k r) ^ (Module.finrank ℝ E - 1) := mul_le_mul_of_nonneg_right hexp_le hs_nn
    _ = (modelSine k r) ^ (Module.finrank ℝ E - 1) := one_mul _

/-- **Bishop–Gromov volume ratio inequality** for `0 < r ≤ R`:
`Vol(B(p, R)) / Vol(B(p, r)) ≤ V_K(R) / V_K(r)`. -/
theorem riemannianVolume_ball_ratio_le_modelBallVolume [I.Boundaryless] [IsRiemannianManifold I M]
    [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p R) /
        (TauCeti.riemannianVolume I M).real (Metric.ball p r) ≤
      modelBallVolume (Module.finrank ℝ E) K R / modelBallVolume (Module.finrank ℝ E) K r := by
  have hdoub := riemannianVolume_ball_doubling hdim hRic p hr hrR
  rcases eq_or_lt_of_le (MeasureTheory.measureReal_nonneg (μ := TauCeti.riemannianVolume I M)
      (s := Metric.ball p r)) with hr0 | hr_pos
  · have hVR_nn : 0 ≤ modelBallVolume (Module.finrank ℝ E) K R :=
      (modelBallVolume_pos (by omega) (hr.trans_le hrR)).le
    have hVr_nn : 0 ≤ modelBallVolume (Module.finrank ℝ E) K r :=
      (modelBallVolume_pos (by omega) hr).le
    rw [← hr0, div_zero]
    exact div_nonneg hVR_nn hVr_nn
  · exact (div_le_iff₀ hr_pos).mpr hdoub

/-- **Packaged Bonnet–Myers theorem:** under `Ric ≥ (n - 1) k g` (`n ≥ 2`, `k > 0`) on a complete
boundaryless `C^∞` Riemannian manifold, `M` is compact, has diameter at most `π / √k`, and has
finite fundamental group at every basepoint. -/
theorem diam_le_and_finite_fundamentalGroup_of_ricciTensor_ge [I.Boundaryless]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x v v) :
    CompactSpace M ∧ Metric.diam (Set.univ : Set M) ≤ Real.pi / Real.sqrt k ∧
      ∀ p : M, Finite (FundamentalGroup M p) :=
  ⟨compactSpace_of_completeSpace_of_ricciTensor_ge hn hk hRic,
    diam_le_pi_div_sqrt_of_completeSpace_of_ricciTensor_ge hn hk hRic,
    fun p ↦ finite_fundamentalGroup_of_completeSpace_of_ricciTensor_ge hn hk hRic p⟩

end ConjugateAndRicciComparison

/-! ### 4. Busemann–horofunction and systole–deck bridges -/

section BusemannAndSystole

/-- `TauCeti.busemannFun` agrees pointwise with `Metric.busemannRay` for every isometric ray. -/
theorem busemannFun_eq_busemannRay {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hγ : Metric.IsIsometricRay γ) (x : X) :
    TauCeti.busemannFun γ x = Metric.busemannRay γ x :=
  tendsto_nhds_unique
    (TauCeti.tendsto_sub_busemannFun
      (fun _ _ hs ht ↦ Metric.isIsometricRay_iff.mp hγ hs ht) x)
    (Metric.tendsto_dist_sub_busemannRay hγ x)

/-- Along an isometric ray `γ`, the basepointed horofunction `Metric.horofunctionMap b (γ t) x`
converges as `t → ∞` to `TauCeti.busemannFun γ x - TauCeti.busemannFun γ b`. -/
theorem tendsto_horofunctionMap_busemannFun {X : Type*} [PseudoMetricSpace X] (b : X)
    {γ : ℝ → X} (hγ : Metric.IsIsometricRay γ) (x : X) :
    Tendsto (fun t : ℝ ↦ Metric.horofunctionMap b (γ t) x) atTop
      (𝓝 (TauCeti.busemannFun γ x - TauCeti.busemannFun γ b)) := by
  have h1 := TauCeti.tendsto_sub_busemannFun
    (fun _ _ hs ht ↦ Metric.isIsometricRay_iff.mp hγ hs ht) x
  have h2 := TauCeti.tendsto_sub_busemannFun
    (fun _ _ hs ht ↦ Metric.isIsometricRay_iff.mp hγ hs ht) b
  refine (h1.sub h2).congr fun t ↦ ?_
  simp only [Metric.horofunctionMap_apply]
  ring

/-- On any pseudometric space, the Busemann point `Metric.busemannPoint b γ hγ.isAlmostGeodesic`
evaluates to `TauCeti.busemannFun γ x - TauCeti.busemannFun γ b`. -/
theorem busemannPoint_apply_eq_busemannFun {X : Type*} [PseudoMetricSpace X] (b : X)
    {γ : ℝ → X} (hγ : Metric.IsIsometricRay γ) (x : X) :
    (Metric.busemannPoint b γ hγ.isAlmostGeodesic).1 x =
      TauCeti.busemannFun γ x - TauCeti.busemannFun γ b :=
  tendsto_nhds_unique (Metric.tendsto_horofunctionMap_busemannPoint b γ hγ.isAlmostGeodesic x)
    (tendsto_horofunctionMap_busemannFun b hγ x)

/-- When `γ 0 = b`, `Metric.busemannRayPoint b γ hγ h0` evaluates directly to
`TauCeti.busemannFun γ x`. -/
theorem busemannRayPoint_apply_eq_busemannFun {X : Type*} [PseudoMetricSpace X] (b : X)
    {γ : ℝ → X} (hγ : Metric.IsIsometricRay γ) (h0 : γ 0 = b) (x : X) :
    (Metric.busemannRayPoint b γ hγ h0).1 x = TauCeti.busemannFun γ x := by
  rw [Metric.busemannRayPoint_apply, busemannFun_eq_busemannRay hγ x]

/-- Under nonnegative Ricci curvature on a complete boundaryless `C^∞` Riemannian manifold,
`Metric.busemannRay γ` is barrier-superharmonic in Calabi's sense. -/
theorem isBarrierSuperharmonic_busemannRay_of_ricciTensor_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} (hγ : Metric.IsIsometricRay γ) :
    IsBarrierSuperharmonic I (Metric.busemannRay γ) := by
  have heq : Metric.busemannRay γ = TauCeti.busemannFun γ :=
    funext fun x ↦ (busemannFun_eq_busemannRay hγ x).symm
  rw [heq]
  exact TauCeti.isBarrierSuperharmonic_busemannFun hRic
    (fun _ _ hs ht ↦ Metric.isIsometricRay_iff.mp hγ hs ht)

/-- **Splitting-precursor identity for geodesic lines under `Ric ≥ 0`:**
On a complete connected boundaryless `(n + 1)`-dimensional `C^∞` Riemannian manifold with
`Ric ≥ 0`, the Abresch–Gromoll excess `Metric.busemannExcess γ x` of any isometric line `γ`
vanishes identically. -/
theorem busemannExcess_eq_zero_of_ricciTensor_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} (hγ : Metric.IsIsometricLine γ) (x : M) :
    Metric.busemannExcess γ x = 0 := by
  rw [Metric.busemannExcess_def, Metric.busemannPos_def, Metric.busemannNeg_def,
    ← busemannFun_eq_busemannRay hγ.isIsometricRay x,
    ← busemannFun_eq_busemannRay hγ.isIsometricRay_neg x]
  exact TauCeti.busemannFun_add_reverse_eq_zero hdim hRic
    (Metric.isIsometricLine_iff.mp hγ) x

/-- **Systole upper bound via deck transformations:**
If `p : M' → M` is a covering map and a local Riemannian isometry from a preconnected Riemannian
manifold `M'`, then `riemannianSystole I M ≤ coveringDeckSystole p`. -/
theorem riemannianSystole_le_coveringDeckSystole
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {M' : Type*} [PseudoEMetricSpace M'] [ChartedSpace H' M'] [PreconnectedSpace M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace J x)] [IsRiemannianManifold J M']
    {p : M' → M} (hp_cov : IsCoveringMap p) (hp_iso : IsLocalRiemannianIsometry J I p) :
    riemannianSystole I M ≤ coveringDeckSystole p := by
  refine le_coveringDeckSystole_of_forall fun x α hα ↦ ?_
  rw [IsRiemannianManifold.out (I := J) x (α.1 x),
    riemannianEDist_eq_iInf_pathELength_piecewise_zero_one]
  refine le_iInf fun γ' ↦ le_iInf fun hγ' ↦ le_iInf fun h0 ↦ le_iInf fun h1 ↦ ?_
  have hcomp_piece : IsPiecewiseContMDiffOn I 1 (p ∘ γ') 0 1 := by
    obtain ⟨k, τ, hτ0, hτ1, hτlt, hpieces⟩ := hγ'.exists_partition
    refine IsPiecewiseContMDiffOn.of_partition τ hτ0 hτ1 hτlt fun i ↦ ?_
    exact (hp_iso.contMDiff.of_le (by simp)).comp_contMDiffOn (hpieces i)
  have hcomp_loop : (p ∘ γ') 0 = (p ∘ γ') 1 := by
    simp only [Function.comp_apply, h0, h1]
    exact (congrFun α.2 x).symm
  have hcomp_nc : ¬ IsContractibleLoop (p ∘ γ') := by
    intro hcon
    have hlift_eq := lift_eq_of_isContractibleLoop hp_cov hcon hγ'.continuousOn fun _ _ ↦ rfl
    rw [h0, h1] at hlift_eq
    exact hα (TauCeti.Deck.eq_of_apply_eq hp_cov α 1 hlift_eq)
  have hnc : IsNonContractiblePiecewiseLoop I (p ∘ γ') :=
    (isNonContractiblePiecewiseLoop_iff I (p ∘ γ')).mpr ⟨hcomp_piece, hcomp_loop, hcomp_nc⟩
  calc
    riemannianSystole I M ≤ pathELength I (p ∘ γ') 0 1 := riemannianSystole_le_pathELength hnc
    _ = pathELength J γ' 0 1 :=
      PaperLib.Riemannian.IsPiecewiseContMDiffOn.pathELength_comp_of_isLocalRiemannianIsometry
        hp_iso hγ'

private theorem contMDiffOn_lift_of_isLocalDiffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {p : M' → M} (hp_loc : IsLocalDiffeomorph J I 1 p)
    {γ : ℝ → M} {γ' : ℝ → M'} {u v : ℝ}
    (hγ'_cont : ContinuousOn γ' (Icc u v))
    (hlift : ∀ t ∈ Icc u v, p (γ' t) = γ t)
    (hpiece : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v)) :
    ContMDiffOn 𝓘(ℝ, ℝ) J 1 γ' (Icc u v) := by
  intro t ht
  let Φ := (hp_loc (γ' t)).localInverse
  have ht_src : p (γ' t) ∈ Φ.source := (hp_loc (γ' t)).localInverse_mem_source
  have ht_tgt : γ' t ∈ Φ.target := (hp_loc (γ' t)).localInverse_mem_target
  have hmem_nhds : {s : ℝ | γ' s ∈ Φ.target ∧ p (γ' s) ∈ Φ.source} ∈ 𝓝[Icc u v] t := by
    have hp_cont : ContinuousAt p (γ' t) := (hp_loc (γ' t)).contMDiffAt.continuousAt
    have h1 : γ' ⁻¹' Φ.target ∈ 𝓝[Icc u v] t :=
      (hγ'_cont t ht) (Φ.toOpenPartialHomeomorph.open_target.mem_nhds ht_tgt)
    have h2 : (p ∘ γ') ⁻¹' Φ.source ∈ 𝓝[Icc u v] t :=
      (hp_cont.comp_continuousWithinAt (hγ'_cont t ht)) (Φ.open_source.mem_nhds ht_src)
    exact Filter.inter_mem h1 h2
  have hev : γ' =ᶠ[𝓝[Icc u v] t] Φ ∘ γ := by
    refine Filter.mem_of_superset (Filter.inter_mem hmem_nhds self_mem_nhdsWithin) fun s hs ↦ ?_
    calc
      γ' s = Φ (p (γ' s)) := ((hp_loc (γ' t)).localInverse_left_inv hs.1.1).symm
      _ = Φ (γ s) := by rw [hlift s hs.2]
  have hΦ_src : γ t ∈ Φ.source := by rwa [hlift t ht] at ht_src
  have hΦ_at : ContMDiffWithinAt 𝓘(ℝ, ℝ) J 1 (Φ ∘ γ) (Icc u v) t :=
    (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hΦ_src)).comp_contMDiffWithinAt
      t (hpiece t ht)
  refine hΦ_at.congr_of_eventuallyEq hev ?_
  simp only [Function.comp_apply, ← hlift t ht]
  exact ((hp_loc (γ' t)).localInverse_left_inv ht_tgt).symm

/-- **Systole lower bound via deck transformations:**
If `p : M' → M` is a regular covering map and a local Riemannian isometry from a simply
connected boundaryless Riemannian manifold `M'` (`CompleteSpace F`), then
`coveringDeckSystole p ≤ riemannianSystole I M`. -/
theorem coveringDeckSystole_le_riemannianSystole
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {M' : Type*} [PseudoEMetricSpace M'] [ChartedSpace H' M'] [SimplyConnectedSpace M']
    [IsManifold J 1 M'] [RiemannianBundle (fun x : M' ↦ TangentSpace J x)]
    [IsRiemannianManifold J M']
    {p : M' → M} (hp_cov : IsCoveringMap p) (hreg : TauCeti.Deck.IsRegular p)
    (hp_iso : IsLocalRiemannianIsometry J I p) :
    coveringDeckSystole p ≤ riemannianSystole I M := by
  have hp_loc : IsLocalDiffeomorph J I 1 p := by
    refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq (hp_iso.contMDiff.of_le (by simp)) le_rfl
      fun y ↦ ?_
    obtain ⟨e, he⟩ := hp_iso.exists_linearIsometryEquiv_eq_mfderiv y
    exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext he⟩
  refine le_riemannianSystole_of_forall fun γ hγ ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hreg.nonempty_fiber (γ 0)
  obtain ⟨γ', hγ'_cont, hγ'0, hlift⟩ :=
    exists_lift_Icc_of_isCoveringMap hp_cov hγ.continuousOn hx₀
  have hsame : p (γ' 0) = p (γ' 1) := by
    rw [hlift 0 (left_mem_Icc.mpr zero_le_one), hlift 1 (right_mem_Icc.mpr zero_le_one),
      hγ.loop_eq]
  obtain ⟨α, hα_eq⟩ := hreg.exists_apply_eq hsame
  have hα_ne : α ≠ 1 := by
    intro h1
    rw [h1] at hα_eq
    have hcon := (isContractibleLoop_iff_lift_eq hp_cov hγ'_cont hlift).mpr hα_eq.symm
    exact hγ.not_isContractibleLoop hcon
  have hγ'_piece : IsPiecewiseContMDiffOn J 1 γ' 0 1 := by
    have hsub : ∀ u v : ℝ, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) →
        Icc u v ⊆ Icc (0 : ℝ) 1 → IsPiecewiseContMDiffOn J 1 γ' u v := fun u v huv hpc hIcc ↦
      IsPiecewiseContMDiffOn.of_contMDiffOn huv
        (contMDiffOn_lift_of_isLocalDiffeomorph hp_loc (hγ'_cont.mono hIcc)
          (fun t ht ↦ hlift t (hIcc ht)) hpc)
    have hind : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 → IsPiecewiseContMDiffOn J 1 γ' 0 1 := by
      refine hγ.isPiecewiseContMDiffOn.induction_on
        (P := fun u v ↦ Icc u v ⊆ Icc (0 : ℝ) 1 → IsPiecewiseContMDiffOn J 1 γ' u v)
        hsub fun u v w huv hvw h1 h2 hIcc ↦ ?_
      have hleft : Icc u v ⊆ Icc (0 : ℝ) 1 := (Icc_subset_Icc_right hvw.le).trans hIcc
      have hright : Icc v w ⊆ Icc (0 : ℝ) 1 := (Icc_subset_Icc_left huv.le).trans hIcc
      exact (h1 hleft).trans (h2 hright)
    exact hind Subset.rfl
  have hlen : pathELength J γ' 0 1 = pathELength I γ 0 1 := by
    rw [← PaperLib.Riemannian.IsPiecewiseContMDiffOn.pathELength_comp_of_isLocalRiemannianIsometry
        hp_iso hγ'_piece,
      pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hev : (p ∘ γ') =ᶠ[𝓝 t] γ := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hlift s hs
    have hpt : (p ∘ γ') t = γ t := hlift t (Ioo_subset_Icc_self ht)
    have hnorm_cast : ∀ {x y : M} (h : x = y) (w : TangentSpace I x),
        ‖tangentSpaceCast I x y w‖ₑ = ‖w‖ₑ := by
      rintro x _ rfl w
      rfl
    simp only [hev.mfderiv_eq, ContinuousLinearMap.coe_comp, Function.comp_apply]
    exact hnorm_cast hpt.symm ((mfderiv% γ t) 1)
  calc
    coveringDeckSystole p ≤ edist (γ' 0) (α.1 (γ' 0)) := coveringDeckSystole_le_edist (γ' 0) hα_ne
    _ = edist (γ' 0) (γ' 1) := by rw [hα_eq]
    _ ≤ pathELength J γ' 0 1 :=
      PaperLib.Riemannian.IsPiecewiseContMDiffOn.edist_le_pathELength hγ'_piece
    _ = pathELength I γ 0 1 := hlen

/-- **Equality of Riemannian systole and universal-cover deck systole:**
For a regular covering map `p : M' → M` that is a local Riemannian isometry from a simply
connected boundaryless Riemannian manifold `M'`, `riemannianSystole I M = coveringDeckSystole p`.
-/
theorem riemannianSystole_eq_coveringDeckSystole
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {M' : Type*} [PseudoEMetricSpace M'] [ChartedSpace H' M'] [SimplyConnectedSpace M']
    [IsManifold J 1 M'] [RiemannianBundle (fun x : M' ↦ TangentSpace J x)]
    [IsRiemannianManifold J M']
    {p : M' → M} (hp_cov : IsCoveringMap p) (hreg : TauCeti.Deck.IsRegular p)
    (hp_iso : IsLocalRiemannianIsometry J I p) :
    riemannianSystole I M = coveringDeckSystole p :=
  le_antisymm (riemannianSystole_le_coveringDeckSystole hp_cov hp_iso)
    (coveringDeckSystole_le_riemannianSystole hp_cov hreg hp_iso)

end BusemannAndSystole

/-! ### 5. Non-degenerate witnesses and sharpness -/

section Witnesses

/-- **Exact Euclidean distance Laplacian.**
For every `d : ℕ` and distinct points `p ≠ z` in `EuclideanSpace ℝ (Fin (d + 1))`,
`laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z = (d : ℝ) / dist p z`. -/
theorem laplaceBeltrami_dist_euclideanSpace_eq (d : ℕ)
    {p z : EuclideanSpace ℝ (Fin (d + 1))} (hne : z ≠ p) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z =
      (d : ℝ) / dist p z := by
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 2 (EuclideanSpace ℝ (Fin (d + 1))) :=
    IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 1
      (EuclideanSpace ℝ (Fin (d + 1)))
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hdist_pos : 0 < dist p z := dist_pos.mpr hne.symm
  have hU := isNormalDomain_ball_model_space p (by linarith : 0 < dist p z + 1)
  have hz_ball : z ∈ Metric.ball p (dist p z + 1) := by
    rw [Metric.mem_ball, dist_comm]; linarith
  have hdist_c2 :
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) 𝓘(ℝ) 2 (dist p) z :=
    (contMDiffAt_dist_of_mem_ball_ne hU hz_ball hne).of_le (by simp)
  have hgrad_norm := norm_mgradient_dist_eq_one hU hz_ball hne
  let basis := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) z)
  let g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ ‖x + (-p)‖ ^ 2
  have hg_sm : ContDiff ℝ 2 g := (contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)
  have hsq_eq : (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (dist p x) ^ 2) = g := by
    funext x
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg]
  have hlap_sq :
      laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (dist p x) ^ 2) z = 2 * ((d : ℝ) + 1) := by
    rw [hsq_eq, laplaceBeltrami_eq_laplacian hg_sm z]
    dsimp only [g]
    rw [TauCeti.laplacian_comp_add_right
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖y‖ ^ 2) (-p)]
    dsimp only
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
  have hsum :
      laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (dist p x) ^ 2) z =
        2 * ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z‖ ^ 2 +
          2 * dist p z * laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z := by
    rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) _ z basis]
    have hterm : ∀ i,
        hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
            (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (dist p x) ^ 2) z (basis i) (basis i) =
          2 * (inner ℝ
            (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z) (basis i)) ^ 2 +
            2 * dist p z *
              hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z (basis i) (basis i) :=
      fun i ↦ by
        rw [hessian_sq hdist_c2 (basis i) (basis i), ← inner_mgradient]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hparseval :
        ∑ i, (inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z)
          (basis i)) ^ 2 =
          ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z‖ ^ 2 :=
      basis.sum_sq_inner_left (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z)
    rw [hparseval, ← laplaceBeltrami_eq_sum_hessian
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z basis]
  rw [hlap_sq, hgrad_norm, one_pow, mul_one] at hsum
  have hmul :
      2 * dist p z * laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z =
        2 * (d : ℝ) := by
    linarith
  have hmul' :
      (2 * dist p z) * laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (dist p) z =
        (2 * dist p z) * ((d : ℝ) / dist p z) := by
    rw [hmul]
    field_simp [hdist_pos.ne']
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hdist_pos.ne') hmul'

/-- **Flat Euclidean Laplacian witness for the smooth radial comparison potential (`b = 0`).**
For any `d : ℕ`, `p : EuclideanSpace ℝ (Fin (d + 1))`, and `q ∈ Metric.ball p r`,
`laplaceBeltrami 𝓘(ℝ, _) (radialPotentialOnNormalBall ... 0 p r) q = 2 * ((d : ℝ) + 1)`,
attaining exact equality in `laplaceBeltrami_radialPotentialOnNormalBall_ge`. -/
theorem laplaceBeltrami_radialPotentialOnNormalBall_euclideanSpace_eq (d : ℕ) {r : ℝ}
    {p q : EuclideanSpace ℝ (Fin (d + 1))}
    (hq : q ∈ Metric.ball p r) :
    laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (radialPotentialOnNormalBall 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
        (EuclideanSpace ℝ (Fin (d + 1))) 0 p r) q = 2 * ((d : ℝ) + 1) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hq)
  have hU := isNormalDomain_ball_model_space p hr
  let g : E → ℝ := fun x ↦ ‖x + (-p)‖ ^ 2
  have hev : radialPotentialOnNormalBall 𝓘(ℝ, E) E 0 p r =ᶠ[𝓝 q] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hq] with x hx
    rw [radialPotentialOnNormalBall_eq_radialDistancePotential hU hx,
      radialDistancePotential_zero_left, dist_comm, dist_eq_norm, sub_eq_add_neg]
  have hpot_c2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2
      (radialPotentialOnNormalBall 𝓘(ℝ, E) E 0 p r) q :=
    ((contMDiffOn_radialPotentialOnNormalBall hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hq)).of_le (by simp)
  have hg_sm : ContDiff ℝ 2 g := (contDiff_norm_sq ℝ).comp (contDiff_id.add contDiff_const)
  rw [laplaceBeltrami_eq_of_eventuallyEq hpot_c2 hg_sm.contDiffAt.contMDiffAt hev,
    laplaceBeltrami_eq_laplacian hg_sm q]
  dsimp only [g]
  rw [TauCeti.laplacian_comp_add_right (fun y : E ↦ ‖y‖ ^ 2) (-p)]
  dsimp only
  rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]

/-- **Sharpness witness for the curvature bound in Laplacian comparison.**
In flat `EuclideanSpace ℝ (Fin 3)` (sectional curvature `0`), for every strictly negative model
curvature `b < 0` and every `z ≠ 0`, `1 / dist 0 z < curvatureCotangent b (dist 0 z)` and the
Laplacian comparison inequality `2 * curvatureCotangent b (dist 0 z) ≤ laplaceBeltrami (dist 0) z`
fails. -/
theorem not_laplaceBeltrami_dist_ge_euclideanSpace_of_neg {b : ℝ} (hb : b < 0)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    ¬ (((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) *
        curvatureCotangent b (dist (0 : EuclideanSpace ℝ (Fin 3)) z) ≤
      laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (dist (0 : EuclideanSpace ℝ (Fin 3))) z) := by
  have hlap : laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (dist (0 : EuclideanSpace ℝ (Fin 3))) z = 2 / dist (0 : EuclideanSpace ℝ (Fin 3)) z := by
    simpa only [Nat.cast_ofNat] using laplaceBeltrami_dist_euclideanSpace_eq 2 hz
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  rw [hlap, hdim]
  set r : ℝ := dist (0 : EuclideanSpace ℝ (Fin 3)) z
  have hr : 0 < r := dist_pos.mpr hz.symm
  have hcot_gt : 1 / r < curvatureCotangent b r := by
    rw [curvatureCotangent_of_neg hb]
    set a : ℝ := Real.sqrt (-b)
    have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hb)
    set u : ℝ := a * r
    have hu : 0 < u := mul_pos ha hr
    have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    have hlt_cosh : Real.sinh u < u * Real.cosh u := by
      let g : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
      have hg_deriv : ∀ x : ℝ, HasDerivAt g (x * Real.sinh x) x := fun x ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t)
            (1 * Real.cosh x + x * Real.sinh x) x :=
          (hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)
        have h2 := Real.hasDerivAt_sinh x
        convert h1.sub h2 using 1
        ring
      have hg_mono : StrictMonoOn g (Ici 0) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
          (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x).hasDerivWithinAt)
          (fun x hx ↦ by
            rw [interior_Ici] at hx
            exact mul_pos hx (Real.sinh_pos_iff.mpr hx))
      have hg0 : g 0 = 0 := by simp [g]
      have hgu := hg_mono (Set.mem_Ici.mpr le_rfl) hu.le hu
      rw [hg0] at hgu
      exact sub_pos.mp hgu
    have heq : a * (Real.cosh u / Real.sinh u) = (u * Real.cosh u) / (r * Real.sinh u) := by
      dsimp only [u]
      field_simp [hr.ne', hsinh_pos.ne']
    rw [heq, div_lt_div_iff₀ hr (mul_pos hr hsinh_pos)]
    linarith [mul_lt_mul_of_pos_right hlt_cosh hr]
  intro hle
  have h2 : 2 / r < 2 * curvatureCotangent b r := by
    have hmul := mul_lt_mul_of_pos_left hcot_gt zero_lt_two
    simpa only [mul_one_div] using hmul
  linarith

/-- **Space-form normal-ball Laplacian comparison witness.**
For every curvature `b : ℝ`, dimension parameter `d : ℕ`, and `r` with
`InRadialComparisonDomain b r`, there exists a complete `(d + 1)`-dimensional `C^∞` boundaryless
Riemannian manifold `(N, p)` of constant sectional curvature `b` whose ball `Metric.ball 0 r` is
a normal domain at `p`, satisfying both the distance Laplacian comparison bound on `ball p r \ {p}`
and the smooth radial potential Laplacian comparison bound on all of `ball p r`. -/
private theorem exists_spaceForm_normalBall_laplaceBeltrami_witness (b : ℝ) (d : ℕ) {r : ℝ}
    (hr : InRadialComparisonDomain b r) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : Fact (Module.finrank ℝ F = d + 1))
      (N : Type) (_ : MetricSpace N) (_ : CompleteSpace N) (_ : ChartedSpace F N)
      (_ : IsManifold 𝓘(ℝ, F) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ∞ F (fun y : N ↦ TangentSpace 𝓘(ℝ, F) y))
      (_ : IsRiemannianManifold 𝓘(ℝ, F) N)
      (p : N),
      (∀ z ∈ Metric.ball p r, z ≠ p →
        ((d : ℝ)) * curvatureCotangent b (dist p z) ≤
          laplaceBeltrami 𝓘(ℝ, F) (dist p) z) ∧
      (∀ q ∈ Metric.ball p r,
        radialLaplacianLowerBound (d + 1) b (dist p q) ≤
          laplaceBeltrami 𝓘(ℝ, F) (radialPotentialOnNormalBall 𝓘(ℝ, F) N b p r) q) := by
  obtain ⟨F, _, _, _, hdim, N, _, hcomp, _, _, _, _, _, p, hcurv, hU⟩ :=
    TauCeti.exists_spaceForm_normalBall b d hr
  refine ⟨F, inferInstance, inferInstance, inferInstance, hdim, N, inferInstance, hcomp,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, p, ?_, ?_⟩
  · intro z hz hnez
    have hlt : dist p z < r := by simpa only [dist_comm] using Metric.mem_ball.mp hz
    have hpos : 0 < dist p z := dist_pos.mpr hnez.symm
    have hdom_z := hr.mono_right hpos hlt.le
    have hK : let v := riemannianLog 𝓘(ℝ, F) N p (Metric.ball 0 r) z
        let u := ‖v‖⁻¹ • v
        ∀ t ∈ Ioo (0 : ℝ) (dist p z),
          ∀ w : TangentSpace 𝓘(ℝ, F) (riemannianExp 𝓘(ℝ, F) N p (t • u)),
            LinearIndependent ℝ ![w,
              curveVelocity 𝓘(ℝ, F) (fun τ : ℝ ↦ riemannianExp 𝓘(ℝ, F) N p (τ • u)) t] →
            (leviCivitaConnection 𝓘(ℝ, F) N).sectionalCurvature
              (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F))
              (riemannianExp 𝓘(ℝ, F) N p (t • u)) w
              (curveVelocity 𝓘(ℝ, F)
                (fun τ : ℝ ↦ riemannianExp 𝓘(ℝ, F) N p (τ • u)) t) ≤ b :=
      fun t _ w hli ↦
        le_of_eq ((hcurv.hasSectionalCurvatureAt _).sectionalCurvature_eq _ _ hli)
    have hlap := laplaceBeltrami_dist_ge_curvatureCotangent hU hz hnez
      hdom_z.lt_pi_div_sqrt_of_pos hK
    have hdim_sub : (Module.finrank ℝ F : ℝ) - 1 = d := by
      rw [hdim.out, Nat.cast_add, Nat.cast_one]
      ring
    rwa [hdim_sub] at hlap
  · intro q hq
    have hK : ∀ u : TangentSpace 𝓘(ℝ, F) p, ‖u‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) r,
        ∀ w : TangentSpace 𝓘(ℝ, F) (riemannianExp 𝓘(ℝ, F) N p (t • u)),
          LinearIndependent ℝ ![w,
            curveVelocity 𝓘(ℝ, F) (fun τ : ℝ ↦ riemannianExp 𝓘(ℝ, F) N p (τ • u)) t] →
          (leviCivitaConnection 𝓘(ℝ, F) N).sectionalCurvature
            (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, F))
            (riemannianExp 𝓘(ℝ, F) N p (t • u)) w
            (curveVelocity 𝓘(ℝ, F)
              (fun τ : ℝ ↦ riemannianExp 𝓘(ℝ, F) N p (τ • u)) t) ≤ b :=
      fun _ _ t _ w hli ↦
        le_of_eq ((hcurv.hasSectionalCurvatureAt _).sectionalCurvature_eq _ _ hli)
    have hlap := laplaceBeltrami_radialPotentialOnNormalBall_ge hU hr hK hq
    rwa [hdim.out] at hlap

end Witnesses

end PaperLib.RiemannianComparison

end
