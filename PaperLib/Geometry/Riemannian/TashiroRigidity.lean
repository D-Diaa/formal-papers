/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AlongCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.DifferentiatedSymmetries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Sphere.Connected

/-!
# Scalar-Hessian Equations and Tashiro's Euclidean Rigidity Theorem

Formalization under standard Lean axioms of local curvature identities, geodesic convexity, and
**Tashiro's Euclidean rigidity theorem** for $\mathrm{Hess}\,f = \lambda g$ on Riemannian
manifolds:
1. **Local identities**: $\nabla_u \nabla f = \lambda u$, $\Delta f = n\lambda$, local-isometry
   pullback, $R(u, v)\nabla f = 0$, $\mathrm{Ric}(\nabla f, \cdot) = 0$, and
   $(\nabla_{\nabla f} R)(u, v)w = -2\lambda R(u, v)w$ via the second Bianchi identity.
2. **Geodesic evolution & unique critical point**: geodesic gradient/quadratic formulas, radial
   coercivity, compact sublevels ($\lambda > 0$), and unique critical point $p_0$
   ($\lambda \ne 0$).
3. **Tashiro's global Euclidean rigidity & compactness**: radial ODE flatness $R \equiv 0$, global
   isometry $\Phi(v) = \exp_{p_0}(L v) : \mathbb{R}^n \xrightarrow{\sim} M$ with
   $f(\Phi(v)) = \frac{\lambda}{2}\|v\|^2 + f(p_0)$, and $\lambda = 0$ on compact $M^n$
   ($n \ge 1$).
4. **Calibration & sharpness witnesses**: Euclidean quadratics on $\mathbb{R}^n$, $\lambda = 0$
   on the round circle $S^1$, and incompleteness on the open ball $B_1(0) \subset \mathbb{R}^n$.

## Main declarations

- Local: `Manifold.leviCivitaConnection_mgradient_eq_smul_of_hessian_eq`,
  `Manifold.laplaceBeltrami_eq_finrank_mul_of_hessian_eq`,
  `Manifold.curvatureTensor_mgradient_eq_zero_of_hessian_eq`,
  `Manifold.derivCurvatureTensor_mgradient_eq_neg_two_smul_of_hessian_eq`.
- Global: `Manifold.mgradient_geodesic_eq_add_smul_of_hessian_eq`,
  `Manifold.apply_geodesic_eq_quadratic_of_hessian_eq`,
  `Manifold.existsUnique_mgradient_eq_zero_of_hessian_eq`,
  `Manifold.curvatureTensor_eq_zero_of_hessian_eq`,
  `Manifold.exists_riemannianIsometry_euclideanSpace_of_hessian_eq`,
  `Manifold.eq_zero_of_compactSpace_of_hessian_eq`.
- Witnesses: `Manifold.hessian_euclidean_quadratic`,
  `Manifold.hessian_const_roundUnitCircle_and_isEmpty_riemannianIsometry`,
  `Manifold.hessian_offCenterQuadratic_openUnitBall_sharpness`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Module Set TopologicalSpace
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace
  TauCeti Topology

namespace Manifold

open TauCeti TauCeti.Manifold

/-! ### 1. Local covariant and curvature identities for $\mathrm{Hess}\,f = \lambda g$ -/

section LocalIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section SecondOrder

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- If $\mathrm{Hess}\,f = \lambda g$, then $\nabla_u \nabla f = \lambda u$ everywhere on $M$. -/
theorem leviCivitaConnection_mgradient_eq_smul_of_hessian_eq {f : M → ℝ} {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I f) x u = lam • u := by
  apply ext_inner_right ℝ; intro v; rw [← hessian_def, hhess x u v, real_inner_smul_left]

/-- If $\mathrm{Hess}\,f = \lambda g$ on an $n$-manifold, then $\Delta f(x) = n\lambda$. -/
theorem laplaceBeltrami_eq_finrank_mul_of_hessian_eq {f : M → ℝ} {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v) (x : M) :
    laplaceBeltrami I f x = (Module.finrank ℝ E : ℝ) * lam := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [laplaceBeltrami_eq_sum_hessian I f x b]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) : hessian I f x (b i) (b i) = lam := by
    rw [hhess, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    TauCeti.finrank_tangentSpace, nsmul_eq_mul]

/-- Pullback along a local Riemannian isometry $\psi$ preserves $\mathrm{Hess}\,f = \lambda g$. -/
theorem hessian_comp_isLocalRiemannianIsometry_eq_smul_inner
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M']
    [RiemannianBundle (fun x' : M' ↦ TangentSpace I' x')]
    [IsContMDiffRiemannianBundle I' 1 E' (fun x' : M' ↦ TangentSpace I' x')]
    {ψ : M' → M} (hψ : TauCeti.IsLocalRiemannianIsometry I' I ψ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x' : M') (u' v' : TangentSpace I' x') :
    hessian I' (f ∘ ψ) x' u' v' = lam * inner ℝ u' v' := by
  rw [hψ.hessian_comp hf.contMDiffAt u' v', hhess, hψ.inner_mfderiv]

end SecondOrder

section Curvature

variable [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem contMDiff_mgradient_infty {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (mgradient I f)) := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact contMDiff_mgradient (I := I) (n := (∞ : ℕ∞ω)) (by simpa using hf)

/-- If $f \in C^\infty(M)$ has $\mathrm{Hess}\,f = \lambda g$, then $R(u, v)\nabla f(x) = 0$. -/
theorem curvatureTensor_mgradient_eq_zero_of_hessian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam : ℝ} (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) = 0 := by
  let cov := leviCivitaConnection I M
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hcovG (y : M) (w : TangentSpace I y) : cov (mgradient I f) y w = lam • w :=
    leviCivitaConnection_mgradient_eq_smul_of_hessian_eq hhess y w
  have hd {S : ∀ y : M, TangentSpace I y}
      (hS : ContMDiff I I.tangent ∞ (fun y : M ↦ (⟨y, S y⟩ : TangentBundle I M)))
      (w : TangentSpace I x) : cov (lam • S) x w = lam • cov S x w := by
    change cov ((fun _ : M ↦ lam) • S) x w = lam • cov S x w
    simpa [mvfderiv_const] using cov.covariantDerivative_smul_section_apply
      (f := fun _ : M ↦ lam) mdifferentiableAt_const (hS.mdifferentiable (by simp) x) w
  have ht : cov V x (U x) - cov U x (V x) = VectorField.mlieBracket I U V x :=
    (isTorsionFree_iff cov).mp ((isTorsionFree_iff_torsion_eq_zero cov).mpr
      (torsion_leviCivitaConnection_eq_zero I)) (hU.mdifferentiable (by simp) x)
      (hV.mdifferentiable (by simp) x)
  rw [cov.curvatureTensor_apply x hU hV (contMDiff_mgradient_infty hf), curvatureOperator_apply,
    show (fun y ↦ cov (mgradient I f) y (V y)) = lam • V from funext fun y ↦ hcovG y (V y),
    show (fun y ↦ cov (mgradient I f) y (U y)) = lam • U from funext fun y ↦ hcovG y (U y),
    hd hV (U x), hd hU (V x), hcovG x (VectorField.mlieBracket I U V x), ← ht]; module

/-- Metric-lowered annihilation: $g(R(u, v)w, \nabla f(x)) = 0$ when
$\mathrm{Hess}\,f = \lambda g$. -/
theorem inner_curvatureTensor_mgradient_eq_zero_of_hessian_eq {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (u v w : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) (mgradient I f x) = 0 := by
  rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg,
    curvatureTensor_mgradient_eq_zero_of_hessian_eq hf hhess, inner_zero_right, neg_zero]

/-- If $\mathrm{Hess}\,f = \lambda g$, then $\mathrm{Ric}(u, \nabla f(x)) = 0$. -/
theorem ricciTensor_mgradient_right_eq_zero_of_hessian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam : ℝ} (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (mgradient I f x) = 0 := by
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x
    (stdOrthonormalBasis ℝ (TangentSpace I x))]
  simp [curvatureTensor_mgradient_eq_zero_of_hessian_eq hf hhess]

/-- If $\mathrm{Hess}\,f = \lambda g$, then $\mathrm{Ric}(\nabla f(x), u) = 0$. -/
theorem ricciTensor_mgradient_eq_zero_of_hessian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam : ℝ} (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (mgradient I f x) u = 0 := by
  rw [CovariantDerivative.IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I),
    ricciTensor_mgradient_right_eq_zero_of_hessian_eq hf hhess]

/-- Differentiating $R(u, v)\nabla f = 0$ gives
$(\nabla_z R)(u, v)\nabla f(x) = -\lambda R(u, v)z$. -/
theorem derivCurvatureTensor_apply_mgradient_eq_neg_smul_of_hessian_eq {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (z u v : TangentSpace I x) :
    (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x z u v
        (mgradient I f x) = -(lam • (leviCivitaConnection I M).curvatureTensor x u v z) := by
  let cov := leviCivitaConnection I M; have hG := contMDiff_mgradient_infty hf
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hRzero : curvatureOperator cov U V (mgradient I f) = 0 := funext fun y ↦ by
    rw [← cov.curvatureTensor_apply y hU hV hG]
    exact curvatureTensor_mgradient_eq_zero_of_hessian_eq hf hhess y (U y) (V y)
  rw [cov.derivCurvatureTensor_apply cov x z hU hV hG, hRzero, cov.zero, Pi.zero_apply, zero_apply,
    curvatureTensor_mgradient_eq_zero_of_hessian_eq hf hhess,
    curvatureTensor_mgradient_eq_zero_of_hessian_eq hf hhess,
    leviCivitaConnection_mgradient_eq_smul_of_hessian_eq hhess x z, map_smul]; abel

/-- Pair interchange of $\nabla\mathrm{Rm}$ gives
$(\nabla_z R)(\nabla f(x), w)u = -\lambda R(z, w)u$. -/
theorem derivCurvatureTensor_mgradient_left_eq_neg_smul_of_hessian_eq {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (z w u : TangentSpace I x) :
    (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x z
        (mgradient I f x) w u = -(lam • (leviCivitaConnection I M).curvatureTensor x z w u) := by
  have hmc := isMetricCompatible_leviCivitaConnection (E := E) (H := H) (M := M) I
  have ht := torsion_leviCivitaConnection_eq_zero (E := E) (H := H) (M := M) I
  apply ext_inner_right ℝ; intro v'
  rw [hmc.inner_derivCurvatureTensor_swap_pairs ht x z (mgradient I f x) w u v',
    derivCurvatureTensor_apply_mgradient_eq_neg_smul_of_hessian_eq hf hhess x z u v',
    inner_neg_left, real_inner_smul_left, hmc.inner_curvatureTensor_swap_pairs ht x u v' z w,
    inner_neg_left, real_inner_smul_left]

/-- **Radial curvature homogeneity**: if $f \in C^\infty(M)$ has $\mathrm{Hess}\,f = \lambda g$,
then $(\nabla_{\nabla f(x)} R)(u, v)w = -(2\lambda) R(u, v)w$ via the second Bianchi identity. -/
theorem derivCurvatureTensor_mgradient_eq_neg_two_smul_of_hessian_eq {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
        (mgradient I f x) u v w =
      -(2 * lam) • (leviCivitaConnection I M).curvatureTensor x u v w := by
  let cov := leviCivitaConnection I M
  have hbianchi := LinearMap.congr_fun (cov.derivCurvatureTensor_cyclic_eq_zero cov
    (torsion_leviCivitaConnection_eq_zero I) x (mgradient I f x) u v) w
  simp only [LinearMap.add_apply, LinearMap.zero_apply] at hbianchi
  have h1 : cov.derivCurvatureTensor cov x u v (mgradient I f x) w =
      lam • cov.curvatureTensor x u v w := by
    have ha := LinearMap.congr_fun
      (cov.derivCurvatureTensor_antisymm cov x u v (mgradient I f x)) w
    simp only [LinearMap.neg_apply] at ha
    rw [ha, derivCurvatureTensor_mgradient_left_eq_neg_smul_of_hessian_eq hf hhess x u v w, neg_neg]
  have h2 : cov.derivCurvatureTensor cov x v (mgradient I f x) u w =
      lam • cov.curvatureTensor x u v w := by
    rw [derivCurvatureTensor_mgradient_left_eq_neg_smul_of_hessian_eq hf hhess x v u w,
      cov.curvatureTensor_antisymm x v u, LinearMap.neg_apply, smul_neg, neg_neg]
  rw [h1, h2] at hbianchi
  have h0 : cov.derivCurvatureTensor cov x (mgradient I f x) u v w +
      (2 * lam) • cov.curvatureTensor x u v w = 0 := by convert hbianchi using 1; module
  rw [eq_neg_of_add_eq_zero_left h0, neg_smul]

end Curvature

end LocalIdentities

/-! ### 2. Geodesic evolution, coercivity, and unique critical point -/

section GeodesicEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem exists_parallel_decomposition_mgradient_geodesic {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) :
    ∃ P : ∀ t, TangentSpace I (γ t), P 0 = mgradient I f (γ 0) ∧
      (∀ {b : ℝ} (hb : 0 < b) {t : ℝ}, t ∈ Icc 0 b → P t = geodesicParallelSection
        ((isGeodesicCurveOn_univ.mpr hγ).mono (uniqueDiffOn_Icc hb) (subset_univ _))
        hb.le (mgradient I f (γ 0)) t) ∧
      (∀ t : ℝ, mgradient I f (γ t) = P t + (lam * t) • curveVelocity I γ t) ∧
      (∀ t : ℝ, inner ℝ (P t) (P t) = inner ℝ (mgradient I f (γ 0)) (mgradient I f (γ 0))) ∧
      (∀ t : ℝ, inner ℝ (P t) (curveVelocity I γ t) =
        inner ℝ (mgradient I f (γ 0)) (curveVelocity I γ 0)) ∧
      ∀ t : ℝ, ‖curveVelocity I γ t‖ ^ 2 = ‖curveVelocity I γ 0‖ ^ 2 := by
  let cov := leviCivitaConnection I M
  obtain ⟨P, hP0, hPsmooth, hPpar, hPseg⟩ := hγ.exists_parallelSection_univ 0 (mgradient I f (γ 0))
  have hγ_smooth := hγ.contMDiff_infty; have hG := contMDiff_mgradient_infty hf
  have hγ_mdiff (s : ℝ) := hγ_smooth.mdifferentiable (by simp) s
  let Gγ : ∀ s, TangentSpace I (γ s) := fun s ↦ mgradient I f (γ s)
  let Vγ : ∀ s, TangentSpace I (γ s) := curveVelocityWithin I γ univ
  let W : ∀ s, TangentSpace I (γ s) := fun s ↦ Gγ s + (-(lam * s)) • Vγ s
  have hV_lift : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (Vγ s)) :=
    contMDiffOn_univ.mp <| by simpa only [Vγ, funext (curveVelocityLiftWithin_apply (I := I)
      γ univ)] using (isGeodesicCurveOn_univ.mpr hγ).contMDiffOn_curveVelocityLiftWithin_infty
  have sdiff {S : ∀ s, TangentSpace I (γ s)}
      (hS : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun s ↦ TotalSpace.mk' E (γ s) (S s))) (s : ℝ) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ S (γ s)) s :=
    differentiableAt_sectionCoord γ S (hS.mdifferentiable (by simp) s)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s))
  have hcoordG := sdiff (hG.comp hγ_smooth); have hcoordV := sdiff hV_lift
  have hcoordP := sdiff hPsmooth
  have hcoord_smul (s : ℝ) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ (-(lam * r)) • Vγ r) (γ s)) s := by
    rw [sectionCoord_fun_smul (f := fun r ↦ -(lam * r))]
    exact (differentiableAt_id.const_mul lam).neg.smul (hcoordV s)
  have hcoordW (s : ℝ) : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ s)) s := by
    dsimp only [W]; rw [sectionCoord_fun_add]; exact (hcoordG s).add (hcoord_smul s)
  have hDV (s : ℝ) : alongCurveWithin cov γ Vγ univ s = 0 := by
    simpa only [cov, Vγ, accelerationWithin_def] using
      (isGeodesicCurveOn_univ.mpr hγ).accelerationWithin_eq_zero s (mem_univ s)
  have hWpar (s : ℝ) : alongCurve cov γ W s = 0 := by
    have hDG : alongCurve cov γ Gγ s = lam • Vγ s := by
      rw [← alongCurveWithin_univ, alongCurveWithin_pullback_curveVelocityWithin cov γ
        (mgradient I f) uniqueDiffWithinAt_univ (hγ_mdiff s).mdifferentiableWithinAt
        (hG.mdifferentiable (by simp) (γ s))]
      exact leviCivitaConnection_mgradient_eq_smul_of_hessian_eq hhess (γ s) (Vγ s)
    have hd_lin : deriv (fun r : ℝ ↦ -(lam * r)) s = -lam := by
      rw [deriv.fun_neg, deriv_const_mul _ differentiableAt_fun_id, deriv_id'', mul_one]
    have hDsmul : alongCurve cov γ (fun r ↦ (-(lam * r)) • Vγ r) s = -(lam • Vγ s) := by
      rw [← alongCurveWithin_univ, alongCurveWithin_smul cov γ Vγ (fun r ↦ -(lam * r)) univ
        (differentiableAt_id.const_mul lam).neg.differentiableWithinAt
        (hcoordV s).differentiableWithinAt, derivWithin_univ, hd_lin, hDV s, smul_zero, add_zero,
        neg_smul]
    dsimp only [W]
    rw [← alongCurveWithin_univ, alongCurveWithin_add cov γ Gγ (fun r ↦ (-(lam * r)) • Vγ r) univ
      (hcoordG s).differentiableWithinAt (hcoord_smul s).differentiableWithinAt,
      alongCurveWithin_univ, alongCurveWithin_univ, hDG, hDsmul, add_neg_cancel]
  have hmc := isMetricCompatible_leviCivitaConnection (E := E) (H := H) (M := M) I
  have hmd_on := (hγ_smooth.mdifferentiable (by simp)).mdifferentiableOn (s := univ)
  have hPpar' (s : ℝ) : alongCurveWithin cov γ P univ s = 0 := by
    rw [alongCurveWithin_univ]; exact hPpar s
  have hpar_inner {A B : ∀ s, TangentSpace I (γ s)}
      (hA : ∀ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ A (γ s)) s)
      (hB : ∀ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ B (γ s)) s)
      (hDA : ∀ s, alongCurveWithin cov γ A univ s = 0)
      (hDB : ∀ s, alongCurveWithin cov γ B univ s = 0) (t : ℝ) :
      inner ℝ (A t) (B t) = inner ℝ (A 0) (B 0) :=
    hmc.inner_eq_of_alongCurveWithin_eq_zero isPreconnected_univ hmd_on
      (fun r _ ↦ (hA r).differentiableWithinAt) (fun r _ ↦ (hB r).differentiableWithinAt)
      (fun r _ ↦ hDA r) (fun r _ ↦ hDB r) (mem_univ t) (mem_univ 0)
  refine ⟨P, hP0, hPseg, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hWP : W t = P t := hmc.eq_of_alongCurve_eq_zero isPreconnected_univ
      (fun s _ ↦ hγ_mdiff s) (fun s _ ↦ hcoordW s) (fun s _ ↦ hcoordP s)
      (fun s _ ↦ hWpar s) (fun s _ ↦ hPpar s) (mem_univ 0) (mem_univ t) (by simp [W, Gγ, hP0])
    dsimp only [W, Gγ, Vγ] at hWP
    rw [neg_smul, ← sub_eq_add_neg, congrFun curveVelocityWithin_univ t] at hWP
    exact eq_add_of_sub_eq hWP
  · rw [← hP0]; exact hpar_inner hcoordP hcoordP hPpar' hPpar' t
  · rw [← hP0, ← congrFun curveVelocityWithin_univ t, ← congrFun curveVelocityWithin_univ 0]
    exact hpar_inner hcoordP hcoordV hPpar' hDV t
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← congrFun curveVelocityWithin_univ t, ← congrFun curveVelocityWithin_univ 0]
    exact hpar_inner hcoordV hcoordV hDV hDV t

/-- **Gradient along a geodesic**: for $t \ge 0$ along an all-time geodesic $\gamma$,
$\mathrm{Hess}\,f = \lambda g$ implies
$\nabla f(\gamma(t)) = P_0^t(\nabla f(\gamma(0))) + \lambda t\gamma'(t)$. -/
theorem mgradient_geodesic_eq_add_smul_of_hessian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam : ℝ} (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) {t : ℝ} (ht : 0 ≤ t)
    (hseg : IsGeodesicCurveOn I γ (Icc 0 t)) :
    mgradient I f (γ t) = geodesicParallelTransport hseg ht (mgradient I f (γ 0)) +
      (lam * t) • mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  obtain ⟨P, hP0, hPseg, hdecomp, -⟩ := exists_parallel_decomposition_mgradient_geodesic hf hhess hγ
  rw [hdecomp t, curveVelocity_apply]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hP0]
  · rw [geodesicParallelTransport_apply, hPseg ht_pos ⟨ht, le_rfl⟩]

/-- **Radial gradient law from a critical point**: if $\mathrm{Hess}\,f = \lambda g$ and
$\nabla f(\gamma(0)) = 0$ along a geodesic $\gamma$, then
$\nabla f(\gamma(t)) = (\lambda t)\gamma'(t)$. -/
theorem mgradient_geodesic_eq_smul_of_hessian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (hcrit : mgradient I f (γ 0) = 0) (t : ℝ) :
    mgradient I f (γ t) = (lam * t) • mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  obtain ⟨P, -, -, hdecomp, hPP, -⟩ := exists_parallel_decomposition_mgradient_geodesic hf hhess hγ
  have hPt : P t = 0 := inner_self_eq_zero.mp (by rw [hPP t, hcrit, inner_zero_left])
  rw [hdecomp t, hPt, zero_add, curveVelocity_apply]

/-- **Quadratic evolution along geodesics**: if $f \in C^\infty(M)$ has
$\mathrm{Hess}\,f = \lambda g$, then $(f \circ \gamma)(t) = f(\gamma(0)) +
\langle \nabla f(\gamma(0)), \gamma'(0) \rangle t + \frac{\lambda}{2}\|\gamma'(0)\|^2 t^2$
along every all-time smooth geodesic $\gamma$. -/
theorem apply_geodesic_eq_quadratic_of_hessian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam : ℝ} (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {γ : ℝ → M} (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    (f ∘ γ) t = f (γ 0) + inner ℝ (mgradient I f (γ 0)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) * t +
      (lam / 2) * ‖mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)‖ ^ 2 * t ^ 2 := by
  obtain ⟨P, -, -, hdecomp, -, hPV, hVV⟩ :=
    exists_parallel_decomposition_mgradient_geodesic hf hhess hγ
  set a : ℝ := inner ℝ (mgradient I f (γ 0)) (curveVelocity I γ 0)
  set b : ℝ := ‖curveVelocity I γ 0‖ ^ 2
  let q : ℝ → ℝ := fun s ↦ f (γ 0) + a * s + (lam / 2) * b * s ^ 2
  have hdiff_zero (s : ℝ) : HasDerivAt ((f ∘ γ) - q) 0 s := by
    have hdf : HasDerivAt (f ∘ γ) (a + lam * b * s) s := by
      have hc := hasDerivAt_comp_curve (hf.mdifferentiable (by simp) (γ s))
        (hasMFDerivAt_curveVelocity (hγ.contMDiff_infty.mdifferentiable (by simp) s))
      rw [← inner_mgradient, hdecomp s, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hPV s, hVV s] at hc
      exact hc.congr_deriv (by ring)
    have hdq : HasDerivAt q (a + lam * b * s) s :=
      (((hasDerivAt_const s (f (γ 0))).add ((hasDerivAt_id s).const_mul a)).add
        ((hasDerivAt_pow 2 s).const_mul (lam / 2 * b))).congr_deriv (by norm_num; ring)
    simpa only [sub_self] using hdf.sub hdq
  have heq := is_const_of_deriv_eq_zero (fun s ↦ (hdiff_zero s).differentiableAt)
    (fun s ↦ (hdiff_zero s).deriv) t 0
  simp only [Pi.sub_apply, q, mul_zero, add_zero, zero_pow two_ne_zero] at heq
  rw [sub_eq_zero.mp (heq.trans (sub_self (f (γ 0))))]; dsimp only [q, a, b]
  rw [curveVelocity_apply]

end GeodesicEvolution

/-! ### 3. Critical-point uniqueness, global flatness, and Tashiro's Euclidean rigidity -/

section CompleteManifoldRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem expDomain_eq_univ_of_complete (q : M) : expDomain I M q = univ :=
  ((tfae_expDomain_eq_univ (I := I) q).out 3 1).mp ‹_›

private theorem isGeodesicCurve_maximalGeodesic_of_complete (q : M) (v : TangentSpace I q) :
    IsGeodesicCurve I (maximalGeodesic I M q v) ∧ maximalGeodesic I M q v 0 = q ∧
      ∀ s : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) I (maximalGeodesic I M q v) s (1 : ℝ)‖ = ‖v‖ := by
  have hJ : geodesicInterval I M q v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_complete (I := I) q,
      preimage_univ]
  have hfrom : IsGeodesicCurveOnFrom I (maximalGeodesic I M q v) univ q v :=
    hJ ▸ isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) q v
  refine ⟨isGeodesicCurveOn_univ.mp hfrom.isGeodesicCurveOn, maximalGeodesic_zero q v, fun s ↦ ?_⟩
  have hnorm := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := q) (v := v)
    (t := s) (by rw [hJ]; trivial)
  rwa [hJ, congrFun curveVelocityWithin_univ s, curveVelocity_apply] at hnorm

/-- **Radial quadratic lower bound**: on a complete Riemannian manifold,
$\mathrm{Hess}\,f = \lambda g$ implies
$f(x) \ge f(q) - \|\nabla f(q)\| d(q, x) + \frac{\lambda}{2} d(q, x)^2$. -/
theorem le_apply_of_hessian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v) (q x : M) :
    f q - ‖mgradient I f q‖ * dist q x + (lam / 2) * dist q x ^ 2 ≤ f x := by
  obtain ⟨v, rfl, hvnorm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_complete (I := I) q) x
  obtain ⟨hγ, hγ0, hγnorm⟩ := isGeodesicCurve_maximalGeodesic_of_complete (I := I) q v
  have hquad := apply_geodesic_eq_quadratic_of_hessian_eq hf hhess hγ 1
  rw [Function.comp_apply, ← riemannianExp_def] at hquad
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm
    (mgradient I f (maximalGeodesic I M q v 0))
    (mfderiv 𝓘(ℝ, ℝ) I (maximalGeodesic I M q v) 0 (1 : ℝ)))
  rw [congrArg (fun z ↦ ‖mgradient I f z‖) hγ0, hγnorm 0, hvnorm] at hcs
  rw [hquad, congrArg f hγ0, hγnorm 0, hvnorm]; linarith

/-- **Compactness of sublevel sets ($\lambda > 0$)**: on a complete Riemannian manifold, if
$\mathrm{Hess}\,f = \lambda g$ with $\lambda > 0$, every sublevel set $\{f \le c\}$ is compact. -/
theorem isCompact_sublevel_of_hessian_eq_pos {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam : ℝ} (hlam : 0 < lam)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (c : ℝ) : IsCompact {x : M | f x ≤ c} := by
  rcases Set.eq_empty_or_nonempty {x : M | f x ≤ c} with hemp | ⟨q, hq⟩
  · exact hemp ▸ isCompact_empty
  have _ : ProperSpace M := ((tfae_expDomain_eq_univ (I := I) q).out 3 2).mp ‹_›
  set R : ℝ := max 1 ((2 / lam) * (|c - f q| + ‖mgradient I f q‖))
  refine (isCompact_closedBall q R).of_isClosed_subset
    (isClosed_le hf.continuous continuous_const) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_comm]; set d := dist q x
  rcases lt_or_ge d 1 with hd1 | hd1
  · exact hd1.le.trans (le_max_left _ _)
  · have hlow := le_apply_of_hessian_eq hf hhess q x; have hfx : f x ≤ c := hx
    have hquad : (lam / 2) * d ^ 2 ≤ (|c - f q| + ‖mgradient I f q‖) * d := by
      linarith [le_abs_self (c - f q), le_mul_of_one_le_right (abs_nonneg (c - f q)) hd1]
    have hdiv : d ≤ (2 / lam) * (|c - f q| + ‖mgradient I f q‖) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; nlinarith [zero_lt_one.trans_le hd1]
    exact hdiv.trans (le_max_right _ _)

/-- **Existence and uniqueness of the critical point**: on a complete connected smooth boundaryless
Riemannian manifold, $\mathrm{Hess}\,f = \lambda g$ ($\lambda \ne 0$) admits a unique critical point
$p_0 \in M$ ($\nabla f(p_0) = 0$). -/
theorem existsUnique_mgradient_eq_zero_of_hessian_eq [ConnectedSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hlam : lam ≠ 0)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v) :
    ∃! p₀ : M, mgradient I f p₀ = 0 := by
  have hex_pos : ∀ {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g) {μ : ℝ} (hμ : 0 < μ),
      (∀ x (u v : TangentSpace I x), hessian I g x u v = μ * inner ℝ u v) →
      ∃ p₀ : M, mgradient I g p₀ = 0 := fun {g} hg {μ} hμ hg_hess ↦ by
    obtain ⟨q⟩ := (inferInstance : ConnectedSpace M).toNonempty
    obtain ⟨p₀, hp₀S, hp₀_min⟩ := (isCompact_sublevel_of_hessian_eq_pos hg hμ hg_hess (g q))
      |>.exists_isMinOn ⟨q, (le_rfl : g q ≤ g q)⟩ hg.continuous.continuousOn
    have hloc : IsLocalMin g p₀ := Filter.Eventually.of_forall fun y ↦
      (le_or_gt (g y) (g q)).elim (fun hy ↦ hp₀_min hy) (fun hy ↦ (hp₀S.trans_lt hy).le)
    exact ⟨p₀, (mgradient_eq_zero_iff (I := I)).mpr
      (mem_criticalPoints.mp (hloc.mem_criticalPoints (I := I)))⟩
  have hex : ∃ p₀ : M, mgradient I f p₀ = 0 := by
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · have hhess_neg (x : M) (u v : TangentSpace I x) :
          hessian I ((-1 : ℝ) • f) x u v = (-lam) * inner ℝ u v := by
        rw [hessian_smul I (-1 : ℝ) (hf.of_le (by simp)), hhess]; ring
      obtain ⟨p₀, hp₀⟩ :=
        hex_pos (g := (-1 : ℝ) • f) (contMDiff_const.mul hf) (neg_pos.mpr hneg) hhess_neg
      rw [mgradient_smul, Pi.smul_apply, smul_eq_zero] at hp₀
      exact ⟨p₀, hp₀.resolve_left (by norm_num)⟩
    · exact hex_pos hf hpos hhess
  obtain ⟨p₀, hp₀⟩ := hex; refine ⟨p₀, hp₀, fun p₁ hp₁ ↦ ?_⟩
  obtain ⟨v, hvp₁, hvdist⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_complete (I := I) p₀) p₁
  obtain ⟨hγ, hγ0, hγnorm⟩ := isGeodesicCurve_maximalGeodesic_of_complete (I := I) p₀ v
  have hgrad1 := mgradient_geodesic_eq_smul_of_hessian_eq hf hhess hγ (by rwa [hγ0]) 1
  have hnorm1 : (0 : ℝ) = |lam| * ‖v‖ := by
    rw [← norm_zero (E := TangentSpace I p₁), ← hp₁,
      ← congrArg (fun z ↦ ‖mgradient I f z‖) ((riemannianExp_def (I := I) p₀ v).symm.trans hvp₁),
      hgrad1, mul_one, norm_smul, Real.norm_eq_abs, hγnorm 1]
  exact (dist_eq_zero.mp (hvdist.symm.trans
    ((mul_eq_zero.mp hnorm1.symm).resolve_left (abs_ne_zero.mpr hlam)))).symm

/-- **Global flatness**: on a complete connected smooth boundaryless Riemannian manifold, any
$f \in C^\infty(M)$ with $\mathrm{Hess}\,f = \lambda g$ ($\lambda \ne 0$) forces $R \equiv 0$. -/
theorem curvatureTensor_eq_zero_of_hessian_eq [ConnectedSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hlam : lam ≠ 0)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w = 0 := by
  let cov := leviCivitaConnection I M
  obtain ⟨p₀, hp₀, -⟩ := existsUnique_mgradient_eq_zero_of_hessian_eq hf hlam hhess
  obtain ⟨ξ, hξ, -⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_complete (I := I) p₀) x
  rw [riemannianExp_def] at hξ; subst hξ
  let γ := maximalGeodesic I M p₀ ξ
  obtain ⟨hγ, hγ0, -⟩ := isGeodesicCurve_maximalGeodesic_of_complete (I := I) p₀ ξ
  apply ext_inner_right ℝ; intro z; rw [inner_zero_left]
  obtain ⟨U, hU1, hUs, hUpar, -⟩ := hγ.exists_parallelSection_univ 1 u
  obtain ⟨V, hV1, hVs, hVpar, -⟩ := hγ.exists_parallelSection_univ 1 v
  obtain ⟨W, hW1, hWs, hWpar, -⟩ := hγ.exists_parallelSection_univ 1 w
  obtain ⟨Z, hZ1, hZs, hZpar, -⟩ := hγ.exists_parallelSection_univ 1 z
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (cov.curvatureTensor (γ t) (U t) (V t) (W t)) (Z t)
  have hγ_mdiff (t : ℝ) := hγ.contMDiff_infty.mdifferentiable (by simp) t
  have hcoord {S : ∀ r, TangentSpace I (γ r)}
      (hS : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (S r))) (t : ℝ) :=
    differentiableAt_sectionCoord γ S (hS.mdifferentiable (by simp) t)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hφ_deriv (t : ℝ) : HasDerivAt φ
      (inner ℝ (cov.derivCurvatureTensor cov (γ t) (curveVelocity I γ t) (U t) (V t) (W t))
        (Z t)) t := by
    let Rsec : ∀ r, TangentSpace I (γ r) := fun r ↦ cov.curvatureTensor (γ r) (U r) (V r) (W r)
    have hRcoord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ Rsec (γ t)) t :=
      differentiableWithinAt_univ.mp (cov.differentiableWithinAt_sectionCoord_curvatureTensor
        (hγ_mdiff t).mdifferentiableWithinAt (hcoord hUs t).differentiableWithinAt
        (hcoord hVs t).differentiableWithinAt (hcoord hWs t).differentiableWithinAt)
    have hDR : alongCurve cov γ Rsec t =
        cov.derivCurvatureTensor cov (γ t) (curveVelocity I γ t) (U t) (V t) (W t) := by
      rw [← alongCurveWithin_univ, cov.alongCurveWithin_curvatureTensor uniqueDiffWithinAt_univ
        (hγ_mdiff t).mdifferentiableWithinAt (hcoord hUs t).differentiableWithinAt
        (hcoord hVs t).differentiableWithinAt (hcoord hWs t).differentiableWithinAt]
      simp only [cov, γ, alongCurveWithin_univ, curveVelocityWithin_univ, hUpar t, hVpar t,
        hWpar t, map_zero, LinearMap.zero_apply, add_zero]
    dsimp only [φ]
    convert (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      (hγ_mdiff t) hRcoord (hcoord hZs t) using 1
    rw [hDR, hZpar t, inner_zero_right, add_zero]
  have hode (t : ℝ) : t * deriv φ t + 2 * φ t = 0 := by
    have hgrad := mgradient_geodesic_eq_smul_of_hessian_eq hf hhess hγ (by rwa [hγ0]) t
    have hhom := derivCurvatureTensor_mgradient_eq_neg_two_smul_of_hessian_eq hf hhess
      (γ t) (U t) (V t) (W t)
    dsimp only [γ] at hhom; rw [← curveVelocity_apply] at hgrad; rw [hgrad, map_smul] at hhom
    have hin : inner ℝ _ (Z t) = _ := congrArg (fun ξ' ↦ inner ℝ ξ' (Z t)) hhom
    simp only [LinearMap.smul_apply, real_inner_smul_left] at hin
    have hdφ := (hφ_deriv t).deriv; dsimp only [cov, γ, φ] at hdφ hin ⊢; rw [← hdφ] at hin
    exact (mul_eq_zero.mp (show lam * (t * deriv φ t + 2 * φ t) = 0 by
      dsimp only [φ]; linarith)).resolve_left hlam
  have hψ_deriv (t : ℝ) : HasDerivAt (fun s ↦ s ^ 2 * φ s) 0 t :=
    ((hasDerivAt_pow 2 t).mul (hφ_deriv t)).congr_deriv (by
      rw [← (hφ_deriv t).deriv]; norm_num; linear_combination t * hode t)
  simpa [φ, hU1, hV1, hW1, hZ1] using is_const_of_deriv_eq_zero
    (fun t ↦ (hψ_deriv t).differentiableAt) (fun t ↦ (hψ_deriv t).deriv) 1 0

/-- On any complete flat smooth boundaryless Riemannian manifold, $\exp_p : T_p M \to M$ is a
smooth local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_riemannianExp_of_curvatureTensor_eq_zero
    (hflat : ∀ x (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w = 0) (p : M) :
    TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) := by
  have hexp : expDomain I M p = univ := expDomain_eq_univ_of_complete (I := I) p
  have hsmooth : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
    rw [← contMDiffOn_univ, ← hexp]; exact contMDiffOn_riemannianExp p
  have hK0 := (leviCivitaConnection I M)
    |>.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero
      (isMetricCompatible_leviCivitaConnection I) fun x ↦ by ext u v w; exact hflat x u v w
  have hinner (v : TangentSpace I p) (w z : TangentSpace 𝓘(ℝ, TangentSpace I p) v) :
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v z) = inner ℝ w z := by
    let w₀ : TangentSpace I p := w; let z₀ : TangentSpace I p := z
    have hm := inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := I) (M := M) (p := p)
      (v := v) (κ := 0) (hexp.symm ▸ mem_univ v) (fun t _ ↦ hK0.hasSectionalCurvatureAt _) w₀ z₀
    rw [zero_mul, curvatureSine_zero_left, one_pow, one_mul] at hm
    have horth₁ : inner ℝ ((ℝ ∙ v).starProjection w₀) (z₀ - (ℝ ∙ v).starProjection z₀) = 0 := by
      rw [real_inner_comm]
      exact (ℝ ∙ v).starProjection_inner_eq_zero z₀ _ ((ℝ ∙ v).starProjection_apply_mem w₀)
    have horth₂ : inner ℝ (w₀ - (ℝ ∙ v).starProjection w₀) ((ℝ ∙ v).starProjection z₀) = 0 :=
      (ℝ ∙ v).starProjection_inner_eq_zero w₀ _ ((ℝ ∙ v).starProjection_apply_mem z₀)
    have hdecomp : inner ℝ w₀ z₀ =
        inner ℝ ((ℝ ∙ v).starProjection w₀) ((ℝ ∙ v).starProjection z₀) +
          inner ℝ (w₀ - (ℝ ∙ v).starProjection w₀) (z₀ - (ℝ ∙ v).starProjection z₀) := by
      conv_lhs => rw [← add_sub_cancel ((ℝ ∙ v).starProjection w₀) w₀,
        ← add_sub_cancel ((ℝ ∙ v).starProjection z₀) z₀]
      rw [inner_add_left, inner_add_right, inner_add_right, horth₁, horth₂, add_zero, zero_add]
    exact hm.trans hdecomp.symm
  refine ⟨hsmooth, fun v ↦ ?_, hinner⟩
  let L := (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).toLinearMap
  have hinj : Function.Injective L := fun w z hwz ↦ sub_eq_zero.mp <|
    (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
      rw [← hinner v (w - z) (w - z), show mfderiv 𝓘(ℝ, TangentSpace I p) I
        (riemannianExp I M p) v (w - z) = 0 by rw [map_sub]; exact sub_eq_zero.mpr hwz,
        inner_zero_left]
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace I p) v) =
      Module.finrank ℝ (TangentSpace I (riemannianExp I M p v)) := by
    change Module.finrank ℝ (TangentSpace I p) = _
    rw [TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace]
  exact ⟨(LinearEquiv.ofBijective L
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩)
      |>.toContinuousLinearEquiv, rfl⟩

/-- At a critical point $p_0$ ($\nabla f(p_0) = 0$) of $\mathrm{Hess}\,f = \lambda g$
($\lambda \ne 0$) on a complete Riemannian manifold, $\exp_{p_0} : T_{p_0} M \to M$ is bijective. -/
theorem bijective_riemannianExp_of_hessian_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam : ℝ} (hlam : lam ≠ 0)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {p₀ : M} (hp₀ : mgradient I f p₀ = 0) :
    Function.Bijective (riemannianExp I M p₀) := by
  have hexp : expDomain I M p₀ = univ := expDomain_eq_univ_of_complete (I := I) p₀
  refine ⟨fun w₁ w₂ heq ↦ ?_, fun x ↦ ?_⟩
  · set γ₁ := maximalGeodesic I M p₀ w₁; set γ₂ := maximalGeodesic I M p₀ w₂
    have hfrom (w : TangentSpace I p₀) : IsGeodesicCurveOnFrom I (maximalGeodesic I M p₀ w)
        univ p₀ w := (by rw [geodesicInterval_eq_preimage_expDomain, hexp, preimage_univ] :
      geodesicInterval I M p₀ w = univ) ▸ isGeodesicCurveOnFrom_maximalGeodesic (I := I) p₀ w
    have hg (w : TangentSpace I p₀) : curveVelocityWithin I (maximalGeodesic I M p₀ w) univ 1 =
        lam⁻¹ • mgradient I f (maximalGeodesic I M p₀ w 1) := by
      have h := mgradient_geodesic_eq_smul_of_hessian_eq hf hhess
        (isGeodesicCurveOn_univ.mp (hfrom w).isGeodesicCurveOn) (by rwa [(hfrom w).base_eq]) 1
      rw [h, mul_one, ← curveVelocity_apply, ← congrFun curveVelocityWithin_univ 1,
        inv_smul_smul₀ hlam]
    have h1 : γ₁ 1 = γ₂ 1 := by simpa only [γ₁, γ₂, ← riemannianExp_def] using heq
    have hlift1 : curveVelocityLiftWithin I γ₁ univ 1 = curveVelocityLiftWithin I γ₂ univ 1 := by
      rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hg w₁, hg w₂]
      exact congrArg (fun y ↦ TotalSpace.mk' E y (lam⁻¹ • mgradient I f y)) h1
    have hlift0 := (hfrom w₁).isGeodesicCurveOn.curveVelocityLiftWithin_eqOn
      (hfrom w₂).isGeodesicCurveOn isPreconnected_univ (mem_univ 1) hlift1 (mem_univ 0)
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply] at hlift0
    exact congrArg TotalSpace.snd
      ((hfrom w₁).initial_eq.symm.trans (hlift0.trans (hfrom w₂).initial_eq))
  · obtain ⟨v, rfl, -⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp x; exact ⟨v, rfl⟩

/-- **Canonical Tashiro Riemannian isometry** $\Phi_L(v) = \exp_{p_0}(L v) : \mathbb{R}^n \to M$
from a linear isometry $L : \mathbb{R}^n \xrightarrow{\sim} T_{p_0} M$ at $\nabla f(p_0) = 0$. -/
def tashiroRiemannianIsometry [ConnectedSpace M] {n : ℕ} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {lam : ℝ} (hlam : lam ≠ 0)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {p₀ : M} (hp₀ : mgradient I f p₀ = 0)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I p₀) :
    TauCeti.RiemannianIsometry (𝓡 n) I (EuclideanSpace ℝ (Fin n)) M :=
  let hlocL : TauCeti.IsLocalRiemannianIsometry (𝓡 n) 𝓘(ℝ, TangentSpace I p₀) L := by
    simpa [AffineIsometryEquiv.coe_toRiemannianIsometry] using
      L.toAffineIsometryEquiv.toRiemannianIsometry.isLocalRiemannianIsometry
  let hloc : TauCeti.IsLocalRiemannianIsometry (𝓡 n) I (riemannianExp I M p₀ ∘ L) :=
    (isLocalRiemannianIsometry_riemannianExp_of_curvatureTensor_eq_zero
      (curvatureTensor_eq_zero_of_hessian_eq hf hlam hhess) p₀).comp hlocL
  let hdiffeo : IsLocalDiffeomorph (𝓡 n) I ∞ (riemannianExp I M p₀ ∘ L) :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hloc.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hloc.isInvertible_mfderiv
  { toDiffeomorph := hdiffeo.diffeomorphOfBijective
      ((bijective_riemannianExp_of_hessian_eq hf hlam hhess hp₀).comp L.bijective)
    inner_mfderiv' := fun v w₁ w₂ ↦ by
      rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]; exact hloc.inner_mfderiv v w₁ w₂ }

/-- Evaluation formula for `tashiroRiemannianIsometry`: $\Phi_L(v) = \exp_{p_0}(L v)$. -/
@[simp]
theorem tashiroRiemannianIsometry_apply [ConnectedSpace M] {n : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hlam : lam ≠ 0)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {p₀ : M} (hp₀ : mgradient I f p₀ = 0)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I p₀) (v : EuclideanSpace ℝ (Fin n)) :
    tashiroRiemannianIsometry hf hlam hhess hp₀ L v = riemannianExp I M p₀ (L v) := by
  change (IsLocalDiffeomorph.diffeomorphOfBijective _ _) v = _
  rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]; rfl

/-- `tashiroRiemannianIsometry` sends $0 \in \mathbb{R}^n$ to the critical point $p_0$. -/
theorem tashiroRiemannianIsometry_zero [ConnectedSpace M] {n : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hlam : lam ≠ 0)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {p₀ : M} (hp₀ : mgradient I f p₀ = 0)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I p₀) :
    tashiroRiemannianIsometry hf hlam hhess hp₀ L 0 = p₀ := by
  simp [map_zero, riemannianExp_zero]

/-- Pullback of $f$ along `tashiroRiemannianIsometry`:
$f(\Phi_L(v)) = \frac{\lambda}{2}\|v\|^2 + f(p_0)$ for all $v \in \mathbb{R}^n$. -/
theorem apply_tashiroRiemannianIsometry [ConnectedSpace M] {n : ℕ} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hlam : lam ≠ 0)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    {p₀ : M} (hp₀ : mgradient I f p₀ = 0)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I p₀) (v : EuclideanSpace ℝ (Fin n)) :
    f (tashiroRiemannianIsometry hf hlam hhess hp₀ L v) = (lam / 2) * ‖v‖ ^ 2 + f p₀ := by
  obtain ⟨hγ, hγ0, hγnorm⟩ := isGeodesicCurve_maximalGeodesic_of_complete (I := I) p₀ (L v)
  have hq := apply_geodesic_eq_quadratic_of_hessian_eq hf hhess hγ 1
  rw [Function.comp_apply, ← riemannianExp_def] at hq
  have hg0 : mgradient I f (maximalGeodesic I M p₀ (L v) 0) = 0 := by rwa [hγ0]
  rw [tashiroRiemannianIsometry_apply, hq, congrArg f hγ0, hg0, inner_zero_left, zero_mul,
    add_zero, hγnorm 0, L.norm_map]; ring

/-- **Tashiro's Euclidean Rigidity Theorem**: if $(M^n, g)$ is a complete connected smooth
boundaryless $n$-dimensional Riemannian manifold admitting $f \in C^\infty(M)$ with
$\mathrm{Hess}\,f = \lambda g$ for $\lambda \ne 0$, then there exist a global smooth Riemannian
isometry $\Phi : \mathbb{R}^n \xrightarrow{\sim} M$ and $c \in \mathbb{R}$ with
$\nabla f(\Phi(0)) = 0$, $c = f(\Phi(0))$, and $f(\Phi(v)) = \frac{\lambda}{2}\|v\|^2 + c$. -/
theorem exists_riemannianIsometry_euclideanSpace_of_hessian_eq [ConnectedSpace M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hlam : lam ≠ 0)
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v) :
    ∃ (Φ : TauCeti.RiemannianIsometry (𝓡 n) I (EuclideanSpace ℝ (Fin n)) M) (c : ℝ),
      mgradient I f (Φ 0) = 0 ∧ c = f (Φ 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin n), f (Φ v) = (lam / 2) * ‖v‖ ^ 2 + c := by
  obtain ⟨p₀, hp₀, -⟩ := existsUnique_mgradient_eq_zero_of_hessian_eq hf hlam hhess
  have hfin : Module.finrank ℝ (TangentSpace I p₀) = n :=
    (TauCeti.finrank_tangentSpace (I := I) p₀).trans hdim
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I p₀ :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p₀)).reindex (finCongr hfin)).repr.symm
  refine ⟨tashiroRiemannianIsometry hf hlam hhess hp₀ L, f p₀,
    by rwa [tashiroRiemannianIsometry_zero], by rw [tashiroRiemannianIsometry_zero],
    apply_tashiroRiemannianIsometry hf hlam hhess hp₀ L⟩

end CompleteManifoldRigidity

section CompactObstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Compactness obstruction**: on a nonempty compact smooth boundaryless Riemannian manifold of
dimension $n \ge 1$, any $f \in C^2(M)$ with $\mathrm{Hess}\,f = \lambda g$ has $\lambda = 0$. -/
theorem eq_zero_of_compactSpace_of_hessian_eq [Nonempty M] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v) :
    lam = 0 := by
  obtain ⟨pmin, -, hpmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  obtain ⟨pmax, -, hpmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous.continuousOn
  have hfin (p : M) : 0 < Module.finrank ℝ (TangentSpace I p) := by
    rw [TauCeti.finrank_tangentSpace]; omega
  have hge := hessian_self_nonneg_of_isLocalMin hf.contMDiffAt (hpmin.isLocalMin Filter.univ_mem)
    (stdOrthonormalBasis ℝ (TangentSpace I pmin) ⟨0, hfin pmin⟩)
  have hle := hessian_self_nonpos_of_isLocalMax hf.contMDiffAt (hpmax.isLocalMax Filter.univ_mem)
    (stdOrthonormalBasis ℝ (TangentSpace I pmax) ⟨0, hfin pmax⟩)
  rw [hhess, real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ _).orthonormal.1 _,
    one_pow, mul_one] at hge hle
  linarith

/-- On a connected compact smooth boundaryless Riemannian manifold of dimension $n \ge 1$, any
$f \in C^2(M)$ satisfying $\mathrm{Hess}\,f = \lambda g$ is constant. -/
theorem eq_const_of_compactSpace_of_hessian_eq [ConnectedSpace M] [CompactSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) {lam : ℝ}
    (hhess : ∀ x (u v : TangentSpace I x), hessian I f x u v = lam * inner ℝ u v)
    (x y : M) : f x = f y := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := 2) (by norm_num)
  have hlam0 : lam = 0 := eq_zero_of_compactSpace_of_hessian_eq hdim hf hhess; subst hlam0
  have hcov0 (z : M) (u : TangentSpace I z) : leviCivitaConnection I M (mgradient I f) z u = 0 :=
    by simpa using leviCivitaConnection_mgradient_eq_smul_of_hessian_eq hhess z u
  have hG : MDiff (T% (mgradient I f)) := mdifferentiable_mgradient hf
  have hsq : (fun w : M ↦ ‖mgradient I f w‖ ^ 2) =
      fun w : M ↦ inner ℝ (mgradient I f w) (mgradient I f w) :=
    funext fun w ↦ (real_inner_self_eq_norm_sq _).symm
  have hnorm_mdiff : MDifferentiable I 𝓘(ℝ) (fun w : M ↦ ‖mgradient I f w‖ ^ 2) := fun z ↦
    hsq ▸ MDifferentiableAt.inner_bundle (IB := I) (F := E) (E := fun w : M ↦ TangentSpace I w)
      (b := id) (hG z) (hG z)
  have hnorm_const : ∀ a b : M, ‖mgradient I f a‖ ^ 2 = ‖mgradient I f b‖ ^ 2 :=
    hnorm_mdiff.apply_eq_of_mfderiv_eq_zero fun z ↦ by
      ext u; rw [zero_apply, hsq]
      change mvfderiv I (fun w ↦ inner ℝ (mgradient I f w) (mgradient I f w)) z u = 0
      simpa only [FiberBundle.extend_apply_self, hcov0 z u, inner_zero_left, inner_zero_right,
        add_zero] using (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
          (FiberBundle.extend E u) (hG z) (hG z)
  obtain ⟨pmin, -, hpmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  have hpmin0 : mgradient I f pmin = 0 := (mgradient_eq_zero_iff (I := I)).mpr
    (mem_criticalPoints.mp ((hpmin.isLocalMin Filter.univ_mem).mem_criticalPoints (I := I)))
  have hgrad_zero (z : M) : mgradient I f z = 0 := by
    have hz := hnorm_const z pmin
    rwa [hpmin0, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hz
  exact (hf.mdifferentiable (by norm_num)).apply_eq_of_mfderiv_eq_zero (fun z ↦ by
    ext u; change mvfderiv I f z u = 0; rw [← inner_mgradient, hgrad_zero z, inner_zero_left]) x y

end CompactObstruction

/-! ### 4. Model calibration and hypothesis-sharpness witnesses -/

section CalibrationAndSharpness

/-- **Euclidean quadratic gradient calibration**: on $\mathbb{R}^n$,
$f(x) = \frac{\lambda}{2}\|x\|^2 + c$ satisfies $\nabla f(x) = \lambda x$. -/
theorem mgradient_euclidean_quadratic (n : ℕ) (lam c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mgradient (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) ↦ (lam / 2) * ‖y‖ ^ 2 + c) x = lam • x := by
  apply (NormedSpace.fromTangentSpace x).injective; apply ext_inner_right ℝ; intro v
  conv_lhs =>
    rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply v,
      ← inner_tangentSpace_vectorSpace]
  have hfd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (lam / 2)).add_const c
  rw [inner_mgradient, mvfderiv_eq_fderiv, hfd.fderiv,
    show NormedSpace.fromTangentSpace (𝕜 := ℝ) x (lam • x : TangentSpace (𝓡 n) x) = lam • x from
      rfl, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    (NormedSpace.fromTangentSpace x).apply_symm_apply v]
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]; ring

/-- **Euclidean quadratic Hessian calibration**: on $\mathbb{R}^n$,
$f(x) = \frac{\lambda}{2}\|x\|^2 + c$ satisfies
$\mathrm{Hess}\,f(u, v) = \lambda \langle u, v \rangle$. -/
theorem hessian_euclidean_quadratic (n : ℕ) (lam c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u v : TangentSpace (𝓡 n) x) :
    hessian (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) ↦ (lam / 2) * ‖y‖ ^ 2 + c) x u v =
      lam * inner ℝ u v := by
  have hG : mgradient (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) ↦ (lam / 2) * ‖y‖ ^ 2 + c) =
      fun y : EuclideanSpace ℝ (Fin n) ↦ (lam • y : TangentSpace (𝓡 n) y) :=
    funext (mgradient_euclidean_quadratic n lam c)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ lam • y)
      (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).const_smul lam
  have hconn := leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin n))
    (V := fun y : EuclideanSpace ℝ (Fin n) ↦ (lam • y : TangentSpace (𝓡 n) y))
    hfd.differentiableAt (tangentSpaceCastModel (𝓡 n) x u)
  have hcov : leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (lam • y : TangentSpace (𝓡 n) y)) x u = lam • u := by
    apply (tangentSpaceCastModel (𝓡 n) x).injective; simpa [hfd.fderiv] using hconn
  rw [hessian_def, hG, hcov, real_inner_smul_left]

/-- Smooth round Riemannian metric of radius $1$ on $S^1 \subset \mathbb{R}^2$. -/
@[expose]
def roundUnitCircleMetric :
    ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ TangentSpace (𝓡 1) x) :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin 2)) (n := 1) 1 zero_lt_one

/-- The unit circle $S^1 \subset \mathbb{R}^2$ equipped with its smooth round Riemannian metric. -/
abbrev roundUnitCircle : Type := TauCeti.WithMetric roundUnitCircleMetric

/-- **Sharpness of $\lambda \ne 0$ on the compact round unit circle $S^1$**: $S^1$ is a complete
connected compact smooth boundaryless $1$-dimensional Riemannian manifold on which constant $f = c$
satisfies $\mathrm{Hess}\,f = 0 \cdot g$, yet no continuous surjection onto $\mathbb{R}^1$ and no
Riemannian isometry $\mathbb{R}^1 \xrightarrow{\sim} S^1$ exist. -/
theorem hessian_const_roundUnitCircle_and_isEmpty_riemannianIsometry (c : ℝ) :
    ∃ (_ : MetricSpace roundUnitCircle),
      IsRiemannianManifold (𝓡 1) roundUnitCircle ∧ CompleteSpace roundUnitCircle ∧
      ConnectedSpace roundUnitCircle ∧ CompactSpace roundUnitCircle ∧
      ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun _ : roundUnitCircle ↦ c) ∧
      (∀ (x : roundUnitCircle) (u v : TangentSpace (𝓡 1) x),
        hessian (𝓡 1) (fun _ : roundUnitCircle ↦ c) x u v = 0 * inner ℝ u v) ∧
      (¬∃ ψ : roundUnitCircle → EuclideanSpace ℝ (Fin 1), Continuous ψ ∧ Surjective ψ) ∧
      IsEmpty (TauCeti.RiemannianIsometry (𝓡 1) (𝓡 1)
        (EuclideanSpace ℝ (Fin 1)) roundUnitCircle) := by
  let eS := (TauCeti.WithMetric.homeomorph roundUnitCircleMetric).symm
  let _ : T2Space roundUnitCircle := eS.t2Space
  let _ : LocallyCompactSpace roundUnitCircle := Manifold.locallyCompact_of_finiteDimensional (𝓡 1)
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by omega)
  let _ : ConnectedSpace roundUnitCircle := eS.surjective.connectedSpace eS.continuous
  let _ : MetricSpace roundUnitCircle := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) _
  have hno_surj : ¬∃ ψ : roundUnitCircle → EuclideanSpace ℝ (Fin 1),
      Continuous ψ ∧ Surjective ψ := by
    rintro ⟨ψ, hψ_cont, hψ_surj⟩
    obtain ⟨R, hR⟩ := (hψ_surj.range_eq ▸ image_univ ▸ isCompact_univ.image hψ_cont :
      IsCompact (univ : Set (EuclideanSpace ℝ (Fin 1)))).isBounded.subset_closedBall 0
    have hv_mem := hR (mem_univ ((|R| + 1) •
      stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 1)) ⟨0, by simp⟩))
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 1))).orthonormal.1 _, mul_one,
      Real.norm_of_nonneg (by positivity)] at hv_mem
    linarith [le_abs_self R]
  refine ⟨‹_›, inferInstance, completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete,
    inferInstance, inferInstance, contMDiff_const, fun x u v ↦ ?_, hno_surj,
    ⟨fun Φ ↦ hno_surj ⟨Φ.symm, Φ.symm.toDiffeomorph.continuous, Φ.symm.surjective⟩⟩⟩
  rw [hessian_def, mgradient_const, (leviCivitaConnection (𝓡 1) roundUnitCircle).zero,
    Pi.zero_apply, zero_apply, inner_zero_left, zero_mul]

/-- The open Euclidean unit ball $B_1(0) \subset \mathbb{R}^n$ as an open submanifold. -/
@[expose]
def euclideanOpenUnitBall (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The origin belongs to `euclideanOpenUnitBall n`. -/
theorem zero_mem_euclideanOpenUnitBall (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ euclideanOpenUnitBall n := Metric.mem_ball_self zero_lt_one

/-- **Sharpness of completeness on $B_1(0) \subset \mathbb{R}^n$** ($n \ge 1$): $B_1(0)$ is a
connected smooth boundaryless $n$-dimensional Riemannian manifold on which
$f(x) = \frac{\lambda}{2}\|x - x_0\|^2$ ($\|x_0\| > 1$, $\lambda \ne 0$) satisfies
$\mathrm{Hess}\,f = \lambda g$, yet $f$ has no critical point in $B_1(0)$ and $B_1(0)$ is neither
metric-complete nor geodesically complete nor Riemannian isometric to $\mathbb{R}^n$. -/
theorem hessian_offCenterQuadratic_openUnitBall_sharpness {n : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : 1 < ‖x₀‖) {lam : ℝ} (hlam : lam ≠ 0) :
    let U := euclideanOpenUnitBall n
    let f : U → ℝ := fun x ↦ (lam / 2) * ‖(x : EuclideanSpace ℝ (Fin n)) - x₀‖ ^ 2
    IsRiemannianManifold (𝓡 n) U ∧ ConnectedSpace U ∧ ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f ∧
      (∀ (x : U) (u v : TangentSpace (𝓡 n) x), hessian (𝓡 n) f x u v = lam * inner ℝ u v) ∧
      (∀ x : U, mgradient (𝓡 n) f x ≠ 0) ∧ ¬CompleteSpace U ∧
      ¬IsGeodesicallyCompleteAt (𝓡 n) U ⟨0, zero_mem_euclideanOpenUnitBall n⟩ ∧
      IsEmpty (TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) U) := by
  intro U f
  have hconv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin n))) := convex_ball 0 1
  let _ := U.isRiemannianManifold_of_convex hconv
  let _ : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    ⟨⟨0, zero_mem_euclideanOpenUnitBall n⟩, hconv.isPreconnected⟩
  let F₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (lam / 2) * ‖z‖ ^ 2 + 0
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (lam / 2) * ‖y - x₀‖ ^ 2
  let τ := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (-x₀)
  have hsq_cd : ContDiff ℝ ∞ F₀ := (contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const
  have hF_eq : F = F₀ ∘ τ := by ext y; simp [F, F₀, τ, sub_eq_add_neg, add_comm]
  have hτ : TauCeti.IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) τ := by
    simpa [AffineIsometryEquiv.coe_toRiemannianIsometry] using
      τ.toRiemannianIsometry.isLocalRiemannianIsometry
  have hF_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F := hF_eq ▸ hsq_cd.contMDiff.comp hτ.contMDiff
  have hF_hess (y : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) y) :
      hessian (𝓡 n) F y u v = lam * inner ℝ u v := hF_eq ▸
    hessian_comp_isLocalRiemannianIsometry_eq_smul_inner hτ (hsq_cd.contMDiff.of_le (by simp))
      (hessian_euclidean_quadratic n lam 0) y u v
  have hι : TauCeti.IsLocalRiemannianIsometry (𝓡 n) (𝓡 n) (Subtype.val : U → _) :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun x ↦ mfderiv_subtype_val (I := 𝓡 n) x ▸
        ⟨tangentSpaceOpenEquiv x, rfl⟩
      inner_mfderiv := fun x v w ↦ by rw [mfderiv_subtype_val, inner_tangentSpace_open]; rfl }
  have hf_smooth : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f := hF_smooth.comp hι.contMDiff
  have hf_hess (x : U) (u v : TangentSpace (𝓡 n) x) : hessian (𝓡 n) f x u v = lam * inner ℝ u v :=
    hessian_comp_isLocalRiemannianIsometry_eq_smul_inner hι (hF_smooth.of_le (by simp))
      hF_hess x u v
  have hno_crit (x : U) : mgradient (𝓡 n) f x ≠ 0 := fun hgrad0 ↦ by
    have hx_mem : (x : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 1 := x.2
    rw [Metric.mem_ball, dist_zero_right] at hx_mem
    have hne_x : (x : EuclideanSpace ℝ (Fin n)) - x₀ ≠ 0 := fun hsub ↦ by
      rw [sub_eq_zero.mp hsub] at hx_mem; linarith
    let vE : EuclideanSpace ℝ (Fin n) := (x : EuclideanSpace ℝ (Fin n)) - x₀
    let vU : TangentSpace (𝓡 n) x := (tangentSpaceOpenEquiv (I := 𝓡 n) x).symm
      ((NormedSpace.fromTangentSpace (x : EuclideanSpace ℝ (Fin n))).symm vE)
    have hmf : mvfderiv (𝓡 n) f x vU = 0 := by rw [← inner_mgradient, hgrad0, inner_zero_left]
    have hchain : mvfderiv (𝓡 n) f x vU = fderiv ℝ F (x : EuclideanSpace ℝ (Fin n)) vE := by
      rw [show f = F ∘ (Subtype.val : U → _) from rfl, mvfderiv, mfderiv_comp x
        (hF_smooth.mdifferentiableAt (by simp)) (hι.contMDiff.mdifferentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, mfderiv_subtype_val]
      change mvfderiv (𝓡 n) F _ (tangentSpaceOpenEquiv (I := 𝓡 n) x vU) = _
      simp only [vU, ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    have hF_fd : fderiv ℝ F (x : EuclideanSpace ℝ (Fin n)) vE = lam * ‖vE‖ ^ 2 := by
      rw [show F = fun y : EuclideanSpace ℝ (Fin n) ↦ (lam / 2) * ‖id y - x₀‖ ^ 2 from rfl,
        (((hasFDerivAt_id (x : EuclideanSpace ℝ (Fin n))).sub_const x₀).norm_sq.const_mul
          (lam / 2)).fderiv]
      simp only [id_eq, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul, smul_eq_mul, vE]; ring
    rw [hchain, hF_fd] at hmf
    exact hlam ((mul_eq_zero.mp hmf).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hne_x)).ne')
  have hnot_comp : ¬CompleteSpace U := fun _ ↦ by
    obtain ⟨p₀, hp₀, -⟩ := existsUnique_mgradient_eq_zero_of_hessian_eq hf_smooth hlam hf_hess
    exact hno_crit p₀ hp₀
  let c₀ : U := ⟨0, zero_mem_euclideanOpenUnitBall n⟩
  have hnot_geod : ¬IsGeodesicallyCompleteAt (𝓡 n) U c₀ := fun hg ↦
    hnot_comp ((completeSpace_iff_isGeodesicallyCompleteAt (I := 𝓡 n) c₀).mpr hg)
  exact ⟨‹_›, ‹_›, hf_smooth, hf_hess, hno_crit, hnot_comp, hnot_geod, ⟨fun Φ ↦
    hnot_geod ((Φ.forall_isGeodesicallyCompleteAt_iff.mp isGeodesicallyCompleteAt_model_space) c₀)⟩⟩

end CalibrationAndSharpness

end Manifold
