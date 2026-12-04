/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKillingCurvature
public import PaperLib.Geometry.Riemannian.TashiroHessianRigidity
public import PaperLib.Geometry.Riemannian.WarpedLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.Diffeomorph.ChartLinear
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.RegularValue.Level
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Killing.Flow
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Proper

/-!
# Conformal Gradient Rigidity and Warped-Product Splitting

Formalizes the foundational rigidity and warped-product splitting ingredients for conformal
gradient vector fields on complete Riemannian manifolds, proved under standard Lean axioms:

1. **Compact non-positively Einstein rigidity**: on a compact, connected, Hausdorff, boundaryless
   smooth Riemannian $n$-manifold ($n \ge 2$) with $\mathrm{Ric} = (n - 1) k g$ ($k \le 0$), any
   smooth solution to $\mathrm{Hess}\,\varphi = \sigma\,g$ is constant with $\sigma \equiv 0$
   (`Manifold.eq_const_of_hessian_eq_smul_of_compactSpace_of_nonpos_einstein`).
2. **Universal Obata equation and conservation law in dimension $n \ge 2$**: on an Einstein
   manifold with $\mathrm{Ric} = (n - 1) k g$, $\mathrm{Hess}\,\varphi = \sigma\,g$ implies
   $\mathrm{Hess}\,\sigma = -k\sigma\,g$ and constancy of $\|\nabla\sigma\|^2 + k\sigma^2$
   (`Manifold.hessian_conformalFactor_of_einstein_of_finrank_ge_two`,
   `Manifold.norm_sq_mgradient_add_mul_sq_const_of_hessian_eq_neg_mul`).
3. **Ricci-flat conformal-factor constancy**: on a connected, Hausdorff smooth Riemannian
   $n$-manifold ($n \ge 2$) with $\mathrm{Ric} = 0$, every smooth solution to
   $\mathrm{Hess}\,\varphi = \sigma\,g$ has constant conformal factor $\sigma$
   (`Manifold.eq_const_conformalFactor_of_hessian_eq_smul_of_ricci_flat`).
4. **Global warped-product splitting along unit-speed gradients**: a smooth function $\rho$ with
   $\|\nabla\rho\| \equiv 1$ and $\nabla_v(\nabla\rho) = (f'(\rho)/f(\rho))\,(v - \langle v,
   \nabla\rho\rangle\nabla\rho)$ splits $(M, g)$ globally and isometrically as
   $\mathbb{R} \times_f N$ (`Manifold.warpedProd_splitting_of_unit_gradient`).

## Main declarations

- `Manifold.eq_const_of_hessian_eq_smul_of_compactSpace_of_nonpos_einstein`: compact
  non-positively Einstein rigidity (`n ≥ 2`, `k ≤ 0`).
- `Manifold.hessian_conformalFactor_of_einstein_of_finrank_ge_two`: universal Obata Hessian
  equation `Hess σ = -k σ g` in dimension `n ≥ 2`.
- `Manifold.norm_sq_mgradient_add_mul_sq_const_of_hessian_eq_neg_mul`: constancy of
  `‖∇σ‖² + k σ²` along preconnected solutions to `Hess σ = -k σ g`.
- `Manifold.eq_const_conformalFactor_of_hessian_eq_smul_of_ricci_flat`: constancy of the
  conformal factor `σ` on connected Ricci-flat manifolds (`n ≥ 2`).
- `Manifold.warpedProd_splitting_of_unit_gradient`: global warped-product splitting
  `ℝ ×_f N ≃ᵢ M` along a unit-speed gradient field.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function InnerProductSpace
  MeasureTheory Metric Module Set VectorField
open scoped Bundle ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold
  RealInnerProductSpace TauCeti Topology

namespace Manifold

open TauCeti TauCeti.Manifold

universe u

/-! ### 0. Shared calculus, geodesic, and product-slice helpers -/

section Helpers

private lemma geodesicInterval_eq_univ_of_complete
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ z : M, IsGeodesicallyCompleteAt I M z) (x : M) (v : TangentSpace I x) :
    geodesicInterval I M x v = univ := by
  rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp x), preimage_univ]

private lemma isGeodesicCurve_maximalGeodesic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ z : M, IsGeodesicallyCompleteAt I M z) (x : M) (v : TangentSpace I x) :
    IsGeodesicCurve I (maximalGeodesic I M x v) :=
  isGeodesicCurveOn_univ.mp (geodesicInterval_eq_univ_of_complete hcomp x v ▸
    (isGeodesicCurveOnFrom_maximalGeodesic x v).isGeodesicCurveOn)

private lemma curveVelocity_maximalGeodesic_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (x : M) (v : TangentSpace I x) :
    curveVelocity I (maximalGeodesic I M x v) 0 = v := by
  have hcv : curveVelocity I (maximalGeodesic I M x v) 0 =
      curveVelocityWithin I (maximalGeodesic I M x v) (geodesicInterval I M x v) 0 :=
    (curveVelocityWithin_of_mem_nhds
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).symm
  exact eq_of_heq (hcv ▸ (isGeodesicCurveOnFrom_maximalGeodesic x v).velocity_heq)

private lemma mfderiv_prod_fst_slice
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {g : ℝ × N → M'} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) I' ∞ g)
    (t : ℝ) (y : N) (s : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I' g (t, y)
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, y)).symm (s, 0)) =
      mfderiv 𝓘(ℝ, ℝ) I' (fun r : ℝ ↦ g (r, y)) t s := by
  have hf := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := J) y t)
  have hmf1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r : ℝ ↦ (r, y)) t =
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)).prod 0 := hf.mfderiv
  have hfeq : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r : ℝ ↦ (r, y)) t s =
      (tangentSpaceProdEquiv (t, y)).symm (s, 0) := by
    rw [hmf1, tangentSpaceProdEquiv_symm_apply]; rfl
  rw [← hfeq]
  exact (mfderiv_comp_apply t ((hg.mdifferentiable (by simp)) (t, y)) hf.mdifferentiableAt s).symm

private lemma mfderiv_prod_snd_slice
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {g : ℝ × N → M'} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) I' ∞ g)
    (t : ℝ) (y : N) (w : TangentSpace J y) :
    mfderiv (𝓘(ℝ, ℝ).prod J) I' g (t, y)
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, y)).symm (0, w)) =
      mfderiv J I' (fun z : N ↦ g (t, z)) y w := by
  have hf := (hasMFDerivAt_const (I := J) (I' := 𝓘(ℝ, ℝ)) t y).prodMk
    (hasMFDerivAt_id (I := J) y)
  have hmf1 : mfderiv J (𝓘(ℝ, ℝ).prod J) (fun z : N ↦ (t, z)) y =
      ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (TangentSpace J y)) := hf.mfderiv
  have hfeq : mfderiv J (𝓘(ℝ, ℝ).prod J) (fun z : N ↦ (t, z)) y w =
      (tangentSpaceProdEquiv (t, y)).symm (0, w) := by
    rw [hmf1, tangentSpaceProdEquiv_symm_apply]; rfl
  rw [← hfeq]
  exact (mfderiv_comp_apply y ((hg.mdifferentiable (by simp)) (t, y)) hf.mdifferentiableAt w).symm

end Helpers

/-! ### 1. Compact non-positively Einstein rigidity -/

section CompactNonposEinstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Compact non-positively Einstein rigidity**: on a compact, connected, Hausdorff, boundaryless
smooth Riemannian manifold $(M, g)$ of dimension $n \ge 2$ with $\mathrm{Ric} = (n - 1) k g$
($k \le 0$), every smooth function $\varphi : M \to \mathbb{R}$ satisfying
$\mathrm{Hess}\,\varphi = \sigma\,g$ is constant on $M$ and forces $\sigma \equiv 0$. -/
theorem eq_const_of_hessian_eq_smul_of_compactSpace_of_nonpos_einstein
    (hdim : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : k ≤ 0)
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        ((Module.finrank ℝ E : ℝ) - 1) * k * inner ℝ u v)
    {φ σ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = σ x * inner ℝ u v) :
    (∀ x y : M, φ x = φ y) ∧ ∀ x : M, σ x = 0 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hck := ((isClosedConformalFieldWith_mgradient_iff hφ).2 hH).isConformalKillingFieldWith
  have hσ : ContMDiff I 𝓘(ℝ) ∞ σ := hck.contMDiff_conformalFactor (by omega)
  have hint := integral_norm_sq_mgradient_eq_mul_integral_sq_of_laplaceBeltrami_eq_neg_mul
    (lam := (Module.finrank ℝ E : ℝ) * k)
    (hσ.of_le (by simp)) (.of_compactSpace σ) fun x ↦ by
      rw [hck.laplaceBeltrami_conformalFactor_of_einstein hdim hRic x]; ring
  have hint0 : ∫ x, ‖mgradient I σ x‖ ^ 2 ∂riemannianVolume I M = 0 :=
    le_antisymm (hint ▸ mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hk)
      (integral_nonneg fun _ ↦ sq_nonneg _))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcont_norm : Continuous (fun x : M ↦ ‖mgradient I σ x‖ ^ 2) :=
    (show (fun x : M ↦ ‖mgradient I σ x‖ ^ 2) =
        fun x ↦ inner ℝ (mgradient I σ x) (mgradient I σ x)
      from funext fun x ↦ (real_inner_self_eq_norm_sq _).symm) ▸
      (contMDiff_inner_mgradient (n := 1) (hσ.of_le (by simp)) (hσ.of_le (by simp))).continuous
  have hgrad0 : ∀ x : M, mgradient I σ x = 0 := fun x ↦ by
    by_contra hx
    have hlint := TauCeti.lintegral_riemannianVolume_pos (I := I) hcont_norm
      ⟨x, sq_pos_of_pos (norm_pos_iff.mpr hx)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_norm.integrable_of_hasCompactSupport (.of_compactSpace _))
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hint0, ENNReal.ofReal_zero] at hlint
    exact lt_irrefl 0 hlint
  have hmf : ∀ z : M, mfderiv I 𝓘(ℝ) σ z = 0 := fun z ↦ by
    ext v; simpa [mvfderiv] using congrArg (fun L ↦ L v) (mgradient_eq_zero_iff.mp (hgrad0 z))
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  have hσc : ∀ x : M, σ x = σ x₀ := fun x ↦
    (hσ.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf x x₀
  obtain ⟨hφc, hc0⟩ := eq_const_of_hessian_eq_smul_of_compactSpace (by omega)
    (hφ.of_le (by simp)) (fun x u v ↦ by rw [hH x u v, hσc x])
  exact ⟨hφc, fun x ↦ (hσc x).trans hc0⟩

end CompactNonposEinstein

/-! ### 2. Universal Obata Hessian equation in dimension `n ≥ 2` -/

section ObataDimGeTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Universal Obata Hessian equation in dimension `n ≥ 2`**: on a Hausdorff smooth Riemannian
manifold `(M, g)` of dimension `n ≥ 2` with `Ric = (n - 1) k g`, if `φ : M → ℝ` is smooth with
`Hess φ = σ g`, then `Hess σ = -k σ g`. -/
theorem hessian_conformalFactor_of_einstein_of_finrank_ge_two
    (hdim : 2 ≤ Module.finrank ℝ E) {k : ℝ}
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v =
        ((Module.finrank ℝ E : ℝ) - 1) * k * inner ℝ u v)
    {φ σ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = σ x * inner ℝ u v)
    (x : M) (u v : TangentSpace I x) :
    hessian I σ x u v = -k * σ x * inner ℝ u v := by
  have hcl : IsClosedConformalFieldWith I σ (mgradient I φ) :=
    (isClosedConformalFieldWith_mgradient_iff hφ).2 hH
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_le.mpr hdim; linarith
  have hdiv0 : ∀ z : M, divSkewCovariantDeriv I (mgradient I φ) z = 0 := fun z ↦ by
    rw [divSkewCovariantDeriv_eq_sum _ z (stdOrthonormalBasis ℝ (TangentSpace I z)),
      show skewCovariantDeriv I (mgradient I φ) = 0 from funext hcl.skewCovariantDeriv_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp
  have hgrad : mgradient I σ = (-k) • mgradient I φ := funext fun z ↦ by
    apply ext_inner_right ℝ; intro w
    have h1 := hcl.isConformalKillingFieldWith.ricciTensor_eq z w
    rw [hRic z (mgradient I φ z) w, hdiv0 z, inner_zero_left, sub_zero] at h1
    rw [Pi.smul_apply, real_inner_smul_left]; exact mul_left_cancel₀ hn1 (by linarith)
  have _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [hessian_def, hgrad, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const (-k)
    ((contMDiff_mgradient (n := 1) (hφ.of_le (by simp)) x).mdifferentiableAt one_ne_zero),
    smul_apply, real_inner_smul_left, ← hessian_def, hH x u v]
  ring

omit [T2Space M] in
/-- **Obata gradient-norm conservation law**: on a preconnected smooth Riemannian manifold
`(M, g)`, any smooth function `s : M → ℝ` satisfying `Hess s = -k s g` has constant scalar
`x ↦ ‖∇s(x)‖² + k s(x)²` across `M`. -/
theorem norm_sq_mgradient_add_mul_sq_const_of_hessian_eq_neg_mul
    [PreconnectedSpace M] {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {k : ℝ}
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I s x u v = -k * s x * inner ℝ u v)
    (x y : M) :
    ‖mgradient I s x‖ ^ 2 + k * s x ^ 2 = ‖mgradient I s y‖ ^ 2 + k * s y ^ 2 := by
  have _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hGd : ∀ z : M, MDiffAt (T% (mgradient I s)) z := fun z ↦
    (contMDiff_mgradient (n := 1) (hs.of_le (by simp)) z).mdifferentiableAt one_ne_zero
  have hcov : ∀ (z : M) (v : TangentSpace I z),
      (leviCivitaConnection I M) (mgradient I s) z v = (-k * s z) • v := fun z v ↦ by
    apply ext_inner_right ℝ; intro w; rw [← hessian_def, hH z v w, real_inner_smul_left]
  let g₁ : M → ℝ := fun z ↦ ‖mgradient I s z‖ ^ 2
  have hg₁_eq : g₁ = fun z ↦ inner ℝ (mgradient I s z) (mgradient I s z) :=
    funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
  have hg₁_diff : MDifferentiable I 𝓘(ℝ) g₁ := hg₁_eq ▸
    (contMDiff_inner_mgradient (n := 1) (hs.of_le (by simp))
      (hs.of_le (by simp))).mdifferentiable one_ne_zero
  let g₂ : M → ℝ := fun z ↦ k * s z ^ 2
  have hg₂_diff : MDifferentiable I 𝓘(ℝ) g₂ :=
    mdifferentiable_const.mul ((hs.mdifferentiable (by simp)).pow 2)
  let g : M → ℝ := g₁ + g₂
  have hg_diff : MDifferentiable I 𝓘(ℝ) g := hg₁_diff.add hg₂_diff
  have hmf : ∀ z : M, mfderiv I 𝓘(ℝ) g z = 0 := fun z ↦ by
    ext v
    have h0 := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      (FiberBundle.extend E v) (hGd z) (hGd z)
    simp only [FiberBundle.extend_apply_self] at h0
    rw [hcov z v, real_inner_smul_left, real_inner_smul_right,
      inner_mgradient (I := I) (f := s) v, inner_mgradient_right (I := I) (f := s) v] at h0
    have hsd : MDiffAt s z := (hs.mdifferentiable (by simp)) z
    have h1 : mvfderiv I g₁ z v = -2 * k * s z * mvfderiv I s z v := by
      rw [hg₁_eq]; linarith
    have h2 : mvfderiv I g₂ z v = 2 * k * s z * mvfderiv I s z v := by
      have hsq : mvfderiv I (fun r : M ↦ s r ^ 2) z v = 2 * s z * mvfderiv I s z v := by
        have hm := congrArg (fun L ↦ L v) (mvfderiv_fun_mul hsd hsd)
        simp only [pow_two, add_apply, smul_apply, smul_eq_mul] at hm ⊢; linarith
      have hcm := congrArg (fun L ↦ L v)
        (mvfderiv_const_smul (c := k) (hsd.pow 2 : MDiffAt (fun r : M ↦ s r ^ 2) z))
      change mvfderiv I g₂ z v = k * mvfderiv I (fun r : M ↦ s r ^ 2) z v at hcm
      rw [hcm, hsq]; ring
    change mfderiv I 𝓘(ℝ) (g₁ + g₂) z v = 0
    rw [mfderiv_add (hg₁_diff z) (hg₂_diff z)]
    change mvfderiv I g₁ z v + mvfderiv I g₂ z v = 0
    rw [h1, h2]; ring
  exact hg_diff.apply_eq_of_mfderiv_eq_zero hmf x y

end ObataDimGeTwo

/-! ### 3. Ricci-flat conformal-factor constancy -/

section RicciFlatRigidity

/-- **Ricci-flat conformal-factor constancy**: on a connected, Hausdorff smooth Riemannian
$n$-manifold $(M, g)$ ($n \ge 2$) with $\mathrm{Ric} = 0$, every smooth function
$\varphi : M \to \mathbb{R}$ satisfying $\mathrm{Hess}\,\varphi = \sigma\,g$ has constant
conformal factor $\sigma$. -/
theorem eq_const_conformalFactor_of_hessian_eq_smul_of_ricci_flat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v = 0)
    {φ σ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = σ x * inner ℝ u v)
    (x y : M) :
    σ x = σ y := by
  have hcl : IsClosedConformalFieldWith I σ (mgradient I φ) :=
    (isClosedConformalFieldWith_mgradient_iff hφ).2 hH
  have hσ_sm : ContMDiff I 𝓘(ℝ) ∞ σ :=
    hcl.isConformalKillingFieldWith.contMDiff_conformalFactor (by omega)
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_le.mpr hdim; linarith
  have hdiv0 : ∀ z : M, divSkewCovariantDeriv I (mgradient I φ) z = 0 := fun z ↦ by
    rw [divSkewCovariantDeriv_eq_sum _ z (stdOrthonormalBasis ℝ (TangentSpace I z)),
      show skewCovariantDeriv I (mgradient I φ) = 0 from funext hcl.skewCovariantDeriv_eq_zero]
    exact Finset.sum_eq_zero fun i _ ↦ by simp
  have hgrad : ∀ z : M, mgradient I σ z = 0 := fun z ↦ by
    apply ext_inner_right ℝ; intro w
    have h1 := hcl.isConformalKillingFieldWith.ricciTensor_eq z w
    rw [hRic z (mgradient I φ z) w, hdiv0 z, inner_zero_left, sub_zero] at h1
    rw [inner_zero_left]
    exact mul_left_cancel₀ hn1 (by linarith)
  have hmf : ∀ z : M, mfderiv I 𝓘(ℝ) σ z = 0 := fun z ↦ by
    ext v; simpa [mvfderiv] using congrArg (fun L ↦ L v) (mgradient_eq_zero_iff.mp (hgrad z))
  exact (hσ_sm.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf x y

end RicciFlatRigidity

/-! ### 4. Warped-product completeness and splitting along unit-gradient conformal potentials -/

section WarpedProductSplitting

private lemma edist_zero_slice_le_warpedProd
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    {f : ℝ → ℝ} (hf_pos : ∀ r : ℝ, 0 < f r)
    (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N f) (y₁ y₂ : N) :
    ENNReal.ofReal (f 0)⁻¹ *
        riemannianEDist (𝓘(ℝ, ℝ).prod (𝓡 m)) ((0 : ℝ), y₁) ((0 : ℝ), y₂) ≤
      riemannianEDist (𝓡 m) y₁ y₂ := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  let γ₀ : ℝ → ℝ × N := fun t ↦ ((0 : ℝ), γ t)
  have hγ₀ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 γ₀ (Icc 0 1) :=
    contMDiffOn_const.prodMk hγ
  have hed : riemannianEDist (𝓘(ℝ, ℝ).prod (𝓡 m)) ((0 : ℝ), y₁) ((0 : ℝ), y₂) ≤
      ENNReal.ofReal (f 0) * pathELength (𝓡 m) γ 0 1 := by
    refine (riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ).prod (𝓡 m))
      (x := ((0 : ℝ), y₁)) (y := ((0 : ℝ), y₂)) hγ₀
      (by simp [γ₀, h0]) (by simp [γ₀, h1]) zero_le_one).trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
    have hγu := (hγ.contMDiffAt (mem_of_superset (Ioo_mem_nhds hu.1 hu.2)
      Ioo_subset_Icc_self)).mdifferentiableAt one_ne_zero
    have hf₀ := (hasMFDerivAt_const (I := 𝓡 m) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) (γ u)).prodMk
      (hasMFDerivAt_id (I := 𝓡 m) (γ u))
    have hmf₀ : mfderiv (𝓡 m) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun z : N ↦ ((0 : ℝ), z)) (γ u) =
        ContinuousLinearMap.prod 0
          (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 m) (γ u))) := hf₀.mfderiv
    set v := mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 m)) γ₀ u (1 : TangentSpace 𝓘(ℝ, ℝ) u)
    set w := mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u)
    have hv_eq : tangentSpaceProdEquiv (γ₀ u) v = (0, w) := by
      have h1 : v =
          mfderiv (𝓡 m) (𝓘(ℝ, ℝ).prod (𝓡 m)) (fun z : N ↦ ((0 : ℝ), z)) (γ u) w :=
        mfderiv_comp_apply u hf₀.mdifferentiableAt hγu 1
      have h2 : v = (tangentSpaceProdEquiv (0, γ u)).symm (0, w) := by
        rw [h1, hmf₀, tangentSpaceProdEquiv_symm_apply]; rfl
      change tangentSpaceProdEquiv (0, γ u) v = (0, w)
      rw [h2, ContinuousLinearEquiv.apply_symm_apply]
    change ‖v‖ₑ ≤ ENNReal.ofReal (f 0) * ‖w‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hf_pos 0).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : ‖v‖ ^ 2 = (f 0 * ‖w‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq v, hwarp.inner_eq, hv_eq, inner_zero_left, zero_add,
        real_inner_self_eq_norm_sq, mul_pow]
    nlinarith [norm_nonneg v, mul_nonneg (hf_pos 0).le (norm_nonneg w)]
  calc ENNReal.ofReal (f 0)⁻¹ *
        riemannianEDist (𝓘(ℝ, ℝ).prod (𝓡 m)) ((0 : ℝ), y₁) ((0 : ℝ), y₂)
      ≤ ENNReal.ofReal (f 0)⁻¹ * (ENNReal.ofReal (f 0) * pathELength (𝓡 m) γ 0 1) :=
        mul_le_mul_of_nonneg_left hed zero_le
    _ = (ENNReal.ofReal (f 0)⁻¹ * ENNReal.ofReal (f 0)) * pathELength (𝓡 m) γ 0 1 :=
        (mul_assoc _ _ _).symm
    _ = pathELength (𝓡 m) γ 0 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hf_pos 0).le),
          inv_mul_cancel₀ (hf_pos 0).ne', ENNReal.ofReal_one, one_mul]

private theorem isGeodesicallyCompleteAt_warpedProd_snd
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [T2Space N] [ConnectedSpace N] [IsManifold (𝓡 m) ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : N ↦ TangentSpace (𝓡 m) y)]
    [RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    [IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ (ℝ × EuclideanSpace ℝ (Fin m))
      (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)]
    {f : ℝ → ℝ} (hf_pos : ∀ r : ℝ, 0 < f r)
    (hwarp : IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 m) N f)
    (hcomp_prod : ∀ p : ℝ × N, IsGeodesicallyCompleteAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N) p) :
    ∀ y : N, IsGeodesicallyCompleteAt (𝓡 m) N y := by
  have _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓡 m) (n := ∞) (F := EuclideanSpace ℝ (Fin m)) (V := fun y : N ↦ TangentSpace (𝓡 m) y)
  have _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, ℝ).prod (𝓡 m)) (n := ∞) (F := ℝ × EuclideanSpace ℝ (Fin m))
    (V := fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)
  have _ : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
  have _ : LocallyCompactSpace (ℝ × N) :=
    Manifold.locallyCompact_of_finiteDimensional (𝓘(ℝ, ℝ).prod (𝓡 m))
  let _ : MetricSpace (ℝ × N) := MetricSpace.ofRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N)
  have _ : IsRiemannianManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N) := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨y₀⟩ := (inferInstance : ConnectedSpace N).toNonempty
  have _ : CompleteSpace (ℝ × N) :=
    (completeSpace_iff_isGeodesicallyCompleteAt (I := 𝓘(ℝ, ℝ).prod (𝓡 m))
      ((0 : ℝ), y₀)).mpr (hcomp_prod ((0 : ℝ), y₀))
  have hLimProd : ∀ u : ℕ → N,
      (∀ δ > 0, ∃ K, ∀ m' ≥ K, ∀ k' ≥ K,
        riemannianEDist (𝓡 m) (u m') (u k') < ENNReal.ofReal δ) →
      ∃ y : N, Tendsto u atTop (𝓝 y) := fun u hu_edist ↦ by
    have hCauchy : CauchySeq (fun k : ℕ ↦ ((0 : ℝ), u k)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      have hδ : 0 < (f 0)⁻¹ * (ε / 2) := mul_pos (inv_pos.mpr (hf_pos 0)) (half_pos hε)
      obtain ⟨K, hK⟩ := hu_edist ((f 0)⁻¹ * (ε / 2)) hδ
      refine ⟨K, fun m' hm' k' hk' ↦ ?_⟩
      have hle := (edist_zero_slice_le_warpedProd hf_pos hwarp (u m') (u k')).trans_lt
        (hK m' hm' k' hk')
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ).prod (𝓡 m)), edist_dist,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (hf_pos 0).le),
        ENNReal.ofReal_lt_ofReal_iff hδ] at hle
      have hmul := mul_lt_mul_of_pos_left hle (hf_pos 0)
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hf_pos 0).ne', one_mul, one_mul] at hmul
      linarith
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
    exact ⟨p.2, continuous_snd.continuousAt.tendsto.comp hp⟩
  let _ : MetricSpace N := MetricSpace.ofRiemannianMetric (𝓡 m) N
  have _ : IsRiemannianManifold (𝓡 m) N := ⟨fun _ _ ↦ rfl⟩
  have _ : CompleteSpace N := Metric.complete_of_cauchySeq_tendsto fun u hu ↦
    hLimProd u fun δ hδ ↦ by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu δ hδ
      refine ⟨K, fun m' hm' k' hk' ↦ ?_⟩
      rw [← IsRiemannianManifold.out (I := 𝓡 m), edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (hK m' hm' k' hk')
  exact fun y ↦ isGeodesicallyCompleteAt_of_completeSpace y

private structure ZeroLevelSlice {M : Type u} (b : M → ℝ) : Type u where
  toSubtype : {x : M // b x = 0}

private instance instTopologicalSpaceZeroLevelSlice {M : Type u} [TopologicalSpace M]
    {b : M → ℝ} : TopologicalSpace (ZeroLevelSlice b) :=
  TopologicalSpace.induced ZeroLevelSlice.toSubtype inferInstance

private def zeroLevelSliceHomeomorph {M : Type u} [TopologicalSpace M] (b : M → ℝ) :
    ZeroLevelSlice b ≃ₜ {x : M // b x = 0} where
  toFun := ZeroLevelSlice.toSubtype
  invFun := ZeroLevelSlice.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private theorem exists_zeroLevelSlice_structure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {b : M → ℝ} (hb_sm : ContMDiff I 𝓘(ℝ) ∞ b) (hreg : IsRegularValue I 𝓘(ℝ) b 0) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (ι : N → M) (e0 : {x : M // b x = 0} ≃ N),
      (∀ y : N, ι y = (e0.symm y).1) ∧ ContMDiff (𝓡 n) I ∞ ι ∧
      (∀ y : N, (mfderiv (𝓡 n) I ι y).range = (mfderiv I 𝓘(ℝ) b (ι y)).ker) ∧
      (∀ (y : N) (w₁ w₂ : TangentSpace (𝓡 n) y),
        inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂)) ∧
      (∀ f : M → N, ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f) := by
  have hn : Module.finrank ℝ E - Module.finrank ℝ ℝ = n := by
    rw [hdim, Module.finrank_self]; omega
  let N₀ := {x : M // b x = 0}
  let cs₀ : ChartedSpace (Fin n → ℝ) N₀ :=
    regularLevelChartedSpace (fun x _ ↦ (hb_sm x).of_le (by simp)) hreg hn
  have him₀ : @IsManifold ℝ _ (Fin n → ℝ) _ _ (Fin n → ℝ) _ 𝓘(ℝ, Fin n → ℝ) ∞ N₀ _ cs₀ :=
    isManifold_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
  let L_euc : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  let Φ_euc : (Fin n → ℝ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℝ), 𝓡 n⟯ EuclideanSpace ℝ (Fin n) :=
    L_euc.toDiffeomorph
  let eWrap : ZeroLevelSlice b ≃ₜ N₀ := zeroLevelSliceHomeomorph b
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (ZeroLevelSlice b) :=
    let _ := cs₀
    let _ := Φ_euc.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀ :=
      ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) N₀
    eWrap.pullbackChartedSpace
  have hManN : IsManifold (𝓡 n) ∞ (ZeroLevelSlice b) := by
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    let _ := Φ_euc.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₀ :=
      ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) N₀
    have _ : IsManifold (𝓡 n) ∞ N₀ := Φ_euc.isManifold_chartedSpaceComp N₀
    exact eWrap.pullback_isManifold (𝓡 n) ∞
  have hchart_lin : ∀ p : N₀, ∀ᶠ q in 𝓝 p,
      chartAt (EuclideanSpace ℝ (Fin n)) (eWrap.symm p) (eWrap.symm q) =
        L_euc (@chartAt (Fin n → ℝ) _ N₀ _ cs₀ p q) := fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  let toSlice := let _ := cs₀; Homeomorph.toDiffeomorphOfChartAt eWrap.symm L_euc hchart_lin ∞
  let ι : ZeroLevelSlice b → M := fun y ↦ y.toSubtype.1
  have hι_eq : ι = (Subtype.val : N₀ → M) ∘ toSlice.symm := funext fun y ↦ by
    have hto : toSlice.toHomeomorph = eWrap.symm := by
      let _ := cs₀; exact eWrap.symm.toHomeomorph_toDiffeomorphOfChartAt L_euc hchart_lin ∞
    change y.toSubtype.1 = (toSlice.toHomeomorph.symm y).1; rw [hto]; rfl
  have hι_sm : ContMDiff (𝓡 n) I ∞ ι := by
    let _ := cs₀; rw [hι_eq]
    exact (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x)
      hreg hn).isImmersion.contMDiff.comp toSlice.symm.contMDiff
  have hι_inj : ∀ y : ZeroLevelSlice b, Function.Injective (mfderiv (𝓡 n) I ι y) := fun y ↦ by
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    rw [hι_eq, mfderiv_comp y (hval.isImmersion.contMDiff.mdifferentiable (by simp) _)
      (toSlice.symm.contMDiff.mdifferentiable (by simp) y)]
    have heq := Diffeomorph.mfderivToContinuousLinearEquiv_coe toSlice.symm (by simp) (x := y)
    exact (hval.isImmersion.mfderiv_injective (by simp) _).comp
      (heq ▸ (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).injective)
  have hι_range : ∀ y : ZeroLevelSlice b,
      (mfderiv (𝓡 n) I ι y).range = (mfderiv I 𝓘(ℝ) b (ι y)).ker := fun y ↦ by
    let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    have hsurj : Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) toSlice.symm y) := by
      have heq := Diffeomorph.mfderivToContinuousLinearEquiv_coe toSlice.symm (by simp) (x := y)
      exact heq ▸ (toSlice.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective
    rw [hι_eq]
    have hcd := mfderiv_comp y (hval.isImmersion.contMDiff.mdifferentiable (by simp) _)
      (toSlice.symm.contMDiff.mdifferentiable (by simp) y)
    have hrng : (mfderiv (𝓡 n) I ((Subtype.val : N₀ → M) ∘ toSlice.symm) y).range =
        (mfderiv 𝓘(ℝ, Fin n → ℝ) I (Subtype.val : N₀ → M) (toSlice.symm y)).range := by
      ext v; rw [LinearMap.mem_range, LinearMap.mem_range, hcd]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨_, hw⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      obtain ⟨w, rfl⟩ := hsurj u; exact ⟨w, hu⟩
    rw [hrng]
    exact range_mfderiv_coe_regularLevel (fun x _ ↦ (hb_sm x).of_le (by simp)) hreg hn _
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let gN := gM.pullback ι (by simpa using hι_sm) hι_inj
  let _ : RiemannianBundle (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    ⟨gN.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : ZeroLevelSlice b ↦ TangentSpace (𝓡 n) y) :=
    Bundle.instIsContMDiffRiemannianBundle gN
  have hinner_N : ∀ (y : ZeroLevelSlice b) (w₁ w₂ : TangentSpace (𝓡 n) y),
      inner ℝ w₁ w₂ =
        inner ℝ (mfderiv (𝓡 n) I ι y w₁) (mfderiv (𝓡 n) I ι y w₂) := fun y w₁ w₂ ↦ by
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle gN,
      ContMDiffRiemannianMetric.pullback_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
  have hlift : ∀ f : M → ZeroLevelSlice b, ContMDiff I I ∞ (ι ∘ f) → ContMDiff I (𝓡 n) ∞ f := by
    intro f hf; let _ := cs₀; have _ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N₀ := him₀
    have hval := isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hb_sm x) hreg hn
    have hf0 : ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ (toSlice.symm ∘ f) := by
      rw [hval.contMDiff_iff_comp]; exact (show (Subtype.val : N₀ → M) ∘ (toSlice.symm ∘ f) =
        ι ∘ f by rw [hι_eq]; rfl) ▸ hf
    exact (funext fun x ↦ by simp : f = toSlice ∘ (toSlice.symm ∘ f)) ▸ toSlice.contMDiff.comp hf0
  exact ⟨ZeroLevelSlice b, inferInstance, inferInstance, eWrap.isEmbedding.t2Space, hManN,
    inferInstance, inferInstance, ι, eWrap.symm.toEquiv, fun _ ↦ rfl, hι_sm, hι_range, hinner_N,
    hlift⟩

private theorem isCompleteVectorField_of_unit_warped_gradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {ρ : M → ℝ} (hρ_sm : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hρ_norm : ∀ x : M, ‖mgradient I ρ x‖ = 1)
    {f : ℝ → ℝ} (hf_sm : ContDiff ℝ ∞ f) (hf_pos : ∀ r : ℝ, 0 < f r)
    (hρ_cov : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M) (mgradient I ρ) x v =
        (deriv f (ρ x) / f (ρ x)) • (v - inner ℝ v (mgradient I ρ x) • mgradient I ρ x)) :
    IsCompleteVectorField (fun x : M ↦ -mgradient I ρ x) := by
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using (inferInstance : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
  let X : (x : M) → TangentSpace I x := fun x ↦ -mgradient I ρ x
  have hX_sm : CMDiff ∞ (T% X) := contMDiff_neg_mgradient (n := ∞) (by simpa using hρ_sm)
  have hX_norm : ∀ x : M, ‖X x‖ = 1 := fun x ↦ by simp only [X, norm_neg, hρ_norm x]
  have hX_cov : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M) X x v =
        -(deriv f (ρ x) / f (ρ x)) • (v - inner ℝ v (X x) • X x) := fun x v ↦ by
    have hneg := ((leviCivitaConnection I M).isCovariantDerivativeOn (s := univ)).neg
      ((contMDiff_mgradient (n := ∞) (by simpa using hρ_sm)).mdifferentiable (by simp) x)
      (mem_univ x)
    change (leviCivitaConnection I M) X x =
      -((leviCivitaConnection I M) (mgradient I ρ) x) at hneg
    rw [hneg, neg_apply, hρ_cov x v]; dsimp only [X]
    simp only [inner_neg_right, neg_smul, smul_neg, neg_neg]
  refine isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦ ?_
  let γ : ℝ → M := maximalGeodesic I M x (X x)
  have hgeo := isGeodesicCurve_maximalGeodesic hcomp x (X x)
  have hγ_sm := hgeo.contMDiff_infty
  have hγ_diff : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r := fun r ↦
    (hγ_sm.mdifferentiable (by simp)) r
  have hγ0 : γ 0 = x := maximalGeodesic_zero x (X x)
  have hvel0 : curveVelocity I γ 0 = X (γ 0) := by
    rw [curveVelocity_maximalGeodesic_zero x (X x), hγ0]
  have hvel_norm : ∀ r : ℝ, ‖curveVelocity I γ r‖ = 1 := fun r ↦ by
    rw [hgeo.norm_curveVelocity_eq r 0, hvel0, hX_norm]
  let W : ∀ r : ℝ, TangentSpace I (γ r) := fun r ↦ X (γ r) - curveVelocity I γ r
  have hW_norm_sq : ∀ r : ℝ, ‖W r‖ ^ 2 = 2 * (1 - inner ℝ (curveVelocity I γ r) (X (γ r))) :=
    fun r ↦ by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [W]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hX_norm, hvel_norm, real_inner_comm (X (γ r))]
      ring
  let q : ℝ → ℝ := fun r ↦
    (deriv f (ρ (γ r)) / f (ρ (γ r))) * (1 + inner ℝ (curveVelocity I γ r) (X (γ r)))
  have hX_coord : ∀ r : ℝ,
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun s ↦ X (γ s)) (γ r)) r :=
    fun r ↦ differentiableAt_sectionCoord γ (fun s ↦ X (γ s))
      (((hX_sm.mdifferentiable (by simp)) (γ r)).comp r (hγ_diff r))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
  have hv_coord : ∀ r : ℝ,
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ r)) r := fun r ↦
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
      (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ r)
  have hW_coord : ∀ r : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ r)) r := fun r ↦ by
    dsimp only [W]; rw [sectionCoord_fun_sub]; exact (hX_coord r).sub (hv_coord r)
  have hW_deriv : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ ‖W s‖ ^ 2) (q r * ‖W r‖ ^ 2) r := fun r ↦ by
    have hd :=
      (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
        (hγ_diff r) (hW_coord r) (hW_coord r)
    have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) r = 0 := by
      rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hgeo).2 r
    have hDW : alongCurve (leviCivitaConnection I M) γ W r =
        -(deriv f (ρ (γ r)) / f (ρ (γ r))) •
          (curveVelocity I γ r - inner ℝ (curveVelocity I γ r) (X (γ r)) • X (γ r)) := by
      dsimp only [W]
      rw [alongCurve_sub (leviCivitaConnection I M) γ _ _ (hX_coord r) (hv_coord r),
        alongCurve_pullback (leviCivitaConnection I M) γ X
          (hasMFDerivAt_curveVelocity (hγ_diff r)) ((hX_sm.mdifferentiable (by simp)) (γ r)),
        hacc, sub_zero, hX_cov]
    have h_inner : inner ℝ (alongCurve (leviCivitaConnection I M) γ W r) (W r) =
        (1 / 2) * q r * ‖W r‖ ^ 2 := by
      rw [hDW]; dsimp only [W, q]
      rw [real_inner_smul_left, inner_sub_right, inner_sub_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hX_norm, hvel_norm, hW_norm_sq]
      simp only [real_inner_comm (X (γ r))]; ring
    rw [show (fun s : ℝ ↦ ‖W s‖ ^ 2) = fun s : ℝ ↦ inner ℝ (W s) (W s) from
      funext fun s ↦ (real_inner_self_eq_norm_sq _).symm]
    convert hd using 1
    linarith [h_inner, real_inner_comm (W r) (alongCurve (leviCivitaConnection I M) γ W r)]
  have hq_cont : Continuous q := by
    have h1 : Continuous (fun r : ℝ ↦ deriv f (ρ (γ r)) / f (ρ (γ r))) :=
      (((contDiff_succ_iff_deriv (n := 1)).mp (hf_sm.of_le (by simp))).2.2.continuous.comp
        (hρ_sm.continuous.comp hγ_sm.continuous)).div
        (hf_sm.continuous.comp (hρ_sm.continuous.comp hγ_sm.continuous))
        (fun r ↦ (hf_pos _).ne')
    have h2 : Continuous (fun r : ℝ ↦ inner ℝ (curveVelocity I γ r) (X (γ r))) := by
      rw [show (fun r : ℝ ↦ inner ℝ (curveVelocity I γ r) (X (γ r))) =
        fun r : ℝ ↦ ‖W r‖ ^ 2 / (-2) + 1 from funext fun r ↦ by rw [hW_norm_sq]; ring]
      exact ((Differentiable.continuous fun r ↦ (hW_deriv r).differentiableAt).div_const (-2)).add
        continuous_const
    exact h1.mul (continuous_const.add h2)
  have hW_zero : ∀ T : ℝ, W T = 0 := fun T ↦ by
    set R : ℝ := |T| + 1
    have hR : 0 < R := by linarith [abs_nonneg T]
    obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : -R ≤ R)) hq_cont.abs.continuousOn
    set K : ℝ := |q t_max|
    have hW0 : ‖W 0‖ ^ 2 = 0 := by simp [W, hvel0]
    have hside : ∀ (s : ℝ) (a b : ℝ), s ^ 2 = 1 → a ≤ 0 → 0 ≤ b →
        (∀ r ∈ Icc a b, s * q r ≤ K) → ∀ t ∈ Icc a b,
        0 ≤ s * t → ‖W t‖ ^ 2 = 0 := fun s a b hs2 ha0 h0b hq_bd t ht hst ↦ by
      let g : ℝ → ℝ := fun r ↦ (-s * Real.exp (-K * (s * r))) * ‖W r‖ ^ 2
      have hg_diff : ∀ r : ℝ, DifferentiableAt ℝ g r := fun r ↦
        ((((Real.differentiable_exp.comp (differentiable_const (-K) |>.mul
          (differentiable_const s |>.mul differentiable_id))).const_mul (-s))) r).mul
          (hW_deriv r).differentiableAt
      have hg_der : ∀ r ∈ Icc a b, 0 ≤ deriv g r := fun r hr ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ -K * (s * u)) (-K * s) r := by
          simpa [mul_one] using ((hasDerivAt_id r).const_mul s).const_mul (-K)
        have hprod : deriv g r =
            (-s * (Real.exp (-K * (s * r)) * (-K * s))) * ‖W r‖ ^ 2 +
              (-s * Real.exp (-K * (s * r))) * (q r * ‖W r‖ ^ 2) :=
          ((((Real.hasDerivAt_exp (-K * (s * r))).comp r hlin).const_mul (-s)).mul
            (hW_deriv r)).deriv
        rw [hprod]
        have hqr := hq_bd r hr
        have hfac : 0 ≤ Real.exp (-K * (s * r)) * (K - s * q r) * ‖W r‖ ^ 2 :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hqr)) (sq_nonneg _)
        linear_combination hfac - Real.exp (-K * (s * r)) * K * ‖W r‖ ^ 2 * hs2
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (fun r _ ↦ (hg_diff r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hg_diff r).differentiableWithinAt) (fun r hr ↦ hg_der r (interior_subset hr))
      have hexp_le : Real.exp (-K * (s * t)) * ‖W t‖ ^ 2 ≤ 0 := by
        rcases lt_trichotomy s 0 with hlt | rfl | hgt
        · have ht0 : t ≤ 0 := by nlinarith
          have hge := hmono ht ⟨ha0, h0b⟩ ht0
          dsimp only [g] at hge; rw [hW0, mul_zero] at hge
          nlinarith
        · exfalso; norm_num at hs2
        · have h0t : 0 ≤ t := by nlinarith
          have hge := hmono ⟨ha0, h0b⟩ ht h0t
          dsimp only [g] at hge; rw [hW0, mul_zero] at hge
          nlinarith
      exact (mul_eq_zero.mp (le_antisymm hexp_le
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))).resolve_left (Real.exp_ne_zero _)
    have hsq0 : ‖W T‖ ^ 2 = 0 := by
      rcases le_total 0 T with hT | hT
      · exact hside 1 0 R (by norm_num) le_rfl hR.le (fun r hr ↦ by
          simpa using (le_abs_self _).trans (ht_max ⟨by linarith [hr.1], hr.2⟩))
          T ⟨hT, by linarith [le_abs_self T]⟩ (by linarith)
      · exact hside (-1) (-R) 0 (by norm_num) (by linarith) le_rfl (fun r hr ↦ by
          simpa using (neg_le_abs _).trans (ht_max ⟨hr.1, by linarith [hr.2]⟩))
          T ⟨by linarith [neg_abs_le T], hT⟩ (by linarith)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact ⟨γ, hγ0, fun r ↦ by
    have hw : curveVelocity I γ r = X (γ r) := (sub_eq_zero.mp (hW_zero r)).symm
    have hmf := hasMFDerivAt_curveVelocity (hγ_diff r)
    rwa [hw] at hmf⟩

private theorem warpedProd_flow_inner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
    [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y)]
    {ρ : M → ℝ} (hρ_sm : ContMDiff I 𝓘(ℝ) ∞ ρ)
    {f : ℝ → ℝ} (hf_sm : ContDiff ℝ ∞ f) (hf_pos : ∀ r : ℝ, 0 < f r) (hf0 : f 0 = 1)
    (hρ_cov : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M) (mgradient I ρ) x v =
        (deriv f (ρ x) / f (ρ x)) • (v - inner ℝ v (mgradient I ρ x) • mgradient I ρ x))
    {X : (x : M) → TangentSpace I x} (hX_sm : CMDiff ∞ (T% X))
    (hX_c1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hX_comp : IsCompleteVectorField X)
    (hψ_ρ : ∀ (t : ℝ) (x : M), ρ ((globalFlow X hX_c1 hX_comp) t x) = ρ x - t)
    {ι : N → M}
    (hinner_N : ∀ (y : N) (w₁ w₂ : TangentSpace (𝓡 m) y),
      inner ℝ w₁ w₂ = inner ℝ (mfderiv (𝓡 m) I ι y w₁) (mfderiv (𝓡 m) I ι y w₂))
    (hρ_ι : ∀ y : N, ρ (ι y) = 0)
    (horth : ∀ (t : ℝ) (y : N) (w : TangentSpace (𝓡 m) y),
      inner ℝ (mgradient I ρ ((globalFlow X hX_c1 hX_comp) (-t) (ι y)))
        (mfderiv I I ((globalFlow X hX_c1 hX_comp) (-t)) (ι y) (mfderiv (𝓡 m) I ι y w)) = 0)
    (hint_neg : ∀ (p : M) (r : ℝ), HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun s : ℝ ↦ (globalFlow X hX_c1 hX_comp) (-s) p) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mgradient I ρ ((globalFlow X hX_c1 hX_comp) (-r) p))))
    (t : ℝ) (y : N) (w₁ w₂ : TangentSpace (𝓡 m) y) :
    inner ℝ (mfderiv I I ((globalFlow X hX_c1 hX_comp) (-t)) (ι y) (mfderiv (𝓡 m) I ι y w₁))
      (mfderiv I I ((globalFlow X hX_c1 hX_comp) (-t)) (ι y) (mfderiv (𝓡 m) I ι y w₂)) =
    f t ^ 2 * inner ℝ w₁ w₂ := by
  let ψ : Flow ℝ M := globalFlow X hX_c1 hX_comp
  let Y : (x : M) → TangentSpace I x := mgradient I ρ
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hY_sm : CMDiff ∞ (T% Y) := contMDiff_mgradient (n := ∞) (by simpa using hρ_sm)
  have hflow_norm : ∀ w : TangentSpace (𝓡 m) y,
      ‖mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w)‖ = f t * ‖w‖ := fun w ↦ by
    obtain ⟨s, hs, c, hgeo⟩ := exists_geodesicCurveOnFrom (ι y) (mfderiv (𝓡 m) I ι y w)
    have hc0 := hgeo.base_eq
    have hc := hgeo.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs
    have hvel : curveVelocity I c 0 = mfderiv (𝓡 m) I ι y w := by
      simpa only [curveVelocityWithin_univ] using curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (hgeo.hasMFDerivAt_zero hs).hasMFDerivWithinAt uniqueDiffWithinAt_univ
    let F : ℝ → ℝ → M := fun q r ↦ ψ (-r) (c q)
    let V : ∀ r : ℝ, TangentSpace I (F 0 r) := fun r ↦ variationField I F r
    have hψ_diff : ∀ r : ℝ, MDifferentiableAt I I (ψ (-r)) (c 0) := fun r ↦
      (contMDiff_globalFlow_apply (n := 2) hX_comp (by norm_num)
        (hX_sm.of_le (by simp)) (-r)).mdifferentiable (by norm_num) (c 0)
    have hV_map : ∀ r : ℝ, V r = mfderiv I I (ψ (-r)) (c 0) (curveVelocity I c 0) := fun r ↦ by
      dsimp only [V]; rw [variationField_apply]; change curveVelocity I (ψ (-r) ∘ c) 0 = _
      simpa only [curveVelocityWithin_univ] using curveVelocityWithin_map (hψ_diff r)
        uniqueDiffWithinAt_univ (hc.mdifferentiableAt (by norm_num)).mdifferentiableWithinAt
    have hV_orth : ∀ r : ℝ, inner ℝ (V r) (Y (F 0 r)) = 0 := fun r ↦ by
      have hbr : ∀ (z : M) (_ : z = ψ (-r) (ι y)) (u₁ : TangentSpace I z),
          u₁ ≍ mfderiv I I (ψ (-r)) (ι y) (mfderiv (𝓡 m) I ι y w) →
          inner ℝ u₁ (Y z) = 0 := by rintro _ rfl _ rfl; rw [real_inner_comm]; exact horth r y w
      refine hbr (F 0 r) (by dsimp only [F]; rw [hc0]) (V r) ?_
      rw [hV_map r]
      have hbr2 : ∀ (x : M) (_ : x = ι y) (u : TangentSpace I x), u ≍ mfderiv (𝓡 m) I ι y w →
          mfderiv I I (ψ (-r)) x u ≍ mfderiv I I (ψ (-r)) (ι y) (mfderiv (𝓡 m) I ι y w) := by
        rintro _ rfl _ rfl; rfl
      exact hbr2 (c 0) hc0 (curveVelocity I c 0) (heq_of_eq hvel)
    have hV_deriv : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ inner ℝ (V u) (V u))
        (2 * (deriv f r / f r) * inner ℝ (V r) (V r)) r := fun r ↦ by
      have hF_sm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, r) := by
        have hflow : ContMDiff (𝓘(ℝ, ℝ).prod I) I 2 (fun p : ℝ × M ↦ ψ p.1 p.2) :=
          contMDiff_globalFlow_uncurry (n := 2) hX_comp (by norm_num) (hX_sm.of_le (by simp))
        have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 2 (fun z : ℝ × ℝ ↦ -z.2) (0, r) :=
          (contDiff_snd.neg.contDiffAt : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ -z.2) (0, r)).contMDiffAt
        have hfst : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 2 (Prod.fst : ℝ × ℝ → ℝ) (0, r) :=
          (contDiff_fst.contDiffAt : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) (0, r)).contMDiffAt
        exact (hflow.contMDiffAt (x := (-r, c 0))).comp (0, r) (hsnd.prodMk (hc.comp (0, r) hfst))
      have hp := (isMetricCompatible_leviCivitaConnection (I := I)
        (M := M)).hasDerivAt_inner_curveVelocity_self_of_integralCurve
        ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
        hF_sm ((hY_sm.mdifferentiable (by simp)) (F 0 r))
        (Eventually.of_forall fun q ↦ by
          simpa only [curveVelocityWithin_univ] using curveVelocityWithin_eq_of_hasMFDerivWithinAt
            (hint_neg (c q) r).hasMFDerivWithinAt uniqueDiffWithinAt_univ)
      have hρF : ρ (F 0 r) = r := by
        change ρ (ψ (-r) (c 0)) = r; rw [hc0, hψ_ρ, hρ_ι y, zero_sub, neg_neg]
      have hV_def : (fun u : ℝ ↦ inner ℝ (V u) (V u)) =
          fun s : ℝ ↦ inner ℝ (curveVelocity I (fun q ↦ F q s) 0)
            (curveVelocity I (fun q ↦ F q s) 0) :=
        funext fun s ↦ by simp only [V, variationField_apply]
      rw [← hV_def, show curveVelocity I (fun q ↦ F q r) 0 = V r from
        (variationField_apply F r).symm] at hp
      rw [hρ_cov (F 0 r) (V r), hρF, hV_orth r, zero_smul, sub_zero, real_inner_smul_left] at hp
      convert hp using 1; ring
    have hquot_const : inner ℝ (V t) (V t) / f t ^ 2 = inner ℝ (V 0) (V 0) / f 0 ^ 2 := by
      refine is_const_of_deriv_eq_zero (fun r ↦ ((hV_deriv r).differentiableAt).div
        ((hf_sm.differentiable (by simp) r).pow 2) (pow_ne_zero 2 (hf_pos r).ne'))
        (fun r ↦ ?_) t 0
      have hp := ((hf_sm.differentiable (by simp) r).hasDerivAt).pow 2
      have hd := ((hV_deriv r).div hp (pow_ne_zero 2 (hf_pos r).ne')).deriv
      rw [hd]; simp only [Pi.pow_apply]
      have hfr : f r ≠ 0 := (hf_pos r).ne'; field_simp [hfr]; ring
    have hV0 : inner ℝ (V 0) (V 0) = inner ℝ w w := by
      have hv0 : V 0 = curveVelocity I c 0 := by
        dsimp only [V]; rw [variationField_apply]
        have hFc : (fun q ↦ F q 0) = c := funext fun q ↦ by
          dsimp only [F]; simp [Flow.map_zero_apply]
        rw [hFc]
      have hbr : ∀ (z : M) (_ : z = ι y) (u : TangentSpace I z),
          u ≍ mfderiv (𝓡 m) I ι y w → inner ℝ u u = inner ℝ w w := by
        rintro _ rfl _ rfl; exact (hinner_N y w w).symm
      exact hbr (F 0 0) (by dsimp only [F]; simp [hc0]) (V 0) (heq_of_eq (hv0.trans hvel))
    have hnorm_Vt : ‖V t‖ = ‖mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w)‖ := by
      have hVt : V t ≍ mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w) := by
        rw [hV_map t]
        have hbr2 : ∀ (x : M) (_ : x = ι y) (u : TangentSpace I x), u ≍ mfderiv (𝓡 m) I ι y w →
            mfderiv I I (ψ (-t)) x u ≍ mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w) := by
          rintro _ rfl _ rfl; rfl
        exact hbr2 (c 0) hc0 (curveVelocity I c 0) (heq_of_eq hvel)
      have hbr : ∀ (z : M) (_ : z = ψ (-t) (ι y)) (u₁ : TangentSpace I z),
          u₁ ≍ mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w) →
          ‖u₁‖ = ‖mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w)‖ := by
        rintro _ rfl _ rfl; rfl
      exact hbr (F 0 t) (by dsimp only [F]; rw [hc0]) (V t) hVt
    rw [← hnorm_Vt, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    have hsq : inner ℝ (V t) (V t) = (f t * Real.sqrt (inner ℝ w w)) ^ 2 := by
      rw [hf0, one_pow, div_one, hV0] at hquot_const
      have hmul := congrArg (fun r : ℝ ↦ r * f t ^ 2) hquot_const
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 (hf_pos t).ne')] at hmul
      rw [hmul, mul_pow, Real.sq_sqrt real_inner_self_nonneg]; ring
    rw [hsq, Real.sqrt_sq (mul_nonneg (hf_pos t).le (Real.sqrt_nonneg _))]
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  have h1 := hflow_norm (w₁ + w₂)
  rw [map_add, map_add] at h1
  rw [h1, hflow_norm w₁, hflow_norm w₂]; ring

/-- **Warped-product splitting along a unit-speed gradient field**: if a smooth function
`ρ : M → ℝ` on a complete, connected, Hausdorff, boundaryless smooth `(m + 1)`-manifold
satisfies `‖∇ρ‖ = 1` and `∇_v(∇ρ) = (f'(ρ) / f(ρ)) (v - ⟪v, ∇ρ⟫ ∇ρ)` with `f > 0` and
`f(0) = 1`, then `(M, g)` is globally smoothly isometric to the warped product `ℝ ×_f N`
over a complete, connected, smooth `m`-manifold `N`, with `ρ(Φ(t, y)) = t`. -/
theorem warpedProd_splitting_of_unit_gradient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (hdim : Module.finrank ℝ E = m + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {ρ : M → ℝ} (hρ_sm : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hρ_norm : ∀ x : M, ‖mgradient I ρ x‖ = 1)
    {f : ℝ → ℝ} (hf_sm : ContDiff ℝ ∞ f) (hf_pos : ∀ r : ℝ, 0 < f r) (hf0 : f 0 = 1)
    (hρ_cov : ∀ (x : M) (v : TangentSpace I x),
      (leviCivitaConnection I M) (mgradient I ρ) x v =
        (deriv f (ρ x) / f (ρ x)) • (v - inner ℝ v (mgradient I ρ x) • mgradient I ρ x)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 m) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 m) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
        (fun y : N ↦ TangentSpace (𝓡 m) y))
      (g_warp : ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (ℝ × EuclideanSpace ℝ (Fin m))
        (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p)),
      (∀ p v w, g_warp.inner p v w =
        inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
          f p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2) ∧
      (let _ : RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
         ⟨g_warp.toRiemannianMetric⟩
       ∃ (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 m)) I (ℝ × N) M),
         (∀ y : N, IsGeodesicallyCompleteAt (𝓡 m) N y) ∧
         ∀ (t : ℝ) (y : N), ρ (Φ (t, y)) = t) := by
  classical
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using (inferInstance : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
  let Y : (x : M) → TangentSpace I x := mgradient I ρ
  have hY_sm : CMDiff ∞ (T% Y) := contMDiff_mgradient (n := ∞) (by simpa using hρ_sm)
  let X : (x : M) → TangentSpace I x := fun x ↦ -Y x
  have hX_sm : CMDiff ∞ (T% X) := contMDiff_neg_mgradient (n := ∞) (by simpa using hρ_sm)
  have hX_c1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
    hX_sm.of_le (by simp)
  have hX_dρ : ∀ x : M, mvfderiv I ρ x (X x) = -1 := fun x ↦ by
    rw [← inner_mgradient (I := I) (f := ρ) (X x)]
    simp only [X, Y, inner_neg_right, real_inner_self_eq_norm_sq, hρ_norm x, one_pow]
  have hX_comp : IsCompleteVectorField X :=
    isCompleteVectorField_of_unit_warped_gradient hcomp hρ_sm hρ_norm hf_sm hf_pos hρ_cov
  let ψ : Flow ℝ M := globalFlow X hX_c1 hX_comp
  have hψ_ρ : ∀ (t : ℝ) (x : M), ρ (ψ t x) = ρ x - t := by
    have hnn : ∀ (t : ℝ), 0 ≤ t → ∀ x : M, ρ (ψ t x) = ρ x - t := fun t ht x ↦
      apply_globalFlow_eq_sub hX_c1 hX_comp hρ_sm.continuous isOpen_univ
        (fun y _ ↦ hX_dρ y) (fun _ _ _ ↦ mem_univ _) ht (le_refl _) (le_refl _)
    intro t x; rcases le_total 0 t with ht | ht
    · exact hnn t ht x
    · have h1 := hnn (-t) (neg_nonneg.mpr ht) (ψ t x)
      rw [← ψ.map_add, neg_add_cancel, Flow.map_zero_apply] at h1; linarith
  have hreg : IsRegularValue I 𝓘(ℝ) ρ 0 := by
    rw [isRegularValue_iff]; intro x _; rw [isRegularPoint_iff_mvfderiv_ne_zero]; intro h0
    have h1 := hX_dρ x; rw [h0, zero_apply] at h1; norm_num at h1
  obtain ⟨N, _, _, hT2N, hManN, _, _, ι, e0, hι_val, hι_sm, hι_range, hinner_N, hlift⟩ :=
    exists_zeroLevelSlice_structure hdim hρ_sm hreg
  have hι_e0 : ∀ p : {x : M // ρ x = 0}, ι (e0 p) = p.1 := fun p ↦ by
    rw [hι_val, Equiv.symm_apply_apply]
  have hρ_ι : ∀ y : N, ρ (ι y) = 0 := fun y ↦ by rw [hι_val]; exact (e0.symm y).2
  have hι_inj_val : ∀ {y₁ y₂ : N}, ι y₁ = ι y₂ → y₁ = y₂ := fun h ↦
    e0.symm.injective (Subtype.ext (by rwa [← hι_val, ← hι_val]))
  let proj : M → N := fun x ↦ e0 ⟨ψ (ρ x) x, by rw [hψ_ρ, sub_self]⟩
  have hproj_sm : ContMDiff I (𝓡 m) ∞ proj := hlift proj <| by
    rw [show ι ∘ proj = fun x ↦ ψ (ρ x) x from funext fun x ↦ hι_e0 _]
    exact (contMDiff_globalFlow_uncurry (n := (⊤ : ℕ∞)) hX_comp le_top hX_sm).comp
      (hρ_sm.prodMk contMDiff_id)
  have hConnN : ConnectedSpace N := by
    have hsurj : Function.Surjective proj := fun y ↦ ⟨ι y, hι_inj_val <| by
      rw [hι_e0]; change ψ (ρ (ι y)) (ι y) = ι y; rw [hρ_ι y, Flow.map_zero_apply]⟩
    exact { toPreconnectedSpace := ⟨by
              rw [← hsurj.range_eq, ← image_univ]
              exact isPreconnected_univ.image proj hproj_sm.continuous.continuousOn⟩
            toNonempty := ⟨proj (Classical.arbitrary M)⟩ }
  let Φ_toFun : ℝ × N → M := fun p ↦ ψ (-p.1) (ι p.2)
  have hΦ_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) I ∞ Φ_toFun :=
    (contMDiff_globalFlow_uncurry (n := (⊤ : ℕ∞)) hX_comp le_top hX_sm).comp
      ((contMDiff_fst.neg).prodMk (hι_sm.comp contMDiff_snd))
  have hint_neg : ∀ (p : M) (r : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ ψ (-s) p) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (ψ (-r) p))) :=
    fun p r ↦ by
      have hc := (isMIntegralCurve_globalFlow hX_c1 hX_comp p (-r)).comp r
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) r).neg
      refine hc.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      change (-1 : ℝ) • X (ψ (-r) p) = (1 : ℝ) • Y (ψ (-r) p)
      simp [X, Y]
  have hΦ_d_fst : ∀ (t : ℝ) (y : N) (s : TangentSpace 𝓘(ℝ, ℝ) t),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I Φ_toFun (t, y)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) (t, y)).symm (s, 0)) =
        (NormedSpace.fromTangentSpace t s) • Y (ψ (-t) (ι y)) := fun t y s ↦ by
    rw [mfderiv_prod_fst_slice hΦ_sm t y s, (hint_neg (ι y) t).mfderiv]; rfl
  have hΦ_d_snd : ∀ (t : ℝ) (y : N) (w : TangentSpace (𝓡 m) y),
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I Φ_toFun (t, y)
          ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) (t, y)).symm (0, w)) =
        mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w) := fun t y w ↦ by
    rw [mfderiv_prod_snd_slice hΦ_sm t y w]
    exact mfderiv_comp_apply y ((contMDiff_globalFlow_apply (n := (⊤ : ℕ∞)) hX_comp le_top
      hX_sm (-t)).mdifferentiable (by simp) (ι y)) (hι_sm.mdifferentiable (by simp) y) w
  have horth : ∀ (t : ℝ) (y : N) (w : TangentSpace (𝓡 m) y),
      inner ℝ (Y (ψ (-t) (ι y))) (mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w)) = 0 :=
    fun t y w ↦ by
      rw [inner_mgradient (I := I) (f := ρ)]
      have hψt_diff := (contMDiff_globalFlow_apply (n := (⊤ : ℕ∞)) hX_comp le_top
        hX_sm (-t)).mdifferentiable (by simp) (ι y)
      have hconst_add : ∀ u : TangentSpace I (ι y),
          mfderiv I 𝓘(ℝ) (ρ ∘ ψ (-t)) (ι y) u = mfderiv I 𝓘(ℝ) ρ (ι y) u := fun u ↦ by
        have hcomp_eq : (ρ ∘ ψ (-t)) = ρ + fun _ : M ↦ t := funext fun z ↦ by
          change ρ (ψ (-t) z) = ρ z + t; rw [hψ_ρ, sub_neg_eq_add]
        have hm := congrArg (fun L ↦ L u) (mvfderiv_add
          ((hρ_sm.mdifferentiable (by simp)) (ι y))
          (mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := t) (x := ι y)))
        rw [add_apply, mvfderiv_const, zero_apply, add_zero] at hm
        rw [hcomp_eq]; exact hm
      change mfderiv I 𝓘(ℝ) ρ (ψ (-t) (ι y))
        (mfderiv I I (ψ (-t)) (ι y) (mfderiv (𝓡 m) I ι y w)) = 0
      rw [← mfderiv_comp_apply (ι y) ((hρ_sm.mdifferentiable (by simp)) (ψ (-t) (ι y))) hψt_diff,
        hconst_add]
      change mfderiv I 𝓘(ℝ) ρ (ι y) (mfderiv (𝓡 m) I ι y w) =
        (0 : TangentSpace 𝓘(ℝ, ℝ) (ρ (ι y)))
      exact LinearMap.mem_ker.mp (by rw [← hι_range y]; exact ⟨w, rfl⟩)
  have hflow_inner := warpedProd_flow_inner hρ_sm hf_sm hf_pos hf0 hρ_cov hX_sm hX_c1 hX_comp
    hψ_ρ hinner_N hρ_ι horth hint_neg
  let gN_sm := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓡 m) (n := ∞)
    (F := EuclideanSpace ℝ (Fin m)) (V := fun y : N ↦ TangentSpace (𝓡 m) y)
  let g_warp := ((riemannianMetricVectorSpace ℝ).ofLE le_top).warpedProdTangentSpace
    f (contMDiff_iff_contDiff.mpr hf_sm) (fun r ↦ (hf_pos r).ne') gN_sm
  let instRB : RiemannianBundle (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    ⟨g_warp.toRiemannianMetric⟩
  have instContRB : IsContMDiffRiemannianBundle (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (ℝ × EuclideanSpace ℝ (Fin m)) (fun p : ℝ × N ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) p) :=
    Bundle.instIsContMDiffRiemannianBundle g_warp
  have _ := instContRB
  have hg_warp_inner : ∀ p v w, g_warp.inner p v w =
      inner ℝ (tangentSpaceProdEquiv p v).1 (tangentSpaceProdEquiv p w).1 +
        f p.1 ^ 2 * inner ℝ (tangentSpaceProdEquiv p v).2 (tangentSpaceProdEquiv p w).2 :=
    fun p v w ↦ by
      rw [ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
        ContMDiffRiemannianMetric.ofLE_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl
  let Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 m)) I (ℝ × N) M :=
    { toFun := Φ_toFun
      invFun := fun x ↦ (ρ x, proj x)
      left_inv := fun ⟨t, y⟩ ↦ Prod.ext
        (by change ρ (ψ (-t) (ι y)) = t; rw [hψ_ρ, hρ_ι y, zero_sub, neg_neg])
        (hι_inj_val <| by
          change ι (proj (ψ (-t) (ι y))) = ι y; rw [hι_e0]
          change ψ (ρ (ψ (-t) (ι y))) (ψ (-t) (ι y)) = ι y
          rw [hψ_ρ, hρ_ι y, zero_sub, neg_neg, ← ψ.map_add, add_neg_cancel, Flow.map_zero_apply])
      right_inv := fun x ↦ by
        change ψ (-ρ x) (ι (proj x)) = x; rw [hι_e0]
        change ψ (-ρ x) (ψ (ρ x) x) = x; rw [← ψ.map_add, neg_add_cancel, Flow.map_zero_apply]
      contMDiff_toFun := hΦ_sm
      contMDiff_invFun := hρ_sm.prodMk hproj_sm
      inner_mfderiv' := fun ⟨t, y⟩ v₁ v₂ ↦ by
        set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 m) (t, y)
        have hv₁ : v₁ = e.symm ((e v₁).1, 0) + e.symm (0, (e v₁).2) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add,
            ContinuousLinearEquiv.symm_apply_apply]
        have hv₂ : v₂ = e.symm ((e v₂).1, 0) + e.symm (0, (e v₂).2) := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add,
            ContinuousLinearEquiv.symm_apply_apply]
        change inner ℝ (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I Φ_toFun (t, y) v₁)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I Φ_toFun (t, y) v₂) =
          (let _ : RiemannianBundle _ := instRB; inner ℝ v₁ v₂)
        rw [ContMDiffRiemannianMetric.inner_riemannianBundle g_warp, hg_warp_inner]
        conv_lhs =>
          rw [hv₁, hv₂, map_add, map_add, hΦ_d_fst, hΦ_d_snd, hΦ_d_fst, hΦ_d_snd,
            inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖Y (ψ (-t) (ι y))‖ = 1 from
              hρ_norm _, one_pow, mul_one,
            real_inner_smul_left, horth t y, mul_zero, real_inner_smul_right,
            real_inner_comm (Y (ψ (-t) (ι y))), horth t y, mul_zero, hflow_inner t y,
            add_zero, zero_add]
        simp only [inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial]
        congr 1; exact mul_comm _ _ }
  have hcomp_N := isGeodesicallyCompleteAt_warpedProd_snd hf_pos ⟨hg_warp_inner⟩
    (Φ.forall_isGeodesicallyCompleteAt_iff.mpr hcomp)
  refine ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance, inferInstance,
    g_warp, hg_warp_inner, Φ, hcomp_N, fun t y ↦ ?_⟩
  have hΦ_eq : Φ (t, y) = ψ (-t) (ι y) := rfl
  rw [hΦ_eq, hψ_ρ, hρ_ι y, zero_sub, neg_neg]

end WarpedProductSplitting

end Manifold

end
