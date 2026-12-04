/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HessianSplitting
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Proper

/-!
# Tashiro's Hessian Rigidity and Splitting Theorems

Formalizes Tashiro's (1965) classification of complete Riemannian manifolds admitting a non-constant
smooth function $\varphi : M \to \mathbb{R}$ whose covariant Hessian is proportional to the metric,
$\mathrm{Hess}\,\varphi = c\,g$, proved under standard Lean axioms:

1. **Gradient-norm conservation law**: on a preconnected $C^2$ Riemannian manifold $(M, g)$,
   $\mathrm{Hess}\,\varphi = c\,g$ implies $\nabla_v (\nabla\varphi) = c\,v$ and makes
   $x \mapsto \|\nabla\varphi(x)\|^2 - 2 c\,\varphi(x)$ constant on $M$
   (`Manifold.norm_sq_mgradient_sub_two_mul_const_of_hessian_eq`).
2. **Closed-manifold obstruction**: on a compact connected boundaryless $C^2$ Riemannian manifold
   $(M, g)$ of dimension $\ge 1$, any $C^2$ solution to $\mathrm{Hess}\,\varphi = c\,g$ is
   constant with $c = 0$ (`Manifold.eq_const_of_hessian_eq_smul_of_compactSpace`).
3. **Einstein splitting when $c = 0$**: on a complete connected boundaryless smooth
   $(n + 1)$-manifold $(M, g)$, a non-constant smooth function with
   $\mathrm{Hess}\,\varphi \equiv 0$ splits $(M, g)$ isometrically as $\mathbb{R} \times N$; if
   $(M, g)$ is Einstein, the Einstein constant vanishes and $(N, g_N)$ is Ricci-flat
   (`Manifold.isometric_splitting_of_hessian_eq_zero_of_einstein`).
4. **Tashiro's Euclidean rigidity when $c \neq 0$**: on a complete connected boundaryless smooth
   Riemannian manifold $(M, g)$, a non-constant smooth function with $\mathrm{Hess}\,\varphi = c\,g$
   ($c \neq 0$) normalizes to $\psi = c^{-1}\varphi + C_0/(2 c^2)$ satisfying
   $\mathrm{Hess}\,\psi = g$ and $\|\nabla\psi\|^2 = 2\psi$. Following a geodesic from any point
   in the direction $-\nabla\psi$ reaches a unique zero $o \in M$ of $\psi$; along every radial
   geodesic from $o$, $\nabla\psi(\exp_o(t v)) = t\,\gamma'(t)$ lies in the kernel of the Riemann
   curvature tensor, so every radial Jacobi field satisfies $D_t^2 J = 0$. Hence
   $\exp_o : T_o M \to M$ is a proper local Riemannian isometry with singleton fiber $\{0\}$ over
   $o$, yielding a global smooth Riemannian isometry $T_o M \xrightarrow{\sim} M$ and
   $\mathbb{R}^n \xrightarrow{\sim} M$
   (`Manifold.exists_euclidean_isometry_of_hessian_eq_smul`,
   `Manifold.exists_riemannianIsometry_euclideanSpace_of_hessian_eq_smul`).
5. **Combined dichotomy and Euclidean witness**: `Manifold.tashiro_hessian_rigidity` and
   `Manifold.hessian_half_norm_sq_euclideanSpace` on $\mathbb{R}^2$.

## Main declarations

- `Manifold.norm_sq_mgradient_sub_two_mul_const_of_hessian_eq`: constancy of
  `‖mgradient I φ x‖ ^ 2 - 2 * c * φ x` when `hessian I φ = c • g`.
- `Manifold.eq_const_of_hessian_eq_smul_of_compactSpace`: constancy of `φ` and `c = 0` on
  compact connected boundaryless manifolds of dimension `≥ 1`.
- `Manifold.isometric_splitting_of_hessian_eq_zero_of_einstein`: product splitting
  `ℝ × N ≃ᵢ M` with vanishing Einstein constant and Ricci-flat transverse factor `N`.
- `Manifold.exists_euclidean_isometry_of_hessian_eq_smul`,
  `Manifold.exists_riemannianIsometry_euclideanSpace_of_hessian_eq_smul`: global Euclidean
  rigidity via `riemannianExp I M o` when `c ≠ 0`.
- `Manifold.tashiro_hessian_rigidity`: full dichotomy between product splitting (`c = 0`)
  and Euclidean rigidity (`c ≠ 0`).
- `Manifold.hessian_half_norm_sq_euclideanSpace`: concrete Euclidean witness
  `x ↦ (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- Literature reference: Y. Tashiro, *Complete Riemannian manifolds and some vector fields*,
  Trans. Amer. Math. Soc. 117 (1965), 251–275, Theorem 2.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Metric Module Set
open scoped Bundle ContDiff EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace TauCeti
  Topology

namespace Manifold

open TauCeti TauCeti.Manifold

universe u

/-! ### 1. Gradient-norm conservation law and compact obstruction -/

section ConservationAndCompact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private theorem leviCivitaConnection_mgradient_eq_smul_of_hessian_eq
    {φ : M → ℝ} {c : ℝ}
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = c * inner ℝ u v)
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M) (mgradient I φ) x v = c • v := by
  apply ext_inner_right ℝ; intro w
  rw [← hessian_def, hH x v w, real_inner_smul_left]

/-- **Gradient-norm conservation law**: on a preconnected $C^2$ Riemannian manifold $(M, g)$,
if $\varphi : M \to \mathbb{R}$ is $C^2$ and $\mathrm{Hess}\,\varphi = c\,g$, then
$x \mapsto \|\nabla\varphi(x)\|^2 - 2 c\,\varphi(x)$ is constant on $M$. -/
theorem norm_sq_mgradient_sub_two_mul_const_of_hessian_eq [PreconnectedSpace M]
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {c : ℝ}
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = c * inner ℝ u v)
    (x y : M) :
    ‖mgradient I φ x‖ ^ 2 - 2 * c * φ x = ‖mgradient I φ y‖ ^ 2 - 2 * c * φ y := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hGd : ∀ z : M, MDiffAt (T% (mgradient I φ)) z := fun z ↦
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]) z).mdifferentiableAt one_ne_zero
  let g₁ : M → ℝ := fun z ↦ ‖mgradient I φ z‖ ^ 2
  have hg₁_eq : g₁ = fun z ↦ inner ℝ (mgradient I φ z) (mgradient I φ z) :=
    funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
  have hg₁_diff : MDifferentiable I 𝓘(ℝ) g₁ := hg₁_eq ▸
    (contMDiff_inner_mgradient (n := 1) (by rwa [one_add_one_eq_two])
      (by rwa [one_add_one_eq_two])).mdifferentiable one_ne_zero
  let g₂ : M → ℝ := (2 * c) • φ
  have hg₂_diff : MDifferentiable I 𝓘(ℝ) g₂ :=
    (hφ.mdifferentiable two_ne_zero).const_smul (2 * c)
  let g : M → ℝ := g₁ - g₂
  have hg_diff : MDifferentiable I 𝓘(ℝ) g := hg₁_diff.sub hg₂_diff
  have hcov := leviCivitaConnection_mgradient_eq_smul_of_hessian_eq hH
  have hmf : ∀ z : M, mfderiv I 𝓘(ℝ) g z = 0 := fun z ↦ by
    ext v
    have h0 := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      (FiberBundle.extend E v) (hGd z) (hGd z)
    simp only [FiberBundle.extend_apply_self] at h0
    rw [hcov z v, real_inner_smul_left, real_inner_smul_right,
      inner_mgradient (I := I) (f := φ) v, inner_mgradient_right (I := I) (f := φ) v] at h0
    have h1 : mvfderiv I g₁ z v = 2 * c * mvfderiv I φ z v := by
      rw [hg₁_eq]; linarith
    have h2 : mvfderiv I g₂ z v = 2 * c * mvfderiv I φ z v := by
      have hd := ((hφ.mdifferentiable two_ne_zero) z).hasMFDerivAt.const_smul (2 * c)
      change mfderiv I 𝓘(ℝ) g₂ z v = _
      rw [hd.mfderiv]; rfl
    change mfderiv I 𝓘(ℝ) (g₁ - g₂) z v = 0
    rw [mfderiv_sub (hg₁_diff z) (hg₂_diff z)]
    change mvfderiv I g₁ z v - mvfderiv I g₂ z v = 0
    rw [h1, h2, sub_self]
  exact hg_diff.apply_eq_of_mfderiv_eq_zero hmf x y

/-- **Compact manifold obstruction**: on a compact, connected, boundaryless $C^2$ Riemannian
manifold $(M, g)$ of dimension $\ge 1$, every $C^2$ function $\varphi : M \to \mathbb{R}$
satisfying $\mathrm{Hess}\,\varphi = c\,g$ is constant on $M$ and forces $c = 0$. -/
theorem eq_const_of_hessian_eq_smul_of_compactSpace [I.Boundaryless] [CompactSpace M]
    [ConnectedSpace M] (hdim : 1 ≤ Module.finrank ℝ E)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) {c : ℝ}
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = c * inner ℝ u v) :
    (∀ x y : M, φ x = φ y) ∧ c = 0 := by
  obtain ⟨x_max, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ.continuous.continuousOn
  obtain ⟨x_min, -, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hφ.continuous.continuousOn
  have hfin_max : 0 < Module.finrank ℝ (TangentSpace I x_max) := by
    rw [TauCeti.finrank_tangentSpace]; omega
  have hfin_min : 0 < Module.finrank ℝ (TangentSpace I x_min) := by
    rw [TauCeti.finrank_tangentSpace]; omega
  obtain ⟨v_max, hv_max⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfin_max
  obtain ⟨v_min, hv_min⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hfin_min
  have hle : c * ‖v_max‖ ^ 2 ≤ 0 := by
    have h := hessian_self_nonpos_of_isLocalMax (hφ x_max) (hmax.isLocalMax Filter.univ_mem) v_max
    rwa [hH x_max v_max v_max, real_inner_self_eq_norm_sq] at h
  have hge : 0 ≤ c * ‖v_min‖ ^ 2 := by
    have h := hessian_self_nonneg_of_isLocalMin (hφ x_min) (hmin.isLocalMin Filter.univ_mem) v_min
    rwa [hH x_min v_min v_min, real_inner_self_eq_norm_sq] at h
  have hc0 : c = 0 := le_antisymm
    (nonpos_of_mul_nonpos_left hle (sq_pos_of_pos (norm_pos_iff.mpr hv_max)))
    (nonneg_of_mul_nonneg_left hge (sq_pos_of_pos (norm_pos_iff.mpr hv_min)))
  have hH0 : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0 := fun x u v ↦ by
    rw [hH x u v, hc0, zero_mul]
  have hm_crit : mgradient I φ x_max = 0 :=
    mgradient_eq_zero_iff.mpr
      (mem_criticalPoints.1 ((hmax.isLocalMax Filter.univ_mem).mem_criticalPoints (I := I)))
  have hmf : ∀ z : M, mfderiv I 𝓘(ℝ) φ z = 0 := fun z ↦ by
    have hnorm := norm_mgradient_eq_of_hessian_eq_zero hφ hH0 z x_max
    rw [hm_crit, norm_zero, norm_eq_zero] at hnorm
    have hmv := mgradient_eq_zero_iff.mp hnorm
    ext v; simpa [mvfderiv] using congrArg (fun L ↦ L v) hmv
  exact ⟨fun x y ↦ (hφ.mdifferentiable two_ne_zero).apply_eq_of_mfderiv_eq_zero hmf x y, hc0⟩

end ConservationAndCompact

/-! ### 2. Einstein splitting when $c = 0$ -/

section EinsteinSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Einstein splitting under a vanishing Hessian**: on a complete, connected, Hausdorff,
smooth, boundaryless $(n + 1)$-dimensional Riemannian manifold $(M, g)$, any non-constant smooth
function $\varphi : M \to \mathbb{R}$ with $\mathrm{Hess}\,\varphi \equiv 0$ splits $(M, g)$
isometrically as $\mathbb{R} \times N$ ($N$ complete and connected). If $(M, g)$ is Einstein
with $\mathrm{Ric}_M = \lambda\,g$, then $\lambda = 0$ and $(N, g_N)$ is Ricci-flat. -/
theorem isometric_splitting_of_hessian_eq_zero_of_einstein
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {φ : M → ℝ} (hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_nc : ∃ x y : M, φ x ≠ φ y)
    (hφ_hess : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0)
    {lam : ℝ}
    (hEin : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v = lam * inner ℝ u v) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
      (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
      (∃ a b : ℝ, a ≠ 0 ∧ ∀ (t : ℝ) (y : N), φ (Φ (t, y)) = a * t + b) ∧
      lam = 0 ∧
      ∀ (y : N) (u v : TangentSpace (𝓡 n) y),
        (leviCivitaConnection (𝓡 n) N).ricciTensor y u v = 0 := by
  obtain ⟨N, _, _, hT2N, hConnN, hManN, _, _, Φ, hcomp_N, haff⟩ :=
    isometric_splitting_of_hessian_eq_zero hdim hcomp hφ_sm hφ_nc hφ_hess
  obtain ⟨y₀⟩ := hConnN.toNonempty
  have hRic_R : ∀ (t : ℝ) (s₁ s₂ : TangentSpace 𝓘(ℝ, ℝ) t),
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor t s₁ s₂ = 0 := fun t _ _ ↦ by
    rw [(leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor_eq_zero_of_finrank_le_one t (by simp)]; rfl
  let p₀ : ℝ × N := ((0 : ℝ), y₀)
  let e₀ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p₀ :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) p₀).symm
      ((1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)), 0)
  have he₀_norm : inner ℝ e₀ e₀ = 1 := by
    rw [inner_tangentSpace_prod]
    simp only [e₀, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero]
    exact mul_one 1
  have hlam : lam = 0 := by
    have h1 := Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv p₀ e₀ e₀
    rw [hEin (Φ p₀), Φ.inner_mfderiv p₀ e₀ e₀, he₀_norm, mul_one] at h1
    rw [ricciTensor_leviCivitaConnection_prod p₀] at h1
    dsimp only [e₀] at h1
    rw [ContinuousLinearEquiv.apply_symm_apply, hRic_R, zero_add, LinearMap.map_zero] at h1
    exact h1
  refine ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance, inferInstance,
    Φ, hcomp_N, haff, hlam, fun y u v ↦ ?_⟩
  let wu : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) ((0 : ℝ), y) :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) ((0 : ℝ), y)).symm (0, u)
  let wv : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) ((0 : ℝ), y) :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) ((0 : ℝ), y)).symm (0, v)
  have h2 := Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv ((0 : ℝ), y) wu wv
  rw [hEin (Φ ((0 : ℝ), y)), hlam, zero_mul] at h2
  rw [ricciTensor_leviCivitaConnection_prod ((0 : ℝ), y)] at h2
  dsimp only [wu, wv] at h2
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    hRic_R, zero_add] at h2
  exact h2.symm

end EinsteinSplitting

/-! ### 3. Tashiro's Euclidean rigidity when $c \neq 0$ -/

section EuclideanRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] in
private theorem curvatureTensor_mgradient_eq_zero_of_hessian_eq
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {c : ℝ}
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = c * inner ℝ u v)
    (x : M) (u w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u w (mgradient I φ x) = 0 := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun y : M ↦ TangentSpace I y) := by
    simpa using (inferInstance : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y))
  have hG_sm : CMDiff ∞ (T% (mgradient I φ)) := contMDiff_mgradient (n := ∞) (by simpa using hφ)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  let cov := leviCivitaConnection I M
  have hcov_grad : ∀ (Z : Π y : M, TangentSpace I y),
      (fun y : M ↦ cov (mgradient I φ) y (Z y)) = fun y : M ↦ c • Z y :=
    fun Z ↦ funext fun y ↦ leviCivitaConnection_mgradient_eq_smul_of_hessian_eq
      (fun z a b ↦ hH z a b) y (Z y)
  have hcov_smul : ∀ (A B : Π y : M, TangentSpace I y),
      CMDiff ∞ (T% B) →
        cov (fun y : M ↦ c • B y) x (A x) = c • (cov B x (A x)) :=
    fun A B hB ↦ by
      have hleb := cov.isCovariantDerivativeOnUniv.leibniz (σ := B) (g := fun _ : M ↦ c)
        ((hB.mdifferentiable (by simp)) x) (mdifferentiableAt_const (c := c))
      have h1 := congrArg (fun L ↦ L (A x)) hleb
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        mvfderiv_const, zero_apply, zero_smul, add_zero] at h1
      exact h1
  rw [cov.curvatureTensor_apply x hX hY hG_sm, CovariantDerivative.curvatureOperator_apply,
    hcov_grad Y, hcov_grad X, hcov_smul X Y hY, hcov_smul Y X hX]
  have hbracket : cov (mgradient I φ) x (VectorField.mlieBracket I X Y x) =
      c • VectorField.mlieBracket I X Y x :=
    leviCivitaConnection_mgradient_eq_smul_of_hessian_eq (fun z a b ↦ hH z a b) x _
  rw [hbracket, ← smul_sub, ← smul_sub]
  have htor : cov.torsion x (X x) (Y x) = 0 := by
    rw [torsion_leviCivitaConnection_eq_zero I]; rfl
  rw [cov.torsion_apply ((hX.mdifferentiable (by simp)) x) ((hY.mdifferentiable (by simp)) x)]
    at htor
  rw [htor, smul_zero]

private theorem isGeodesicCurve_maximalGeodesic_of_complete
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) (x : M) (v : TangentSpace I x) :
    IsGeodesicCurve I (maximalGeodesic I M x v) := by
  have hdom : geodesicInterval I M x v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp x), preimage_univ]
  exact isGeodesicCurveOn_univ.mp
    (hdom ▸ (isGeodesicCurveOnFrom_maximalGeodesic x v).isGeodesicCurveOn)

private theorem curveVelocity_maximalGeodesic_zero_eq
    (x : M) (v : TangentSpace I x) :
    curveVelocity I (maximalGeodesic I M x v) 0 = v := by
  have hcv : curveVelocity I (maximalGeodesic I M x v) 0 =
      curveVelocityWithin I (maximalGeodesic I M x v) (geodesicInterval I M x v) 0 :=
    (curveVelocityWithin_of_mem_nhds
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).symm
  exact eq_of_heq (hcv ▸ (isGeodesicCurveOnFrom_maximalGeodesic x v).velocity_heq)

omit [T2Space M] in
private theorem deriv_deriv_comp_geodesic_eq_hessian
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    {γ : ℝ → M} (hgeo : IsGeodesicCurve I γ) (t : ℝ) :
    deriv (deriv (ψ ∘ γ)) t =
      hessian I ψ (γ t) (curveVelocity I γ t) (curveVelocity I γ t) := by
  have hγ_sm := hgeo.contMDiff_infty
  have hγ_diff : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r := fun r ↦
    (hγ_sm.mdifferentiable (by simp)) r
  have hd1 : deriv (ψ ∘ γ) = fun r : ℝ ↦ inner ℝ (mgradient I ψ (γ r)) (curveVelocity I γ r) :=
    funext fun r ↦ by
      rw [(hasDerivAt_comp_curve ((hψ.mdifferentiable (by simp)) (γ r))
        (hasMFDerivAt_curveVelocity (hγ_diff r))).deriv, ← inner_mgradient]
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun y : M ↦ TangentSpace I y) := by
    simpa using (inferInstance : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y))
  have hG_sm : CMDiff ∞ (T% (mgradient I ψ)) := contMDiff_mgradient (n := ∞) (by simpa using hψ)
  have hW_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (fun r ↦ mgradient I ψ (γ r)) (γ t)) t :=
    differentiableAt_sectionCoord γ (fun r ↦ mgradient I ψ (γ r))
      (((hG_sm.mdifferentiable (by simp)) (γ t)).comp t (hγ_diff t))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hvel_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
      (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ t)
  have hd2 :=
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
      (hγ_diff t) hW_coord hvel_coord
  have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
    rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hgeo).2 t
  rw [hd1, hd2.deriv, alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I ψ)
      (hasMFDerivAt_curveVelocity (hγ_diff t)) ((hG_sm.mdifferentiable (by simp)) (γ t)),
    hacc, inner_zero_right, add_zero, hessian_def]

private theorem quadratic_of_deriv_deriv_eq_const {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {s : ℝ} (hd2 : ∀ t : ℝ, deriv (deriv f) t = s) (t : ℝ) :
    f t = f 0 + deriv f 0 * t + (s / 2) * t ^ 2 := by
  have hf2 : ContDiff ℝ (1 + 1 : ℕ∞ω) f := hf.of_le (by simp)
  have hd_diff : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2.differentiable one_ne_zero
  have hd1 : ∀ r : ℝ, deriv f r = s * r + deriv f 0 := fun r ↦ by
    have hc := is_const_of_deriv_eq_zero (hd_diff.sub (differentiable_id.const_mul s))
      (fun u ↦ by
        have h2 : HasDerivAt (fun x : ℝ ↦ s * x) s u := by
          simpa [mul_one] using (hasDerivAt_id u).const_mul s
        exact ((hd_diff u).hasDerivAt.sub h2).deriv.trans (by rw [hd2 u, sub_self])) r 0
    change deriv f r - s * r = deriv f 0 - s * 0 at hc; linarith
  have hpoly : ContDiff ℝ ∞ (fun r : ℝ ↦ f 0 + deriv f 0 * r + (s / 2) * r ^ 2) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2))
  have hdiff : Differentiable ℝ (fun r : ℝ ↦ f r - (f 0 + deriv f 0 * r + (s / 2) * r ^ 2)) :=
    (hf.sub hpoly).differentiable (by simp)
  have hder : ∀ r : ℝ,
      deriv (fun u : ℝ ↦ f u - (f 0 + deriv f 0 * u + (s / 2) * u ^ 2)) r = 0 := fun r ↦ by
    have h2 : HasDerivAt (fun u : ℝ ↦ f 0 + deriv f 0 * u + (s / 2) * u ^ 2)
        (s * r + deriv f 0) r := by
      have hlin : HasDerivAt (fun u : ℝ ↦ deriv f 0 * u) (deriv f 0) r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul (deriv f 0)
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      convert ((hasDerivAt_const r (f 0)).add hlin).add (hsq.const_mul (s / 2)) using 1; ring
    exact (((hf.differentiable (by simp) r).hasDerivAt).sub h2).deriv.trans
      (by rw [hd1 r, sub_self])
  have hc := is_const_of_deriv_eq_zero hdiff hder t 0
  change f t - (f 0 + deriv f 0 * t + (s / 2) * t ^ 2) =
    f 0 - (f 0 + deriv f 0 * 0 + (s / 2) * 0 ^ 2) at hc
  linarith [zero_pow two_ne_zero (M₀ := ℝ)]

private theorem comp_maximalGeodesic_eq_of_hessian_eq_inner
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I ψ x u v = inner ℝ u v)
    (x : M) (v : TangentSpace I x) (t : ℝ) :
    ψ (maximalGeodesic I M x v t) =
      ψ x + inner ℝ (mgradient I ψ x) v * t + (1 / 2) * ‖v‖ ^ 2 * t ^ 2 := by
  let γ := maximalGeodesic I M x v
  have hgeo := isGeodesicCurve_maximalGeodesic_of_complete hcomp x v
  have hγ_sm := hgeo.contMDiff_infty
  have hcomp_sm : ContDiff ℝ ∞ (ψ ∘ γ) := contMDiff_iff_contDiff.mp (hψ.comp hγ_sm)
  have hd2 : ∀ r : ℝ, deriv (deriv (ψ ∘ γ)) r = ‖v‖ ^ 2 := fun r ↦ by
    rw [deriv_deriv_comp_geodesic_eq_hessian hψ hgeo r, hH,
      real_inner_self_eq_norm_sq, hgeo.norm_curveVelocity_eq r 0,
      curveVelocity_maximalGeodesic_zero_eq, maximalGeodesic_zero]
  have hd0 : deriv (ψ ∘ γ) 0 = inner ℝ (mgradient I ψ x) v := by
    have h1 := hasDerivAt_comp_curve ((hψ.mdifferentiable (by simp)) (γ 0))
      (hasMFDerivAt_curveVelocity ((hγ_sm.mdifferentiable (by simp)) 0))
    have hbridge : ∀ (y : M) (_ : y = x) (w : TangentSpace I y),
        w ≍ v → inner ℝ (mgradient I ψ y) w = inner ℝ (mgradient I ψ x) v := by
      rintro _ rfl _ rfl; rfl
    rw [h1.deriv, ← inner_mgradient]
    exact hbridge (γ 0) (maximalGeodesic_zero x v) (curveVelocity I γ 0)
      (heq_of_eq (curveVelocity_maximalGeodesic_zero_eq x v))
  have hq := quadratic_of_deriv_deriv_eq_const hcomp_sm hd2 t
  change ψ (maximalGeodesic I M x v t) =
    ψ (maximalGeodesic I M x v 0) + deriv (ψ ∘ γ) 0 * t + (‖v‖ ^ 2 / 2) * t ^ 2 at hq
  rw [maximalGeodesic_zero, hd0] at hq
  linarith

private theorem exists_zero_of_hessian_eq_inner_of_norm_sq_mgradient
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I ψ x u v = inner ℝ u v)
    (hgrad_sq : ∀ x : M, ‖mgradient I ψ x‖ ^ 2 = 2 * ψ x) (x₀ : M) :
    ∃ o : M, ψ o = 0 := by
  let g₀ := mgradient I ψ x₀
  refine ⟨maximalGeodesic I M x₀ (-g₀) 1, ?_⟩
  rw [comp_maximalGeodesic_eq_of_hessian_eq_inner hcomp hψ hH x₀ (-g₀) 1]
  simp only [inner_neg_right, norm_neg, one_pow, mul_one]
  dsimp only [g₀]
  rw [real_inner_self_eq_norm_sq]
  linarith [hgrad_sq x₀]

private theorem mgradient_riemannianExp_smul_eq
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I ψ x u v = inner ℝ u v)
    {o : M} (ho_grad : mgradient I ψ o = 0) (v : TangentSpace I o) (t : ℝ) :
    mgradient I ψ (riemannianExp I M o (t • v)) =
      t • curveVelocity I (fun r : ℝ ↦ riemannianExp I M o (r • v)) t := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsContMDiffRiemannianBundle I ((∞ : ℕ∞ω) + 1) E (fun y : M ↦ TangentSpace I y) := by
    simpa using (inferInstance : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y))
  have hG_sm : CMDiff ∞ (T% (mgradient I ψ)) := contMDiff_mgradient (n := ∞) (by simpa using hψ)
  let γ : ℝ → M := fun r ↦ riemannianExp I M o (r • v)
  have hγ_eq : γ = maximalGeodesic I M o v := funext fun r ↦ riemannianExp_smul o v r
  have hgeo : IsGeodesicCurve I γ := hγ_eq ▸ isGeodesicCurve_maximalGeodesic_of_complete hcomp o v
  have hγ_sm := hgeo.contMDiff_infty
  have hγ_diff : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r := fun r ↦
    (hγ_sm.mdifferentiable (by simp)) r
  have hγ0 : γ 0 = o := by simp [γ, riemannianExp_zero]
  let W₁ : ∀ r : ℝ, TangentSpace I (γ r) := fun r ↦ mgradient I ψ (γ r)
  let W₂ : ∀ r : ℝ, TangentSpace I (γ r) := fun r ↦ r • curveVelocity I γ r
  have hW₁_coord : ∀ r : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W₁ (γ r)) r := fun r ↦
    differentiableAt_sectionCoord γ W₁
      (((hG_sm.mdifferentiable (by simp)) (γ r)).comp r (hγ_diff r))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ r))
  have hvel_coord : ∀ r : ℝ,
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ r)) r := fun r ↦
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := γ)
      (hγ_sm.of_le (by simp)).contMDiffOn isOpen_univ (mem_univ r)
  have hW₂_coord : ∀ r : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W₂ (γ r)) r := fun r ↦ by
    rw [sectionCoord_fun_smul]
    exact differentiableAt_id.smul (hvel_coord r)
  have h0_left : W₁ 0 = 0 := by dsimp only [W₁]; rw [hγ0, ho_grad]
  have h0_right : W₂ 0 = 0 := zero_smul ℝ (curveVelocity I γ 0)
  let W : ∀ r : ℝ, TangentSpace I (γ r) := fun r ↦ W₁ r - W₂ r
  have hW_coord : ∀ r : ℝ, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ r)) r := fun r ↦ by
    rw [sectionCoord_fun_sub]; exact (hW₁_coord r).sub (hW₂_coord r)
  have hW_par : ∀ r ∈ univ, alongCurve (leviCivitaConnection I M) γ W r = 0 := fun r _ ↦ by
    have h_left : alongCurve (leviCivitaConnection I M) γ W₁ r = curveVelocity I γ r := by
      rw [alongCurve_pullback (leviCivitaConnection I M) γ (mgradient I ψ)
        (hasMFDerivAt_curveVelocity (hγ_diff r)) ((hG_sm.mdifferentiable (by simp)) (γ r))]
      exact (leviCivitaConnection_mgradient_eq_smul_of_hessian_eq (c := 1)
        (fun z a b ↦ by rw [one_mul]; exact hH z a b) (γ r) (curveVelocity I γ r)).trans
        (one_smul ℝ _)
    have h_right : alongCurve (leviCivitaConnection I M) γ W₂ r = curveVelocity I γ r := by
      have hacc : alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) r = 0 := by
        rw [← acceleration_def]; exact (isGeodesicCurve_iff.mp hgeo).2 r
      change alongCurve (leviCivitaConnection I M) γ (fun u : ℝ ↦ u • curveVelocity I γ u) r = _
      rw [alongCurve_smul (leviCivitaConnection I M) γ (curveVelocity I γ) (fun u : ℝ ↦ u)
        differentiableAt_id (hvel_coord r), deriv_id'', one_smul, hacc, smul_zero, add_zero]
    rw [alongCurve_sub (leviCivitaConnection I M) γ W₁ W₂ (hW₁_coord r) (hW₂_coord r),
      h_left, h_right, sub_self]
  have h0_par : ∀ r ∈ univ,
      alongCurve (leviCivitaConnection I M) γ (fun u : ℝ ↦ (0 : TangentSpace I (γ u))) r = 0 :=
    fun r _ ↦ alongCurve_zero (leviCivitaConnection I M) γ r
  have hW0 : W 0 = 0 := by dsimp only [W]; rw [h0_left, h0_right, sub_zero]
  have hWt := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).eq_of_alongCurve_eq_zero
    isPreconnected_univ (fun r _ ↦ hγ_diff r) (fun r _ ↦ hW_coord r)
    (fun r _ ↦ by rw [sectionCoord_fun_zero]; exact differentiableAt_const 0)
    hW_par h0_par (mem_univ 0) (mem_univ t) hW0
  exact sub_eq_zero.mp hWt

private theorem norm_mfderiv_riemannianExp_eq_of_hessian_eq_inner
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I ψ x u v = inner ℝ u v)
    {o : M} (ho_grad : mgradient I ψ o = 0) (v w : TangentSpace I o) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v w‖ = ‖w‖ := by
  let γ : ℝ → M := fun t ↦ riemannianExp I M o (t • v)
  let J : ∀ t : ℝ, TangentSpace I (γ t) :=
    fun t ↦ mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) (t • v) (t • w)
  have hJ : IsJacobiFieldOn I γ J univ := by
    have hdom : geodesicInterval I M o v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp o), preimage_univ]
    exact hdom ▸ isJacobiFieldOn_mfderiv_riemannianExp o v w
  let DJ : ∀ t : ℝ, TangentSpace I (γ t) :=
    alongCurveWithin (leviCivitaConnection I M) γ J univ
  have hDJ0 : DJ 0 = w := by
    have hdom : geodesicInterval I M o v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_iff.2 (hcomp o), preimage_univ]
    have h1 := alongCurveWithin_mfderiv_riemannianExp_zero (I := I) o v w
    rwa [hdom] at h1
  have hJ0 : J 0 = 0 := by
    dsimp only [J]
    rw [zero_smul, zero_smul]
    exact (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) 0).map_zero
  have hD2J : ∀ t : ℝ, alongCurveWithin (leviCivitaConnection I M) γ DJ univ t = 0 := fun t ↦ by
    rw [hJ.alongCurveWithin_alongCurveWithin_eq (mem_univ t), neg_eq_zero, curveVelocityWithin_univ]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [hJ0]
    · have hvel : curveVelocity I γ t = t⁻¹ • mgradient I ψ (γ t) := by
        rw [mgradient_riemannianExp_smul_eq hcomp hψ hH ho_grad v t, smul_smul,
          inv_mul_cancel₀ ht, one_smul]
      rw [hvel, map_smul,
        curvatureTensor_mgradient_eq_zero_of_hessian_eq hψ (c := 1)
          (fun z a b ↦ by rw [one_mul]; exact hH z a b),
        smul_zero]
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hDJ0_norm : ‖DJ 0‖ = ‖w‖ := by
    have h : ∀ (x : M) (_ : x = o) (u : TangentSpace I x), u ≍ w → ‖u‖ = ‖w‖ := by
      rintro _ rfl _ rfl; rfl
    exact h (γ 0) (by simp [γ, riemannianExp_zero]) (DJ 0) (heq_of_eq hDJ0)
  have hDJ_norm_sq : ∀ t : ℝ, ‖DJ t‖ ^ 2 = ‖w‖ ^ 2 := fun t ↦ by
    have hdiff : Differentiable ℝ (fun u : ℝ ↦ inner ℝ (DJ u) (DJ u)) := fun r ↦
      (hm.hasDerivWithinAt_inner_alongCurveWithin
        (hJ.isGeodesicCurveOn.mdifferentiableOn r (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r)))
      |>.differentiableWithinAt.differentiableAt univ_mem
    have hder : ∀ r : ℝ, deriv (fun u : ℝ ↦ inner ℝ (DJ u) (DJ u)) r = 0 := fun r ↦ by
      have hd := hm.hasDerivWithinAt_inner_alongCurveWithin
        (hJ.isGeodesicCurveOn.mdifferentiableOn r (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
      rw [hasDerivWithinAt_univ] at hd
      rw [hd.deriv, hD2J r, inner_zero_left, inner_zero_right, add_zero]
    have hc := is_const_of_deriv_eq_zero hdiff hder t 0
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hDJ0_norm] at hc
    exact hc
  have hDJ_J : ∀ t : ℝ, inner ℝ (DJ t) (J t) = t * ‖w‖ ^ 2 := fun t ↦ by
    have hdiff1 : Differentiable ℝ (fun u : ℝ ↦ inner ℝ (DJ u) (J u)) := fun r ↦
      (hm.hasDerivWithinAt_inner_alongCurveWithin
        (hJ.isGeodesicCurveOn.mdifferentiableOn r (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord (mem_univ r)))
      |>.differentiableWithinAt.differentiableAt univ_mem
    have hder : ∀ r : ℝ, deriv (fun u : ℝ ↦ inner ℝ (DJ u) (J u) - u * ‖w‖ ^ 2) r = 0 := fun r ↦ by
      have hd1 := hm.hasDerivWithinAt_inner_alongCurveWithin
        (hJ.isGeodesicCurveOn.mdifferentiableOn r (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord_alongCurveWithin (mem_univ r))
        (hJ.differentiableWithinAt_sectionCoord (mem_univ r))
      rw [hasDerivWithinAt_univ] at hd1
      have hd2 : HasDerivAt (fun u : ℝ ↦ u * ‖w‖ ^ 2) (‖w‖ ^ 2) r := by
        simpa [one_mul] using (hasDerivAt_id r).mul_const (‖w‖ ^ 2)
      change deriv ((fun u : ℝ ↦ inner ℝ (DJ u) (J u)) - fun u : ℝ ↦ u * ‖w‖ ^ 2) r = 0
      rw [(hd1.sub hd2).deriv, hD2J r, inner_zero_left, zero_add,
        real_inner_self_eq_norm_sq, hDJ_norm_sq r, sub_self]
    have hc := is_const_of_deriv_eq_zero
      (hdiff1.sub (differentiable_id.mul_const (‖w‖ ^ 2))) hder t 0
    change inner ℝ (DJ t) (J t) - t * ‖w‖ ^ 2 = inner ℝ (DJ 0) (J 0) - 0 * ‖w‖ ^ 2 at hc
    rw [hJ0, inner_zero_right, zero_mul, sub_zero] at hc
    exact sub_eq_zero.mp hc
  have hJ_norm_sq : ∀ t : ℝ, ‖J t‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 := fun t ↦ by
    have hdiff1 : Differentiable ℝ (fun u : ℝ ↦ ‖J u‖ ^ 2) := fun r ↦
      (hJ.hasDerivWithinAt_norm_sq (mem_univ r)).differentiableWithinAt.differentiableAt univ_mem
    have hder : ∀ r : ℝ, deriv (fun u : ℝ ↦ ‖J u‖ ^ 2 - u ^ 2 * ‖w‖ ^ 2) r = 0 := fun r ↦ by
      have hd1 := hJ.hasDerivWithinAt_norm_sq (mem_univ r)
      rw [hasDerivWithinAt_univ] at hd1
      have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * ‖w‖ ^ 2) (2 * r * ‖w‖ ^ 2) r := by
        simpa using (hasDerivAt_pow 2 r).mul_const (‖w‖ ^ 2)
      change deriv ((fun u : ℝ ↦ ‖J u‖ ^ 2) - fun u : ℝ ↦ u ^ 2 * ‖w‖ ^ 2) r = 0
      rw [(hd1.sub hd2).deriv, hDJ_J r]; ring
    have hc := is_const_of_deriv_eq_zero
      (hdiff1.sub ((differentiable_id.pow 2).mul_const (‖w‖ ^ 2))) hder t 0
    change ‖J t‖ ^ 2 - t ^ 2 * ‖w‖ ^ 2 = ‖J 0‖ ^ 2 - 0 ^ 2 * ‖w‖ ^ 2 at hc
    rw [hJ0, norm_zero, zero_pow two_ne_zero, zero_mul, sub_self] at hc
    exact sub_eq_zero.mp hc
  let w' : TangentSpace 𝓘(ℝ, TangentSpace I o) v := w
  have hγ1 : γ 1 = riemannianExp I M o v := by dsimp only [γ]; rw [one_smul]
  have h1' : ‖J 1‖ = ‖w‖ := by simpa using hJ_norm_sq 1
  have h_heq : HEq (J 1) (mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v w') := by
    dsimp only [J, w']; rw [one_smul, one_smul]; exact HEq.rfl
  have h_eq : ∀ (x y : M) (_ : x = y) (u₁ : TangentSpace I x) (u₂ : TangentSpace I y),
      u₁ ≍ u₂ → ‖u₁‖ = ‖u₂‖ := by
    rintro _ _ rfl _ _ rfl; rfl
  exact (h_eq _ _ hγ1 _ _ h_heq).symm.trans h1'

private theorem isLocalRiemannianIsometry_riemannianExp_of_hessian_eq_inner
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I ψ x u v = inner ℝ u v)
    {o : M} (ho_grad : mgradient I ψ o = 0) :
    IsLocalRiemannianIsometry 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) where
  contMDiff := by
    have huniv : expDomain I M o = univ := expDomain_eq_univ_iff.2 (hcomp o)
    exact contMDiffOn_univ.1 (huniv ▸ contMDiffOn_riemannianExp (I := I) o)
  inner_mfderiv v w₁ w₂ := by
    let L := mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v
    have hn : ∀ u : TangentSpace 𝓘(ℝ, TangentSpace I o) v, ‖L u‖ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
      have h := norm_mfderiv_riemannianExp_eq_of_hessian_eq_inner hcomp hψ hH ho_grad v u
      exact congrArg (· ^ 2) h
    have hsum := hn (w₁ + w₂)
    rw [L.map_add w₁ w₂, norm_add_sq_real, norm_add_sq_real, hn w₁, hn w₂] at hsum
    change inner ℝ (L w₁) (L w₂) = inner ℝ w₁ w₂
    linarith
  isInvertible_mfderiv v := by
    let L := mfderiv 𝓘(ℝ, TangentSpace I o) I (riemannianExp I M o) v
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      let w' : TangentSpace I o := w
      have h0 : ‖L w'‖ = 0 := by rw [show L w' = 0 from hw, norm_zero]
      rw [norm_mfderiv_riemannianExp_eq_of_hessian_eq_inner hcomp hψ hH ho_grad v w',
        norm_eq_zero] at h0
      exact h0
    have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, TangentSpace I o) v) =
        Module.finrank ℝ (TangentSpace I (riemannianExp I M o v)) := by
      simp only [TauCeti.finrank_tangentSpace]
    let e := L.toLinearMap.linearEquivOfInjective hinj hfin
    exact ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.ext fun u ↦ rfl⟩

private theorem bijective_riemannianExp_of_hessian_eq_inner [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I ψ x u v = inner ℝ u v)
    {o : M} (ho : ψ o = 0) (ho_grad : mgradient I ψ o = 0) :
    Function.Bijective (riemannianExp I M o) := by
  let f := riemannianExp I M o
  have hloc := isLocalRiemannianIsometry_riemannianExp_of_hessian_eq_inner hcomp hψ hH ho_grad
  have hf_diffeo : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I o) I ∞ f :=
    isLocalDiffeomorph_of_mfderiv_eq hloc.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hloc.isInvertible_mfderiv
  have hψ_f : ∀ v : TangentSpace I o, ψ (f v) = ‖v‖ ^ 2 / 2 := fun v ↦ by
    have h1 := comp_maximalGeodesic_eq_of_hessian_eq_inner hcomp hψ hH o v 1
    rw [← riemannianExp_def, ho, ho_grad] at h1
    simp only [inner_zero_left, add_zero, one_pow, mul_one] at h1
    linarith
  have hcov : IsCoveringMap f := by
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    have _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    refine IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
      (by simpa using hf_diffeo.isLocalHomeomorph.isLocalHomeomorphOn) fun K _ hK ↦ ?_
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · obtain ⟨B, hB⟩ := (hK.image hψ.continuous).bddAbove
      set R := max B 0
      have hR : 0 ≤ R := le_max_right B 0
      have hsub : f ⁻¹' K ⊆ Metric.closedBall (0 : TangentSpace I o) (Real.sqrt (2 * R)) := by
        intro v hv
        rw [Metric.mem_closedBall, dist_zero_right]
        have hvB : ψ (f v) ≤ B := hB (mem_image_of_mem ψ hv)
        have hvR : ‖v‖ ^ 2 ≤ 2 * R := by
          have h1 := hψ_f v
          linarith [le_max_left B 0]
        have hsq : ‖v‖ ^ 2 ≤ Real.sqrt (2 * R) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; exact hvR
        nlinarith [norm_nonneg v, Real.sqrt_nonneg (2 * R)]
      exact (isCompact_closedBall (0 : TangentSpace I o) (Real.sqrt (2 * R))).of_isClosed_subset
        (hK.isClosed.preimage hloc.contMDiff.continuous) hsub
  have hfiber_o : Subsingleton (f ⁻¹' {o}) := by
    refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ Subtype.ext ?_⟩
    have hv1_0 : v₁ = 0 := by
      have h1 : ‖v₁‖ ^ 2 / 2 = 0 := by rw [← hψ_f v₁, mem_singleton_iff.mp hv₁, ho]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    have hv2_0 : v₂ = 0 := by
      have h2 : ‖v₂‖ ^ 2 / 2 = 0 := by rw [← hψ_f v₂, mem_singleton_iff.mp hv₂, ho]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    exact hv1_0.trans hv2_0.symm
  refine ⟨fun v₁ v₂ hv12 ↦ ?_, hcov.surjective⟩
  obtain ⟨e⟩ := hcov.nonempty_fiber_equiv (f v₁) o
  have hsub : Subsingleton (f ⁻¹' {f v₁}) := e.subsingleton
  exact congrArg Subtype.val (Subsingleton.elim (⟨v₁, rfl⟩ : f ⁻¹' {f v₁}) ⟨v₂, hv12.symm⟩)

/-- **Tashiro's Euclidean rigidity theorem (1965)**: on a complete, connected, Hausdorff,
smooth, boundaryless Riemannian manifold $(M, g)$, if $c \neq 0$ and $\varphi : M \to \mathbb{R}$
is smooth and satisfies $\mathrm{Hess}\,\varphi = c\,g$, then there exist a unique zero $o \in M$
of $\nabla\varphi$ and a global smooth Riemannian isometry
$\Phi : T_o M \xrightarrow{\sim} M$ (given by $\exp_o$) such that
$\varphi(\Phi(v)) = \frac{c}{2}\|v\|^2 + \varphi(o)$ for all $v \in T_o M$. -/
theorem exists_euclidean_isometry_of_hessian_eq_smul [ConnectedSpace M]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {c : ℝ} (hc : c ≠ 0)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = c * inner ℝ u v) :
    ∃ (o : M) (Φ : RiemannianIsometry 𝓘(ℝ, TangentSpace I o) I (TangentSpace I o) M),
      ∀ v : TangentSpace I o, φ (Φ v) = (c / 2) * ‖v‖ ^ 2 + φ o := by
  obtain ⟨x₀⟩ := (inferInstance : ConnectedSpace M).toNonempty
  set C₀ : ℝ := ‖mgradient I φ x₀‖ ^ 2 - 2 * c * φ x₀
  have hcons : ∀ x : M, ‖mgradient I φ x‖ ^ 2 - 2 * c * φ x = C₀ := fun x ↦
    norm_sq_mgradient_sub_two_mul_const_of_hessian_eq (hφ.of_le (by simp)) hH x x₀
  let ψ : M → ℝ := fun x ↦ (1 / c) * φ x + C₀ / (2 * c ^ 2)
  have hψ_sm : ContMDiff I 𝓘(ℝ) ∞ ψ := (contMDiff_const.mul hφ).add contMDiff_const
  have hψ_grad : ∀ x : M, mgradient I ψ x = (1 / c) • mgradient I φ x := fun x ↦ by
    have heq : ψ = (1 / c) • φ + fun _ : M ↦ C₀ / (2 * c ^ 2) := rfl
    rw [heq, mgradient_add ((hφ.mdifferentiable (by simp)).const_smul (1 / c))
      mdifferentiable_const, Pi.add_apply, mgradient_const, Pi.zero_apply, add_zero,
      mgradient_smul, Pi.smul_apply]
  have hψ_hess : ∀ (x : M) (u v : TangentSpace I x), hessian I ψ x u v = inner ℝ u v :=
    fun x u v ↦ by
      have heq : ψ = (1 / c) • φ + fun _ : M ↦ C₀ / (2 * c ^ 2) := rfl
      have h1 : ContMDiff I 𝓘(ℝ) 2 ((1 / c) • φ) := contMDiff_const.mul (hφ.of_le (by simp))
      rw [heq, hessian_add I h1 contMDiff_const,
        hessian_const, add_zero, hessian_smul I (1 / c) (hφ.of_le (by simp)), hH x u v,
        ← mul_assoc, one_div_mul_cancel hc, one_mul]
  have hψ_grad_sq : ∀ x : M, ‖mgradient I ψ x‖ ^ 2 = 2 * ψ x := fun x ↦ by
    rw [hψ_grad x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h1 := hcons x
    have h2 : ‖mgradient I φ x‖ ^ 2 = 2 * c * φ x + C₀ := by linarith
    dsimp only [ψ]; rw [h2]; field_simp [hc]
  obtain ⟨o, ho⟩ := exists_zero_of_hessian_eq_inner_of_norm_sq_mgradient
    hcomp hψ_sm hψ_hess hψ_grad_sq x₀
  have ho_grad : mgradient I ψ o = 0 := by
    have h0 : ‖mgradient I ψ o‖ ^ 2 = 0 := by rw [hψ_grad_sq o, ho, mul_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hloc := isLocalRiemannianIsometry_riemannianExp_of_hessian_eq_inner
    hcomp hψ_sm hψ_hess ho_grad
  have hbij := bijective_riemannianExp_of_hessian_eq_inner hcomp hψ_sm hψ_hess ho ho_grad
  have hf_diffeo : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I o) I ∞ (riemannianExp I M o) :=
    isLocalDiffeomorph_of_mfderiv_eq hloc.contMDiff (WithTop.coe_le_coe.mpr le_top)
      hloc.isInvertible_mfderiv
  let Φ : RiemannianIsometry 𝓘(ℝ, TangentSpace I o) I (TangentSpace I o) M :=
    { toDiffeomorph := hf_diffeo.diffeomorphOfBijective hbij
      inner_mfderiv' := fun v w₁ w₂ ↦ by
        have hcoe : (⇑(hf_diffeo.diffeomorphOfBijective hbij) : TangentSpace I o → M) =
            riemannianExp I M o :=
          IsLocalDiffeomorph.coe_diffeomorphOfBijective hf_diffeo hbij
        change inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I o) I
            (⇑(hf_diffeo.diffeomorphOfBijective hbij)) v w₁)
          (mfderiv 𝓘(ℝ, TangentSpace I o) I
            (⇑(hf_diffeo.diffeomorphOfBijective hbij)) v w₂) = inner ℝ w₁ w₂
        rw [hcoe]
        exact hloc.inner_mfderiv v w₁ w₂ }
  have hΦ_coe : ∀ v : TangentSpace I o, Φ v = riemannianExp I M o v := fun v ↦
    congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective hf_diffeo hbij) v
  refine ⟨o, Φ, fun v ↦ ?_⟩
  have hψ_v : ψ (Φ v) = ‖v‖ ^ 2 / 2 := by
    rw [hΦ_coe v]
    have h1 := comp_maximalGeodesic_eq_of_hessian_eq_inner hcomp hψ_sm hψ_hess o v 1
    rw [← riemannianExp_def, ho, ho_grad] at h1
    simp only [inner_zero_left, add_zero, one_pow, mul_one] at h1
    linarith
  have ho_const : C₀ / (2 * c ^ 2) = -((1 / c) * φ o) := by
    have h0 : (1 / c) * φ o + C₀ / (2 * c ^ 2) = 0 := ho
    linarith
  have hdiff : (1 / c) * (φ (Φ v) - φ o) = ‖v‖ ^ 2 / 2 := by
    have h1 : (1 / c) * φ (Φ v) + C₀ / (2 * c ^ 2) = ‖v‖ ^ 2 / 2 := hψ_v
    rw [ho_const] at h1; linarith
  have hmul := congrArg (fun r : ℝ ↦ c * r) hdiff
  field_simp [hc] at hmul; linarith

/-- **Tashiro's Euclidean rigidity theorem in model coordinates**: under the hypotheses of
`Manifold.exists_euclidean_isometry_of_hessian_eq_smul` with `Module.finrank ℝ E = n`,
there exist a global smooth Riemannian isometry `Ψ : ℝⁿ ≃ᵢ M` and `a : ℝ` such that
`φ (Ψ z) = (c / 2) * ‖z‖ ^ 2 + a` for all `z : EuclideanSpace ℝ (Fin n)`. -/
theorem exists_riemannianIsometry_euclideanSpace_of_hessian_eq_smul [ConnectedSpace M]
    {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {c : ℝ} (hc : c ≠ 0)
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = c * inner ℝ u v) :
    ∃ (Ψ : RiemannianIsometry (𝓡 n) I (EuclideanSpace ℝ (Fin n)) M) (a : ℝ),
      ∀ z : EuclideanSpace ℝ (Fin n), φ (Ψ z) = (c / 2) * ‖z‖ ^ 2 + a := by
  obtain ⟨o, Φ, hφ_Φ⟩ := exists_euclidean_isometry_of_hessian_eq_smul hcomp hφ hc hH
  have hfin : Module.finrank ℝ (TangentSpace I o) = n := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  let b : OrthonormalBasis (Fin n) ℝ (TangentSpace I o) :=
    (stdOrthonormalBasis ℝ (TangentSpace I o)).reindex (finCongr hfin)
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I o := b.repr.symm
  let Ψ : RiemannianIsometry (𝓡 n) I (EuclideanSpace ℝ (Fin n)) M :=
    L.toAffineIsometryEquiv.toRiemannianIsometry.trans Φ
  refine ⟨Ψ, φ o, fun z ↦ ?_⟩
  have hΨz : Ψ z = Φ (L z) := by
    simp [Ψ]
  rw [hΨz, hφ_Φ (L z), L.norm_map]

end EuclideanRigidity

/-! ### 4. Combined Tashiro dichotomy and Euclidean witness -/

section DichotomyAndWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Tashiro's Hessian rigidity and splitting dichotomy (1965)**:
on a complete, connected, Hausdorff, smooth, boundaryless $(n + 1)$-dimensional Riemannian
manifold $(M, g)$ admitting a non-constant smooth function $\varphi : M \to \mathbb{R}$ with
$\mathrm{Hess}\,\varphi = c\,g$:
- if $c = 0$, then $(M, g)$ splits globally and isometrically as $\mathbb{R} \times N$ ($N$
  complete, connected, smooth $n$-manifold) with $\varphi(\Phi(t, y)) = a t + b$ ($a \neq 0$);
- if $c \neq 0$, then $(M, g)$ is globally smoothly isometric to $\mathbb{R}^{n + 1}$ with
  $\varphi(\Psi(z)) = \frac{c}{2}\|z\|^2 + a$. -/
theorem tashiro_hessian_rigidity
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hnc : ∃ x y : M, φ x ≠ φ y) {c : ℝ}
    (hH : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = c * inner ℝ u v) :
    (c = 0 ∧
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
        (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun y : N ↦ TangentSpace (𝓡 n) y))
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
        ∃ a b : ℝ, a ≠ 0 ∧ ∀ (t : ℝ) (y : N), φ (Φ (t, y)) = a * t + b) ∨
    (c ≠ 0 ∧
      ∃ (Ψ : RiemannianIsometry (𝓡 (n + 1)) I (EuclideanSpace ℝ (Fin (n + 1))) M) (a : ℝ),
        ∀ z : EuclideanSpace ℝ (Fin (n + 1)), φ (Ψ z) = (c / 2) * ‖z‖ ^ 2 + a) := by
  by_cases hc : c = 0
  · refine Or.inl ⟨hc, ?_⟩
    have hH0 : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0 := fun x u v ↦ by
      rw [hH x u v, hc, zero_mul]
    obtain ⟨N, _, _, hT2N, hConnN, hManN, _, _, Φ, hcomp_N, haff⟩ :=
      isometric_splitting_of_hessian_eq_zero hdim hcomp hφ hnc hH0
    exact ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance, inferInstance,
      Φ, hcomp_N, haff⟩
  · exact Or.inr ⟨hc, exists_riemannianIsometry_euclideanSpace_of_hessian_eq_smul
      hdim hcomp hφ hc hH⟩

/-- **Concrete Euclidean witness**: on `EuclideanSpace ℝ (Fin 2)`, the quadratic potential
`x ↦ (1 / 2) * ‖x‖ ^ 2` is smooth, non-constant, and satisfies `hessian = 1 • inner`. -/
theorem hessian_half_norm_sq_euclideanSpace :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
    (∃ x y : EuclideanSpace ℝ (Fin 2), (1 / 2 : ℝ) * ‖x‖ ^ 2 ≠ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
    (∀ (x : EuclideanSpace ℝ (Fin 2)) (u v : TangentSpace (𝓡 2) x),
      hessian (𝓡 2) (fun p : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) x u v =
        1 * inner ℝ u v) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let φ : E₂ → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ φ :=
    contMDiff_iff_contDiff.mpr ((contDiff_norm_sq ℝ (n := ∞)).const_smul (1 / 2 : ℝ))
  refine ⟨hsm, ⟨0, EuclideanSpace.single 0 1, by simp⟩, fun x u v ↦ ?_⟩
  let V : (p : E₂) → TangentSpace (𝓡 2) p := fun p ↦ (tangentSpaceCastModel (𝓡 2) p).symm p
  have hgrad : mgradient (𝓡 2) φ = V :=
    funext fun p ↦ by
      apply ext_inner_right ℝ; intro w
      rw [inner_mgradient, mvfderiv_eq_fderiv]
      have hfd : HasFDerivAt φ (innerSL ℝ p) p := by
        convert (TauCeti.hasFDerivAt_norm_sq_sub (0 : E₂) p).const_mul (1 / 2 : ℝ) using 1
        · ext y; simp [φ]
        · ext y; simp
      rw [hfd.fderiv]
      change (innerSL ℝ p) (tangentSpaceCastModel (𝓡 2) p w) = ⟪V p, w⟫_ℝ
      rw [innerSL_apply_apply]
      change inner ℝ p (tangentSpaceCastModel (𝓡 2) p w) =
        inner ℝ (tangentSpaceCastModel (𝓡 2) p (V p)) (tangentSpaceCastModel (𝓡 2) p w)
      dsimp only [V]
      rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hessian_def, hgrad]
  have hcov : (leviCivitaConnection (𝓡 2) E₂) V x u = u := by
    apply (tangentSpaceCastModel (𝓡 2) x).injective
    have hu : u = (tangentSpaceCastModel (𝓡 2) x).symm (tangentSpaceCastModel (𝓡 2) x u) :=
      ((tangentSpaceCastModel (𝓡 2) x).symm_apply_apply u).symm
    change (tangentSpaceCastModel (𝓡 2) x)
      ((leviCivitaConnection (𝓡 2) E₂) (id : E₂ → E₂) x u) = _
    rw [hu, leviCivitaConnection_eq_fderiv_model_space differentiableAt_id, fderiv_id,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hcov, one_mul]

end DichotomyAndWitness

end Manifold

end
