/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.BakryEmery
public import PaperLib.Geometry.Riemannian.HessianSplitting
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Weighted Riemannian Measure Splitting

Formalizes the additive potential splitting and multiplicative weighted measure splitting for
smooth metric measure spaces $(M, g, e^{-f}\,dV_g)$ built on top of the curvature-free isometric
splitting theorem in `PaperLib.Geometry.Riemannian.HessianSplitting`:

1. **Isometry naturality of the Bakry–Émery Ricci tensor**: local Riemannian isometries pull back
   $\mathrm{Ric}_f = \mathrm{Ric} + \mathrm{Hess}\,f$.
2. **Weighted Riemannian measure splitting**: on a complete, connected, Hausdorff, smooth,
   boundaryless $(n + 1)$-manifold $(M, g)$ with smooth potential $f : M \to \mathbb{R}$ satisfying
   $\mathrm{Ric}_f \ge K g$, if $\varphi : M \to \mathbb{R}$ is smooth, non-constant, satisfies
   $\mathrm{Hess}\,\varphi \equiv 0$, and saturates
   $\mathrm{Ric}_f(\nabla\varphi, \nabla\varphi) = K \|\nabla\varphi\|^2$ everywhere, then
   $(M, g)$ splits smoothly and isometrically as $\mathbb{R} \times N$ via
   $\Phi : \mathbb{R} \times N \xrightarrow{\sim} M$ ($N$ complete and connected), and
   $f(\Phi(r, w)) = f_1(r) + f_2(w)$ with $f_1'' \equiv K$ (quadratic) and
   $\mathrm{Ric}_{f_2}^N \ge K g_N$.
3. **Concrete Bakry–Émery witnesses**: positive quadratic saturation on $\mathbb{R}$ for every
   $K \in \mathbb{R}$ and a negative sharpness witness showing that saturation fails for
   $f(r) = r^2$ when $K = 0$.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

universe u

/-! ### 1. Product coordinate field helpers -/

section ProductFieldHelpers

private def constRealField (a : ℝ) (r : ℝ) : TangentSpace 𝓘(ℝ, ℝ) r :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm a

private theorem mdifferentiableAt_constRealField (a r : ℝ) :
    MDiffAt (T% (constRealField a)) r :=
  mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)

private theorem leviCivitaConnection_constRealField (a r : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) r) :
    (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) (constRealField a) r v = 0 := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).injective
  have hv : v = (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm (tangentSpaceCastModel 𝓘(ℝ, ℝ) r v) :=
    ((tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm_apply_apply v).symm
  have hV : (constRealField a : ∀ t : ℝ, TangentSpace 𝓘(ℝ, ℝ) t) = fun _ ↦ a := rfl
  rw [hv, hV, leviCivitaConnection_eq_fderiv_model_space (V := fun _ : ℝ ↦ (a : ℝ))
    (differentiableAt_const a), fderiv_const_apply, zero_apply, map_zero]

private theorem leviCivitaConnection_prod_constRealField_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (a : ℝ) (p : ℝ × N) (v : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
    (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N))
      (prodVectorField (constRealField a) (0 : (y : N) → TangentSpace J y)) p v = 0 := by
  have hZ : MDiffAt (T% (0 : (y : N) → TangentSpace J y)) p.2 :=
    (contMDiff_zeroSection ℝ (TangentSpace J) (n := 1)).mdifferentiable one_ne_zero p.2
  apply (tangentSpaceProdEquiv p).injective
  rw [tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField
      (mdifferentiableAt_constRealField a p.1) hZ v, leviCivitaConnection_constRealField, map_zero]
  have hzero := ((leviCivitaConnection J N).isCovariantDerivativeOn (s := univ)).zero (mem_univ p.2)
  change (0, (leviCivitaConnection J N) 0 p.2 (tangentSpaceProdEquiv p v).2) = (0, 0)
  rw [hzero, zero_apply]

private theorem mgradient_affine_fst
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (a b : ℝ) (p : ℝ × N) :
    mgradient (𝓘(ℝ, ℝ).prod J) (fun q : ℝ × N ↦ a * q.1 + b) p =
      prodVectorField (constRealField a) (0 : (y : N) → TangentSpace J y) p := by
  apply ext_inner_right ℝ; intro v
  rw [inner_mgradient, inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField,
    Pi.zero_apply, inner_zero_left, add_zero]
  have hd_lin : HasDerivAt (fun r : ℝ ↦ a * r + b) a p.1 := by
    simpa [mul_one] using ((hasDerivAt_id p.1).const_mul a).add_const b
  have hfst : mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) Prod.fst p v =
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) p v).1 := by
    rw [mfderiv_fst, tangentSpaceProdEquiv_apply]; rfl
  change mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ((fun r : ℝ ↦ a * r + b) ∘ Prod.fst) p v = _
  rw [mfderiv_comp_apply p hd_lin.differentiableAt.mdifferentiableAt
    ((contMDiff_fst (n := ∞)).mdifferentiable (by simp) p), hfst]
  change mvfderiv 𝓘(ℝ, ℝ) (fun r : ℝ ↦ a * r + b) p.1 (tangentSpaceProdEquiv p v).1 = _
  rw [mvfderiv_eq_fderiv, hd_lin.hasFDerivAt.fderiv]
  simp only [constRealField, inner_tangentSpace_vectorSpace, RCLike.inner_apply, conj_trivial]
  change (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p v).1) * a =
    (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 (tangentSpaceProdEquiv p v).1) *
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1 ((tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).symm a))
  rw [ContinuousLinearEquiv.apply_symm_apply]

end ProductFieldHelpers

/-! ### 2. Weighted Riemannian measure splitting (`bakryEmeryRicci`) -/

section WeightedMeasureSplitting

/-- Naturality of the Bakry–Émery Ricci tensor under a local Riemannian isometry:
$\mathrm{Ric}_{f \circ \Phi}(p)(u, v) = \mathrm{Ric}_f(\Phi(p))(d\Phi_p u, d\Phi_p v)$. -/
theorem bakryEmeryRicci_comp_isLocalRiemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {Φ : M → N} (hΦ : IsLocalRiemannianIsometry I J Φ)
    {f : N → ℝ} {p : M} (hf : ContMDiffAt J 𝓘(ℝ) 2 f (Φ p))
    (u v : TangentSpace I p) :
    bakryEmeryRicci I (f ∘ Φ) p u v =
      bakryEmeryRicci J f (Φ p) (mfderiv I J Φ p u) (mfderiv I J Φ p v) := by
  rw [bakryEmeryRicci_apply, bakryEmeryRicci_apply, hΦ.ricciTensor_mfderiv p u v,
    hΦ.hessian_comp hf u v]

private theorem quad_nonneg_imp {A B : ℝ} (h : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t) :
    0 ≤ A ∧ B = 0 := by
  have hA : 0 ≤ A := by linarith [h 1, h (-1)]
  refine ⟨hA, sq_eq_zero_iff.mp ?_⟩
  have hpos : 0 < A + 1 := by linarith
  have hval := h (-B / (A + 1))
  have hsq : A * (-B / (A + 1)) ^ 2 + 2 * B * (-B / (A + 1)) =
      -(B ^ 2 * (A + 2)) / (A + 1) ^ 2 := by field_simp [hpos.ne']; ring
  rw [hsq] at hval
  have hmul := mul_nonneg hval (sq_nonneg (A + 1))
  have heq : -(B ^ 2 * (A + 2)) / (A + 1) ^ 2 * (A + 1) ^ 2 = -(B ^ 2 * (A + 2)) := by
    field_simp [hpos.ne']
  nlinarith [sq_nonneg B]

private theorem quadratic_of_second_deriv_eq_const {f₁ : ℝ → ℝ} {K : ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hd2 : ∀ r : ℝ, deriv (deriv f₁) r = K) :
    ∃ α β : ℝ, ∀ r : ℝ, f₁ r = (K / 2) * r ^ 2 + α * r + β := by
  set α := deriv f₁ 0
  have hf2 : ContDiff ℝ (1 + 1 : ℕ∞ω) f₁ := hf₁.of_le (by simp : (1 + 1 : ℕ∞ω) ≤ ∞)
  have hd_diff : Differentiable ℝ (deriv f₁) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2.differentiable one_ne_zero
  have hd1 : ∀ r : ℝ, deriv f₁ r = K * r + α := fun r ↦ by
    have hc := is_const_of_deriv_eq_zero (hd_diff.sub (differentiable_id.const_mul K))
      (fun s ↦ by
        have h2 : HasDerivAt (fun t : ℝ ↦ K * t) K s := by
          simpa [mul_one] using (hasDerivAt_id s).const_mul K
        exact ((hd_diff s).hasDerivAt.sub h2).deriv.trans (by rw [hd2 s, sub_self])) r 0
    change deriv f₁ r - K * r = deriv f₁ 0 - K * 0 at hc; linarith
  refine ⟨α, f₁ 0, fun r ↦ ?_⟩
  have hdiff : Differentiable ℝ (fun s : ℝ ↦ f₁ s - ((K / 2) * s ^ 2 + α * s)) :=
    (hf₁.differentiable (by simp)).sub
      (((differentiable_id.pow 2).const_mul (K / 2)).add (differentiable_id.const_mul α))
  have hder : ∀ s : ℝ, deriv (fun t : ℝ ↦ f₁ t - ((K / 2) * t ^ 2 + α * t)) s = 0 := fun s ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ (K / 2) * t ^ 2 + α * t) (K * s + α) s := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α s := by
        simpa [mul_one] using (hasDerivAt_id s).const_mul α
      convert (hsq.const_mul (K / 2)).add hlin using 1; ring
    exact ((hf₁.differentiable (by simp) s).hasDerivAt.sub h2).deriv.trans
      (by rw [hd1 s, sub_self])
  have hc := is_const_of_deriv_eq_zero hdiff hder r 0
  change f₁ r - ((K / 2) * r ^ 2 + α * r) = f₁ 0 - ((K / 2) * 0 ^ 2 + α * 0) at hc
  linarith [zero_pow two_ne_zero (M₀ := ℝ)]

section ProdHessianBlocks

private theorem contMDiff_prod_constRealField_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] :
    CMDiff ∞ (T% (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y))) :=
  contMDiff_prodVectorField (n := ∞)
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
    (contMDiff_zeroSection ℝ (TangentSpace J))

private theorem mvfderiv_prod_constRealField_one
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {g : ℝ × N → ℝ} {r : ℝ} {w : N}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) g (r, w)) :
    mvfderiv (𝓘(ℝ, ℝ).prod J) g (r, w)
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w)) =
      deriv (fun t : ℝ ↦ g (t, w)) r := by
  let γ : ℝ → ℝ × N := fun t ↦ (t, w)
  have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ r
      ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] TangentSpace J w)) :=
    (hasMFDerivAt_id r).prodMk (hasMFDerivAt_const w r)
  have hvel : curveVelocity (𝓘(ℝ, ℝ).prod J) γ r =
      prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w) := by
    apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).injective
    rw [curveVelocity_apply, hγ.mfderiv, tangentSpaceProdEquiv_apply,
      tangentSpaceProdEquiv_prodVectorField]
    rfl
  rw [← hvel]
  exact (hasDerivAt_comp_curve hg (hasMFDerivAt_curveVelocity hγ.mdifferentiableAt)).deriv.symm

private theorem mdifferentiableAt_deriv_fst
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
    {g : ℝ × N → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g) (p : ℝ × N) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ)
      (fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1) p := by
  let E_r := prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y)
  have hfun : (fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1) =
      fun q ↦ mvfderiv (𝓘(ℝ, ℝ).prod J) g q (E_r q) :=
    funext fun ⟨t, y⟩ ↦ (mvfderiv_prod_constRealField_one
      (hg.mdifferentiable (by simp) (t, y))).symm
  rw [hfun]
  let _ : IsManifold (𝓘(ℝ, ℝ).prod J) (minSmoothness ℝ 2) (ℝ × N) :=
    IsManifold.of_le (n := ∞) (by simp)
  exact TauCeti.mdifferentiableAt_mvfderiv_apply (hg p) (by simp)
    ((contMDiff_prod_constRealField_one (J := J) (N := N)).mdifferentiable (by simp) p)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private theorem hessian_prod_real_apply_constRealField_one {g : ℝ × N → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g) (p : ℝ × N)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod J) p) :
    hessian (𝓘(ℝ, ℝ).prod J) g p u
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) p) =
      mvfderiv (𝓘(ℝ, ℝ).prod J) (fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1) p u := by
  let E_r := prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y)
  have hsub := hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, ℝ).prod J) p
    (hg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞) p) (FiberBundle.extend (ℝ × F) u) E_r
    ((contMDiff_prod_constRealField_one (J := J) (N := N)).mdifferentiable (by simp) p)
  simp only [FiberBundle.extend_apply_self] at hsub
  rw [leviCivitaConnection_prod_constRealField_zero, map_zero, sub_zero] at hsub
  have hfun : (fun q : ℝ × N ↦ mvfderiv (𝓘(ℝ, ℝ).prod J) g q (E_r q)) =
      fun q : ℝ × N ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1 :=
    funext fun ⟨r, w⟩ ↦ mvfderiv_prod_constRealField_one (hg.mdifferentiable (by simp) (r, w))
  rw [hsub, hfun]

private theorem hessian_prod_real_fst_fst {g : ℝ × N → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g) (r : ℝ) (w : N) :
    hessian (𝓘(ℝ, ℝ).prod J) g (r, w)
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w))
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w)) =
      deriv (deriv (fun t : ℝ ↦ g (t, w))) r := by
  rw [hessian_prod_real_apply_constRealField_one hg (r, w),
    mvfderiv_prod_constRealField_one (mdifferentiableAt_deriv_fst hg (r, w))]

private theorem hessian_prod_real_snd_fst {g : ℝ × N → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g) (r : ℝ) (w : N) (v : TangentSpace J w) :
    hessian (𝓘(ℝ, ℝ).prod J) g (r, w)
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v))
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w)) =
      mvfderiv J (fun y : N ↦ deriv (fun t : ℝ ↦ g (t, y)) r) w v := by
  rw [hessian_prod_real_apply_constRealField_one hg (r, w)]
  let h : ℝ × N → ℝ := fun q ↦ deriv (fun t : ℝ ↦ g (t, q.2)) q.1
  let ι : N → ℝ × N := fun y ↦ (r, y)
  have hι : HasMFDerivAt J (𝓘(ℝ, ℝ).prod J) ι w
      ((0 : TangentSpace J w →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) r).prod (ContinuousLinearMap.id ℝ _)) :=
    (hasMFDerivAt_const r w).prodMk (hasMFDerivAt_id w)
  have hvec : mfderiv J (𝓘(ℝ, ℝ).prod J) ι w v = (tangentSpaceProdEquiv (r, w)).symm (0, v) := by
    rw [hι.mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
  change mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) h (r, w) _ = mfderiv J 𝓘(ℝ) (h ∘ ι) w v
  rw [← hvec]
  exact (mfderiv_comp_apply w (mdifferentiableAt_deriv_fst hg (r, w)) hι.mdifferentiableAt v).symm

private theorem hessian_prod_real_snd_snd {g : ℝ × N → ℝ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g) (r : ℝ) (w : N) (v : TangentSpace J w) :
    hessian (𝓘(ℝ, ℝ).prod J) g (r, w)
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v))
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v)) =
      hessian J (fun y : N ↦ g (r, y)) w v v := by
  let W : (y : N) → TangentSpace J y := FiberBundle.extend F v
  have hW_diff : MDiffAt (T% W) w := FiberBundle.mdifferentiableAt_extend J F v
  have hZ_diff : MDiffAt (T% (0 : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t)) r :=
    (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) (n := 1)).mdifferentiable one_ne_zero r
  let W_prod := prodVectorField (0 : (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t) W
  have hWp_diff : MDiffAt (T% W_prod) (r, w) := mdifferentiableAt_prodVectorField hZ_diff hW_diff
  have hWp_at : W_prod (r, w) = (tangentSpaceProdEquiv (r, w)).symm (0, v) := by
    apply (tangentSpaceProdEquiv (r, w)).injective
    rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]; simp [W]
  let ι : N → ℝ × N := fun y ↦ (r, y)
  have hι_at : ∀ y : N, HasMFDerivAt J (𝓘(ℝ, ℝ).prod J) ι y
      ((0 : TangentSpace J y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) r).prod (ContinuousLinearMap.id ℝ _)) :=
    fun y ↦ (hasMFDerivAt_const r y).prodMk (hasMFDerivAt_id y)
  have hι_vec : ∀ (y : N) (u : TangentSpace J y),
      mfderiv J (𝓘(ℝ, ℝ).prod J) ι y u = (tangentSpaceProdEquiv (r, y)).symm (0, u) := fun y u ↦ by
    rw [(hι_at y).mfderiv, tangentSpaceProdEquiv_symm_apply]; rfl
  have hgr_sm : ContMDiff J 𝓘(ℝ) ∞ (g ∘ ι) := hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hsub_prod := hessian_apply_eq_mvfderiv_sub (I := 𝓘(ℝ, ℝ).prod J) (r, w)
    (hg.of_le (by simp : (2 : ℕ∞ω) ≤ ∞) (r, w)) W_prod W_prod hWp_diff
  have hsub_N := hessian_apply_eq_mvfderiv_sub (I := J) w
    (hgr_sm.of_le (by simp : (2 : ℕ∞ω) ≤ ∞) w) W W hW_diff
  rw [hWp_at] at hsub_prod; simp only [W, FiberBundle.extend_apply_self] at hsub_N
  have hcov_eq : (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N)) W_prod (r, w) (W_prod (r, w)) =
      mfderiv J (𝓘(ℝ, ℝ).prod J) ι w ((leviCivitaConnection J N) W w (W w)) := by
    rw [hι_vec w]; apply (tangentSpaceProdEquiv (r, w)).injective
    rw [leviCivitaConnection_prodVectorField hZ_diff hW_diff,
      tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]
    have hzero := ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).isCovariantDerivativeOn (s := univ)).zero
      (mem_univ r)
    change ((leviCivitaConnection 𝓘(ℝ, ℝ) ℝ) 0 r 0, _) = (0, _); rw [hzero, zero_apply]
  have hterm2 : mvfderiv (𝓘(ℝ, ℝ).prod J) g (r, w)
      ((leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N)) W_prod (r, w) (W_prod (r, w))) =
      mvfderiv J (g ∘ ι) w ((leviCivitaConnection J N) W w v) := by
    rw [hcov_eq, show W w = v from FiberBundle.extend_apply_self F v]
    exact (mfderiv_comp_apply w (hg.mdifferentiable (by simp) (r, w))
      (hι_at w).mdifferentiableAt ((leviCivitaConnection J N) W w v)).symm
  have hdg_comp : (fun q ↦ mvfderiv (𝓘(ℝ, ℝ).prod J) g q (W_prod q)) ∘ ι =
      fun y ↦ mvfderiv J (g ∘ ι) y (W y) := funext fun y ↦ by
    have hWy : W_prod (r, y) = mfderiv J (𝓘(ℝ, ℝ).prod J) ι y (W y) := by
      rw [hι_vec y]; apply (tangentSpaceProdEquiv (r, y)).injective
      rw [tangentSpaceProdEquiv_prodVectorField, ContinuousLinearEquiv.apply_symm_apply]; rfl
    change mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) g (r, y) (W_prod (r, y)) =
      mfderiv J 𝓘(ℝ) (g ∘ ι) y (W y)
    rw [hWy, mfderiv_comp_apply y (hg.mdifferentiable (by simp) (r, y))
      (hι_at y).mdifferentiableAt (W y)]
  have hterm1 : mvfderiv (𝓘(ℝ, ℝ).prod J) (fun q ↦ mvfderiv (𝓘(ℝ, ℝ).prod J) g q (W_prod q))
      (r, w) (W_prod (r, w)) = mvfderiv J (fun y ↦ mvfderiv J (g ∘ ι) y (W y)) w v := by
    rw [← hdg_comp, hWp_at, ← hι_vec w v]
    let _ : IsManifold (𝓘(ℝ, ℝ).prod J) (minSmoothness ℝ 2) (ℝ × N) :=
      IsManifold.of_le (n := ∞) (by simp)
    change mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) _ (r, w) _ = mfderiv J 𝓘(ℝ) _ w v
    exact (mfderiv_comp_apply w (TauCeti.mdifferentiableAt_mvfderiv_apply (hg (r, w)) (by simp)
      hWp_diff) (hι_at w).mdifferentiableAt v).symm
  rw [hWp_at] at hterm1 hterm2
  rw [hsub_prod, hterm1, hterm2]
  exact hsub_N.symm

end ProdHessianBlocks

private theorem bakryEmeryRicci_prod_blocks
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {K : ℝ} {g : ℝ × N → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ) ∞ g)
    (hRic : ∀ (p : ℝ × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod J) p),
      K * inner ℝ u u ≤ bakryEmeryRicci (𝓘(ℝ, ℝ).prod J) g p u u)
    (hEq : ∀ p : ℝ × N, bakryEmeryRicci (𝓘(ℝ, ℝ).prod J) g p
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) p)
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) p) = K)
    (r : ℝ) (w : N) (v : TangentSpace J w) :
    hessian (𝓘(ℝ, ℝ).prod J) g (r, w)
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w))
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w)) = K ∧
    hessian (𝓘(ℝ, ℝ).prod J) g (r, w)
      (prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y) (r, w))
      ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v)) = 0 ∧
    K * inner ℝ v v ≤ (leviCivitaConnection J N).ricciTensor w v v +
      hessian (𝓘(ℝ, ℝ).prod J) g (r, w)
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v))
        ((tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (r, w)).symm (0, v)) := by
  let E_r := prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace J y)
  set p : ℝ × N := (r, w)
  set u_v : TangentSpace (𝓘(ℝ, ℝ).prod J) p := (tangentSpaceProdEquiv p).symm (0, v)
  have hEr_inner : inner ℝ (E_r p) (E_r p) = 1 := by
    rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
      inner_zero_left, add_zero, inner_tangentSpace_vectorSpace]
    simp [constRealField, NormedSpace.fromTangentSpace]
  have hRic_R : ∀ (t : ℝ) (s₁ s₂ : TangentSpace 𝓘(ℝ, ℝ) t),
      (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor t s₁ s₂ = 0 := fun t s₁ s₂ ↦ by
    rw [(leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor_eq_zero_of_finrank_le_one t (by simp)]; rfl
  have hRic_Er_left : ∀ u : TangentSpace (𝓘(ℝ, ℝ).prod J) p,
      (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N)).ricciTensor p (E_r p) u = 0 := fun u ↦ by
    rw [ricciTensor_leviCivitaConnection_prod, tangentSpaceProdEquiv_prodVectorField, hRic_R,
      zero_add, Pi.zero_apply, map_zero, LinearMap.zero_apply]
  have hEq_p : bakryEmeryRicci (𝓘(ℝ, ℝ).prod J) g p (E_r p) (E_r p) = K := hEq p
  have hH_rr : hessian (𝓘(ℝ, ℝ).prod J) g p (E_r p) (E_r p) = K := by
    have h := hEq_p; rw [bakryEmeryRicci_apply, hRic_Er_left (E_r p), zero_add] at h; exact h
  have hu_orth : inner ℝ (E_r p) u_v = 0 := by
    rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField,
      ContinuousLinearEquiv.apply_symm_apply]; simp
  have hu_orth' : inner ℝ u_v (E_r p) = 0 := by rw [real_inner_comm, hu_orth]
  have hu_inner : inner ℝ u_v u_v = inner ℝ v v := by
    rw [inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply]; simp
  have hu_ric : (leviCivitaConnection (𝓘(ℝ, ℝ).prod J) (ℝ × N)).ricciTensor p u_v u_v =
      (leviCivitaConnection J N).ricciTensor w v v := by
    rw [ricciTensor_leviCivitaConnection_prod, ContinuousLinearEquiv.apply_symm_apply]
    dsimp only [p]; simp
  have hBE_sym := bakryEmeryRicci_comm (hg.of_le (by simp) p) u_v (E_r p)
  have hBE_cross : bakryEmeryRicci (𝓘(ℝ, ℝ).prod J) g p (E_r p) u_v =
      hessian (𝓘(ℝ, ℝ).prod J) g p (E_r p) u_v := by
    rw [bakryEmeryRicci_apply, hRic_Er_left u_v, zero_add]
  have hBE_vv : bakryEmeryRicci (𝓘(ℝ, ℝ).prod J) g p u_v u_v =
      (leviCivitaConnection J N).ricciTensor w v v + hessian (𝓘(ℝ, ℝ).prod J) g p u_v u_v := by
    rw [bakryEmeryRicci_apply, hu_ric]
  have hquad : ∀ lam : ℝ, 0 ≤ ((leviCivitaConnection J N).ricciTensor w v v +
      hessian (𝓘(ℝ, ℝ).prod J) g p u_v u_v - K * inner ℝ v v) * lam ^ 2 +
      2 * (hessian (𝓘(ℝ, ℝ).prod J) g p (E_r p) u_v) * lam := fun lam ↦ by
    have h := hRic p (E_r p + lam • u_v)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hEr_inner, hu_orth, hu_orth', hu_inner, hEq_p, hBE_sym, hBE_cross, hBE_vv] at h
    nlinarith
  obtain ⟨hA, hB⟩ := quad_nonneg_imp hquad
  exact ⟨hH_rr, hB, by linarith⟩

/-- **Weighted Bakry–Émery Riemannian measure splitting**:
on a complete, connected, Hausdorff, smooth, boundaryless $(n + 1)$-dimensional Riemannian
manifold $(M, g)$ with smooth potential $f : M \to \mathbb{R}$ satisfying
$\mathrm{Ric}_f \ge K g$, if $\varphi : M \to \mathbb{R}$ is smooth, non-constant, satisfies
$\mathrm{Hess}\,\varphi \equiv 0$, and saturates $\mathrm{Ric}_f(\nabla\varphi, \nabla\varphi)
= K \|\nabla\varphi\|^2$ everywhere, then $(M, g)$ splits smoothly and isometrically as
$\mathbb{R} \times N$ via $\Phi : \mathbb{R} \times N \xrightarrow{\sim} M$ ($N$ complete and
connected), and there exist smooth $f_1 : \mathbb{R} \to \mathbb{R}$ and $f_2 : N \to \mathbb{R}$
with $f(\Phi(r, w)) = f_1(r) + f_2(w)$, $f_1'' \equiv K$ (quadratic),
$\mathrm{Ric}_{f_2}^N \ge K g_N$, and $\varphi(\Phi(r, w)) = a r + b$ ($a \neq 0$). -/
theorem weighted_splitting_of_hessian_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {f : M → ℝ} (hf_sm : ContMDiff I 𝓘(ℝ) ∞ f) (K : ℝ)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      K * inner ℝ v v ≤ bakryEmeryRicci I f x v v)
    {φ : M → ℝ} (hφ_sm : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_nc : ∃ x y : M, φ x ≠ φ y)
    (hφ_hess : ∀ (x : M) (u v : TangentSpace I x), hessian I φ x u v = 0)
    (hEq : ∀ x : M, bakryEmeryRicci I f x (mgradient I φ x) (mgradient I φ x) =
      K * inner ℝ (mgradient I φ x) (mgradient I φ x)) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M)
      (f₁ : ℝ → ℝ) (f₂ : N → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f₂ ∧
      (∀ (r : ℝ) (w : N), f (Φ (r, w)) = f₁ r + f₂ w) ∧
      (∀ (r : ℝ) (w : N), Real.exp (-f (Φ (r, w))) = Real.exp (-f₁ r) * Real.exp (-f₂ w)) ∧
      (ContDiff ℝ ∞ f₁ ∧ (∀ r : ℝ, deriv (deriv f₁) r = K) ∧
        ∃ α β : ℝ, ∀ r : ℝ, f₁ r = (K / 2) * r ^ 2 + α * r + β) ∧
      (∀ (w : N) (v : TangentSpace (𝓡 n) w),
        K * inner ℝ v v ≤ bakryEmeryRicci (𝓡 n) f₂ w v v) ∧
      (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
      (∃ a b : ℝ, a ≠ 0 ∧ ∀ (r : ℝ) (w : N), φ (Φ (r, w)) = a * r + b) := by
  obtain ⟨N, _, _, hT2N, hConnN, hManN, _, _, Φ, hcomp_N, a, b, ha_ne, hφ_Φ⟩ :=
    isometric_splitting_of_hessian_eq_zero hdim hcomp hφ_sm hφ_nc hφ_hess
  let F : ℝ × N → ℝ := f ∘ Φ
  have hF_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ) ∞ F := hf_sm.comp Φ.contMDiff
  have hRic_prod : ∀ (p : ℝ × N) (u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p),
      K * inner ℝ u u ≤ bakryEmeryRicci (𝓘(ℝ, ℝ).prod (𝓡 n)) F p u u := fun p u ↦ by
    rw [bakryEmeryRicci_comp_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry
        ((hf_sm.of_le (by simp)) (Φ p)) u u, ← Φ.inner_mfderiv p u u]
    exact hRic (Φ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ p u)
  let E_r := prodVectorField (constRealField 1) (0 : (y : N) → TangentSpace (𝓡 n) y)
  have hEr_inner : ∀ p : ℝ × N, inner ℝ (E_r p) (E_r p) = 1 := fun p ↦ by
    rw [inner_tangentSpace_prod, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply,
      inner_zero_left, add_zero, inner_tangentSpace_vectorSpace]
    simp [constRealField, NormedSpace.fromTangentSpace]
  have hgrad_φ : ∀ p : ℝ × N, mgradient (𝓘(ℝ, ℝ).prod (𝓡 n)) (φ ∘ Φ) p = a • E_r p := fun p ↦ by
    rw [show φ ∘ Φ = fun q : ℝ × N ↦ a * q.1 + b from funext fun ⟨r, w⟩ ↦ hφ_Φ r w,
      mgradient_affine_fst a b p]
    apply (tangentSpaceProdEquiv p).injective
    rw [map_smul, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField,
      Prod.smul_mk, Pi.zero_apply, smul_zero]
    congr 1; apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) p.1).injective; simp [constRealField]
  have hEq_Er : ∀ p : ℝ × N,
      bakryEmeryRicci (𝓘(ℝ, ℝ).prod (𝓡 n)) F p (E_r p) (E_r p) = K := fun p ↦ by
    have hmf_grad : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) I Φ p (a • E_r p) = mgradient I φ (Φ p) := by
      rw [← hgrad_φ p]
      exact Φ.isLocalRiemannianIsometry.mfderiv_mgradient_comp (hφ_sm.mdifferentiable (by simp) _)
    have h1 := hEq (Φ p)
    rw [← hmf_grad, ← bakryEmeryRicci_comp_isLocalRiemannianIsometry Φ.isLocalRiemannianIsometry
        ((hf_sm.of_le (by simp)) (Φ p)), Φ.inner_mfderiv p] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, real_inner_smul_left,
      real_inner_smul_right, hEr_inner p, mul_one] at h1
    exact mul_left_cancel₀ (mul_ne_zero ha_ne ha_ne) (by linarith)
  have hblocks := bakryEmeryRicci_prod_blocks hF_sm hRic_prod hEq_Er
  obtain ⟨w₀⟩ := hConnN.toNonempty
  have hderiv_const_N : ∀ (r : ℝ) (w : N),
      deriv (fun t : ℝ ↦ F (t, w)) r = deriv (fun t : ℝ ↦ F (t, w₀)) r := fun r w ↦ by
    let g_r : N → ℝ := fun y ↦ deriv (fun t : ℝ ↦ F (t, y)) r
    have hslice : ContMDiff (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ (fun y : N ↦ (r, y)) :=
      contMDiff_const.prodMk contMDiff_id
    have hg_diff : MDifferentiable (𝓡 n) 𝓘(ℝ) g_r := fun y ↦
      (mdifferentiableAt_deriv_fst hF_sm (r, y)).comp y (hslice.mdifferentiable (by simp) y)
    have hg_mf : ∀ y : N, mfderiv (𝓡 n) 𝓘(ℝ) g_r y = 0 := fun y ↦ by
      ext v; change mvfderiv (𝓡 n) g_r y v = 0
      rw [← hessian_prod_real_snd_fst hF_sm r y v,
        hessian_symm (r, y) (hF_sm.of_le (by simp) (r, y))]
      exact (hblocks r y v).2.1
    exact hg_diff.apply_eq_of_mfderiv_eq_zero hg_mf w w₀
  let f₁ : ℝ → ℝ := fun r ↦ F (r, w₀)
  let f₂ : N → ℝ := fun w ↦ F (0, w) - F (0, w₀)
  have hf₁_sm : ContDiff ℝ ∞ f₁ := by
    rw [← contMDiff_iff_contDiff]; exact hF_sm.comp (contMDiff_id.prodMk contMDiff_const)
  have hf₂_sm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f₂ :=
    (hF_sm.comp (contMDiff_const.prodMk contMDiff_id)).sub contMDiff_const
  have hsplit : ∀ (r : ℝ) (w : N), f (Φ (r, w)) = f₁ r + f₂ w := fun r w ↦ by
    have hd_w : ContDiff ℝ ∞ (fun t : ℝ ↦ F (t, w)) := by
      rw [← contMDiff_iff_contDiff]; exact hF_sm.comp (contMDiff_id.prodMk contMDiff_const)
    have hc := is_const_of_deriv_eq_zero
      ((hd_w.differentiable (by simp)).sub (hf₁_sm.differentiable (by simp)))
      (fun t ↦ by
        rw [((hd_w.differentiable (by simp) t).hasDerivAt.sub
          (hf₁_sm.differentiable (by simp) t).hasDerivAt).deriv, hderiv_const_N t w, sub_self]) r 0
    change F (r, w) - F (r, w₀) = F (0, w) - F (0, w₀) at hc
    change F (r, w) = F (r, w₀) + (F (0, w) - F (0, w₀)); linarith
  have hf₁_d2 : ∀ r : ℝ, deriv (deriv f₁) r = K := fun r ↦ by
    rw [← hessian_prod_real_fst_fst hF_sm r w₀]
    exact (hblocks r w₀ (0 : TangentSpace (𝓡 n) w₀)).1
  have hRic_N : ∀ (w : N) (v : TangentSpace (𝓡 n) w),
      K * inner ℝ v v ≤ bakryEmeryRicci (𝓡 n) f₂ w v v := fun w v ↦ by
    have h := (hblocks 0 w v).2.2
    rw [hessian_prod_real_snd_snd hF_sm 0 w v] at h
    let g0 : N → ℝ := fun y ↦ F (0, y)
    have hg0 : ContMDiff (𝓡 n) 𝓘(ℝ) 2 g0 :=
      (hF_sm.comp (contMDiff_const.prodMk contMDiff_id :
        ContMDiff (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ _)).of_le (by simp)
    have hf₂_hess : hessian (𝓡 n) f₂ w v v = hessian (𝓡 n) g0 w v v := by
      have heq : f₂ = g0 + fun _ : N ↦ -F (0, w₀) := funext fun y ↦ sub_eq_add_neg _ _
      rw [heq, hessian_add (𝓡 n) hg0 contMDiff_const, hessian_const, add_zero]
    rw [bakryEmeryRicci_apply, hf₂_hess]; exact h
  exact ⟨N, inferInstance, inferInstance, hT2N, hConnN, hManN, inferInstance, inferInstance,
    Φ, f₁, f₂, hf₂_sm, hsplit, fun r w ↦ by rw [hsplit r w, neg_add, Real.exp_add],
    ⟨hf₁_sm, hf₁_d2, quadratic_of_second_deriv_eq_const hf₁_sm hf₁_d2⟩,
    hRic_N, hcomp_N, ⟨a, b, ha_ne, hφ_Φ⟩⟩

end WeightedMeasureSplitting

/-! ### 3. Concrete weighted Bakry–Émery witnesses -/

section WeightedWitnesses

/-- Positive witness on `ℝ`: for every $K \in \mathbb{R}$, the quadratic potential
$f(r) = \frac{K}{2} r^2$ is smooth and satisfies
$\mathrm{Ric}_f(r)(u, v) = K \langle u, v \rangle$ everywhere; in particular it satisfies both the
lower bound $\mathrm{Ric}_f \ge K g$ and exact saturation along the parallel gradient
$\nabla\mathrm{id}$. -/
theorem bakryEmeryRicci_quadratic_real_eq (K : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun r : ℝ ↦ (K / 2) * r ^ 2) ∧
    (∀ (r : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) r),
      bakryEmeryRicci 𝓘(ℝ, ℝ) (fun t : ℝ ↦ (K / 2) * t ^ 2) r u v = K * inner ℝ u v) ∧
    (∀ r : ℝ,
      bakryEmeryRicci 𝓘(ℝ, ℝ) (fun t : ℝ ↦ (K / 2) * t ^ 2) r
        (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) r) (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) r) =
      K * inner ℝ (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) r) (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) r)) := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun r : ℝ ↦ (K / 2) * r ^ 2) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_id.pow 2))
  have hgrad : mgradient 𝓘(ℝ, ℝ) (fun t : ℝ ↦ (K / 2) * t ^ 2) =
      fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (K * t) := funext fun t ↦ by
    apply ext_inner_right ℝ; intro w
    have hd : HasDerivAt (fun s : ℝ ↦ (K / 2) * s ^ 2) (K * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul (K / 2) using 1; ring
    rw [inner_mgradient, mvfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    simp [inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace]
  have hBE : ∀ (r : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) r),
      bakryEmeryRicci 𝓘(ℝ, ℝ) (fun t : ℝ ↦ (K / 2) * t ^ 2) r u v = K * inner ℝ u v := by
    intro r u v
    have hRic : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor r u v = 0 := by
      rw [(leviCivitaConnection 𝓘(ℝ, ℝ) ℝ).ricciTensor_eq_zero_of_finrank_le_one r (by simp)]; rfl
    rw [bakryEmeryRicci_apply, hRic, zero_add, hessian_def, hgrad]
    have hcov : (leviCivitaConnection 𝓘(ℝ, ℝ) ℝ)
        (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (K * t)) r u = K • u := by
      apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).injective
      have hu : u = (tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm (tangentSpaceCastModel 𝓘(ℝ, ℝ) r u) :=
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ) r).symm_apply_apply u).symm
      have hd : HasDerivAt (fun t : ℝ ↦ K * t) K r := by
        simpa [mul_one] using (hasDerivAt_id r).const_mul K
      have hV : (fun t : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) t).symm (K * t)) =
          (fun t : ℝ ↦ (K * t : ℝ)) := rfl
      rw [hu, hV, leviCivitaConnection_eq_fderiv_model_space (V := fun t : ℝ ↦ (K * t : ℝ))
        hd.differentiableAt, hd.hasFDerivAt.fderiv]
      simp [map_smul, mul_comm]
    rw [hcov, real_inner_smul_left]
  exact ⟨hsm, hBE, fun r ↦ hBE r _ _⟩

/-- Negative sharpness witness on `ℝ`: for $f(r) = r^2$ and $K = 0$, the Bakry–Émery lower bound
$\mathrm{Ric}_f \ge 0$ holds everywhere and $\mathrm{Hess}\,\mathrm{id} \equiv 0$, yet saturation
$\mathrm{Ric}_f(\nabla\mathrm{id}, \nabla\mathrm{id}) = 0$ fails (its value is $2$). -/
theorem not_bakryEmeryRicci_sq_real_zero_saturation :
    (∀ (r : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) r),
      (0 : ℝ) * inner ℝ u u ≤ bakryEmeryRicci 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t ^ 2) r u u) ∧
    ¬ (∀ r : ℝ,
      bakryEmeryRicci 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t ^ 2) r
        (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) r) (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) r) =
      (0 : ℝ) * inner ℝ (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) r) (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) r)) := by
  have hfun : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ ((2 : ℝ) / 2) * t ^ 2 := by
    ext t; ring
  have hBE := (bakryEmeryRicci_quadratic_real_eq 2).2.1
  rw [hfun]
  refine ⟨fun r u ↦ ?_, fun hsat ↦ ?_⟩
  · rw [hBE r u u, zero_mul]
    exact mul_nonneg (by norm_num) real_inner_self_nonneg
  have h0 := hsat 0
  rw [hBE 0, zero_mul] at h0
  have hgrad0 : mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 = constRealField 1 0 := by
    apply ext_inner_right ℝ; intro w
    rw [inner_mgradient, mvfderiv_eq_fderiv, fderiv_id]
    simp [constRealField, inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace]
  have hnorm :
      inner ℝ (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0) (mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0) = 1 := by
    rw [hgrad0, inner_tangentSpace_vectorSpace]
    simp [constRealField, NormedSpace.fromTangentSpace]
  rw [hnorm] at h0; norm_num at h0

end WeightedWitnesses

end TauCeti.Manifold

end
