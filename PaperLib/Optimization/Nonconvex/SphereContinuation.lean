/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Nonconvex.RiemannianNewton.SphereCalculus

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Implicit Function Continuation and Critical-Curve Uniqueness on $S^n$

Local and global critical-point continuation theory on the round unit $n$-sphere $S^n \subset E$:

1. **Local Implicit Function continuation (`PaperLib.Optimization`)**:
   `PaperLib.Optimization.exists_local_sphere_critical_branch_of_bijective_mhessianOp` proves that
   if $H : E \to \mathbb{R} \to \mathbb{R}$ is $C^k$ ($k \ge 2$) and $p_0 \in S^n$ is a critical
   point of $H(\cdot, \lambda_0)|_{S^n}$ with bijective Riemannian Hessian operator `mhessianOp`,
   then there exists a locally unique $C^{k-1}$ critical curve `p : ℝ → Metric.sphere (0 : E) 1`
   through `p lam₀ = p₀` whose velocity `pDot` satisfies the Riemannian Newton continuation
   equation.
2. **Extrinsic Lipschitz variation along spherical curves (`PaperLib.Optimization`)**:
   `PaperLib.Optimization.dist_sphere_le_of_norm_hasDerivWithin_coe_le`,
   `PaperLib.Optimization.dist_sphere_le_of_norm_derivWithin_coe_le`, and
   `PaperLib.Optimization.dist_sphere_le_of_norm_deriv_coe_le` establish chordal distance bounds
   `dist (p t₁) (p t₂) ≤ L * |t₁ - t₂|` on convex parameter domains in $\mathbb{R}$.
3. **Global uniqueness, regularity, and quantitative stability (`PaperLib.Optimization`)**:
   `PaperLib.Optimization.hasDerivWithinAt_critical_curve_of_bijective_mhessianOp` upgrades any
   continuous nondegenerate critical curve to within-set differentiability governed by the
   Riemannian Newton continuation equation;
   `PaperLib.Optimization.eqOn_of_isPreconnected_critical_curve_of_bijective_mhessianOp`
   and `PaperLib.Optimization.eq_of_continuous_critical_curve_of_bijective_mhessianOp` prove global
   uniqueness over preconnected sets and `Set.Icc a b`; and
   `PaperLib.Optimization.dist_critical_curve_le_of_norm_mhessianOp_ge` derives the
   `(M / α)`-Lipschitz stability bound under uniform Hessian coercivity.
4. **Concrete witnesses on $S^1$ (`PaperLib.Optimization`)**:
   nondegenerate branch and degenerate critical-point witnesses on $S^1$, verified as private Lean
   theorems in this module.

## Main declarations

- `PaperLib.Optimization.exists_local_sphere_critical_branch_of_bijective_mhessianOp`
- `PaperLib.Optimization.dist_sphere_le_of_norm_hasDerivWithin_coe_le`
- `PaperLib.Optimization.dist_sphere_le_of_norm_derivWithin_coe_le`
- `PaperLib.Optimization.dist_sphere_le_of_norm_deriv_coe_le`
- `PaperLib.Optimization.hasDerivWithinAt_critical_curve_of_bijective_mhessianOp`
- `PaperLib.Optimization.eqOn_of_isPreconnected_critical_curve_of_bijective_mhessianOp`
- `PaperLib.Optimization.eq_of_continuous_critical_curve_of_bijective_mhessianOp`
- `PaperLib.Optimization.dist_critical_curve_le_of_norm_mhessianOp_ge`
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### 1. Local Implicit Function Continuation on `S^n` -/

private lemma sub_one_props_of_two_le {k : ℕ∞ω} (hk : 2 ≤ k) :
    1 ≤ k - 1 ∧ (k - 1) + 1 = k := by
  induction k using WithTop.recTopCoe with
  | top => exact ⟨le_top, rfl⟩
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact ⟨WithTop.coe_le_coe.mpr le_top, rfl⟩
    | coe r =>
      have hr : 2 ≤ r := Nat.cast_le.mp hk
      have h1 : (1 : ℕ) ≤ r - 1 := by omega
      have h2 : (r - 1) + 1 = r := by omega
      exact ⟨Nat.cast_le.mpr h1, by exact_mod_cast h2⟩

private def precompInlCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
      map_add' := fun φ₁ φ₂ ↦ by ext v; simp
      map_smul' := fun c φ ↦ by ext v; simp }
    1 fun φ ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
      calc ‖φ (v, 0)‖ ≤ ‖φ‖ * ‖(v, (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm φ (v, 0)
        _ = ‖φ‖ * ‖v‖ := by simp

private lemma contMDiffAt_sphere_of_contDiffAt_coe
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    {m : ℕ∞ω} {p : ℝ → Metric.sphere (0 : E) 1} {lam₀ : ℝ}
    (hp : ContDiffAt ℝ m (Subtype.val ∘ p) lam₀) :
    ContMDiffAt 𝓘(ℝ) (𝓡 n) m p lam₀ := by
  let U₀ : TopologicalSpace.Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let p₀ : ℝ → U₀ := fun lam ↦ ⟨(p lam : E), ne_zero_of_mem_sphere one_ne_zero (p lam)⟩
  have hp₀_md : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E) m p₀ lam₀ :=
    (TauCeti.ContMDiffAt.subtypeVal_comp_iff U₀ p₀ lam₀).mp hp.contMDiffAt
  let normSphere : U₀ → Metric.sphere (0 : E) 1 := fun x ↦
    ⟨NormedSpace.normalize (x : E), mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize_eq_one_iff.mpr x.2)⟩
  have hnorm_md : ContMDiff 𝓘(ℝ, E) (𝓡 n) m normSphere := TauCeti.contMDiff_normalize_sphere
  have hcomp : normSphere ∘ p₀ = p := by
    ext lam
    exact NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (p lam))
  rw [← hcomp]
  exact (hnorm_md (p₀ lam₀)).comp lam₀ hp₀_md

section KKTHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def sliceGradient (H : E → ℝ → ℝ) (z : E × ℝ) : E :=
  (InnerProductSpace.toDual ℝ E).symm (precompInlCLM E (fderiv ℝ (Function.uncurry H) z))

private def sphereKKTMap (H : E → ℝ → ℝ) (w : ℝ × (E × ℝ)) : E × ℝ :=
  (sliceGradient H (w.2.1, w.1) - w.2.2 • w.2.1, (1 / 2 : ℝ) * (inner ℝ w.2.1 w.2.1 - 1))

private def sphereKKTLin (A₀ : E →L[ℝ] E) (p₀ : E) (μ₀ : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  { toFun := fun δ ↦ (A₀ δ.1 - μ₀ • δ.1 - δ.2 • p₀, inner ℝ p₀ δ.1)
    map_add' := fun δ₁ δ₂ ↦ by
      ext
      · simp [map_add, add_smul, smul_add]; abel
      · simp [inner_add_right]
    map_smul' := fun c δ ↦ by
      ext
      · simp [map_smul, smul_sub, smul_smul]; module
      · simp [real_inner_smul_right] }

private lemma contDiff_sliceGradient_and_eq
    {k : ℕ∞ω} (hk : 2 ≤ k) {H : E → ℝ → ℝ} (hH : ContDiff ℝ k (Function.uncurry H)) :
    ContDiff ℝ (k - 1) (sliceGradient H) ∧
      ∀ (x : E) (lam : ℝ), sliceGradient H (x, lam) = gradient (fun y ↦ H y lam) x := by
  obtain ⟨-, hmk⟩ := sub_one_props_of_two_le hk
  have hfd : ContDiff ℝ (k - 1) (fderiv ℝ (Function.uncurry H)) :=
    hH.fderiv_right (m := k - 1) hmk.le
  have hpre : ContDiff ℝ (k - 1)
      (fun z : E × ℝ ↦ precompInlCLM E (fderiv ℝ (Function.uncurry H) z)) := by
    change ContDiff ℝ (k - 1)
      (fun z : E × ℝ ↦ (fderiv ℝ (Function.uncurry H) z).comp (ContinuousLinearMap.inl ℝ E ℝ))
    exact hfd.clm_comp contDiff_const
  have hdual_clm : ContDiff ℝ (k - 1)
      (⇑(InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv) :=
    ContinuousLinearMap.contDiff _
  have hcd : ContDiff ℝ (k - 1) (sliceGradient H) := hdual_clm.comp hpre
  have hH_diff : Differentiable ℝ (Function.uncurry H) :=
    (hH.of_le (le_trans (by norm_num) hk)).differentiable one_ne_zero
  refine ⟨hcd, fun x lam ↦ ?_⟩
  have h1 : HasFDerivAt (Function.uncurry H) (fderiv ℝ (Function.uncurry H) (x, lam)) (x, lam) :=
    (hH_diff (x, lam)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E ↦ (y, lam))
      ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const lam x)
  have hslice : HasFDerivAt (fun y : E ↦ H y lam)
      (precompInlCLM E (fderiv ℝ (Function.uncurry H) (x, lam))) x :=
    (HasFDerivAt.comp (f := fun y : E ↦ (y, lam)) x h1 h2).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hgrad : HasGradientAt (fun y : E ↦ H y lam) (sliceGradient H (x, lam)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]; simpa [sliceGradient] using hslice
  exact hgrad.gradient.symm

private lemma contDiff_sphereKKTMap_and_fderiv
    {k : ℕ∞ω} (hk : 2 ≤ k) {H : E → ℝ → ℝ} (hH : ContDiff ℝ k (Function.uncurry H))
    (p₀ : E) (lam₀ : ℝ) :
    ContDiff ℝ (k - 1) (sphereKKTMap H) ∧
      fderiv ℝ (sphereKKTMap H) (lam₀, (p₀, inner ℝ p₀ (sliceGradient H (p₀, lam₀)))) ∘L
          ContinuousLinearMap.inr ℝ ℝ (E × ℝ) =
        sphereKKTLin (gradHessian (fun x ↦ H x lam₀) p₀) p₀
          (inner ℝ p₀ (sliceGradient H (p₀, lam₀))) ∧
      (fderiv ℝ (sphereKKTMap H) (lam₀, (p₀, inner ℝ p₀ (sliceGradient H (p₀, lam₀)))) ∘L
          ContinuousLinearMap.inl ℝ ℝ (E × ℝ)) 1 =
        (deriv (fun lam ↦ sliceGradient H (p₀, lam)) lam₀, (0 : ℝ)) := by
  obtain ⟨hm_ge, -⟩ := sub_one_props_of_two_le hk
  obtain ⟨hG_cd, hG_eq⟩ := contDiff_sliceGradient_and_eq hk hH
  set μ₀ : ℝ := inner ℝ p₀ (sliceGradient H (p₀, lam₀))
  set u₀ : ℝ × (E × ℝ) := (lam₀, (p₀, μ₀))
  set A₀ : E →L[ℝ] E := gradHessian (fun x ↦ H x lam₀) p₀
  have hΦ_cd : ContDiff ℝ (k - 1) (sphereKKTMap H) := by
    have hproj1 : ContDiff ℝ (k - 1) (fun w : ℝ × (E × ℝ) ↦ w.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hproj2 : ContDiff ℝ (k - 1) (fun w : ℝ × (E × ℝ) ↦ w.2.2) :=
      contDiff_snd.comp contDiff_snd
    have h1 : ContDiff ℝ (k - 1) (fun w : ℝ × (E × ℝ) ↦ sliceGradient H (w.2.1, w.1)) :=
      hG_cd.comp (hproj1.prodMk contDiff_fst)
    have h2 : ContDiff ℝ (k - 1) (fun w : ℝ × (E × ℝ) ↦ w.2.2 • w.2.1) := hproj2.smul hproj1
    have h3 : ContDiff ℝ (k - 1)
        (fun w : ℝ × (E × ℝ) ↦ (1 / 2 : ℝ) * (inner ℝ w.2.1 w.2.1 - 1)) :=
      contDiff_const.mul ((hproj1.inner ℝ hproj1).sub contDiff_const)
    exact (h1.sub h2).prodMk h3
  have hH₀_cd : ContDiffAt ℝ 2 (fun x ↦ H x lam₀) p₀ :=
    ((hH.of_le hk).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hG_slice_x : HasFDerivAt (fun x : E ↦ sliceGradient H (x, lam₀)) A₀ p₀ := by
    rw [show (fun x : E ↦ sliceGradient H (x, lam₀)) = gradient (fun x ↦ H x lam₀) from
      funext fun x ↦ hG_eq x lam₀]
    exact (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      ((hH₀_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)).hasFDerivAt
  have hΦ_diff : Differentiable ℝ (sphereKKTMap H) :=
    (hΦ_cd.of_le hm_ge).differentiable one_ne_zero
  have hΦ_u₀_fd : HasFDerivAt (sphereKKTMap H) (fderiv ℝ (sphereKKTMap H) u₀) u₀ :=
    (hΦ_diff u₀).hasFDerivAt
  have hΦ_snd :
      fderiv ℝ (sphereKKTMap H) u₀ ∘L ContinuousLinearMap.inr ℝ ℝ (E × ℝ) =
        sphereKKTLin A₀ p₀ μ₀ := by
    have hfst : HasFDerivAt (Prod.fst : E × ℝ → E) (ContinuousLinearMap.fst ℝ E ℝ) (p₀, μ₀) :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (Prod.snd : E × ℝ → ℝ) (ContinuousLinearMap.snd ℝ E ℝ) (p₀, μ₀) :=
      hasFDerivAt_snd
    have h1 := (hG_slice_x.comp (p₀, μ₀) hfst).sub (hsnd.smul hfst)
    have hnsq : HasFDerivAt (fun x : E ↦ inner ℝ x x) ((2 : ℝ) • innerSL ℝ p₀) p₀ := by
      refine ((hasFDerivAt_id p₀).inner ℝ (hasFDerivAt_id p₀)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
        smul_eq_mul, id_eq, real_inner_comm v p₀]; ring
    have h2 := (((hnsq.sub_const (1 : ℝ)).const_mul (1 / 2 : ℝ))).comp (p₀, μ₀) hfst
    have hslice : HasFDerivAt (fun δ : E × ℝ ↦ sphereKKTMap H (lam₀, δ))
        (sphereKKTLin A₀ p₀ μ₀) (p₀, μ₀) := by
      refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
      ext
      · simp only [ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.coe_snd', smul_apply, sphereKKTLin, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk]; abel
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', smul_apply, innerSL_apply_apply, smul_eq_mul,
          sphereKKTLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]; ring
    have hinr : HasFDerivAt (fun δ : E × ℝ ↦ (lam₀, δ))
        (ContinuousLinearMap.inr ℝ ℝ (E × ℝ)) (p₀, μ₀) := hasFDerivAt_prodMk_right lam₀ (p₀, μ₀)
    exact (hΦ_u₀_fd.comp (p₀, μ₀) hinr).unique hslice
  have hΦ_fst :
      (fderiv ℝ (sphereKKTMap H) u₀ ∘L ContinuousLinearMap.inl ℝ ℝ (E × ℝ)) 1 =
        (deriv (fun lam ↦ sliceGradient H (p₀, lam)) lam₀, (0 : ℝ)) := by
    have hG_diff_all : Differentiable ℝ (sliceGradient H) :=
      (hG_cd.of_le hm_ge).differentiable one_ne_zero
    have hG_pt : DifferentiableAt ℝ (sliceGradient H) (p₀, lam₀) := hG_diff_all (p₀, lam₀)
    have hpair : DifferentiableAt ℝ (fun lam : ℝ ↦ (p₀, lam)) lam₀ :=
      (differentiableAt_const p₀).prodMk differentiableAt_id
    have hG_lam_diff : DifferentiableAt ℝ (fun lam ↦ sliceGradient H (p₀, lam)) lam₀ :=
      hG_pt.comp lam₀ hpair
    have hslice : HasFDerivAt (fun lam : ℝ ↦ sphereKKTMap H (lam, (p₀, μ₀)))
        ((ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (fun lam ↦ sliceGradient H (p₀, lam)) lam₀)).prod (0 : ℝ →L[ℝ] ℝ)) lam₀ :=
      (hG_lam_diff.hasDerivAt.sub_const (μ₀ • p₀)).hasFDerivAt.prodMk
        (hasFDerivAt_const ((1 / 2 : ℝ) * (inner ℝ p₀ p₀ - 1)) lam₀)
    have hinl : HasFDerivAt (fun lam : ℝ ↦ (lam, (p₀, μ₀)))
        (ContinuousLinearMap.inl ℝ ℝ (E × ℝ)) lam₀ := hasFDerivAt_prodMk_left lam₀ (p₀, μ₀)
    have heq : fderiv ℝ (sphereKKTMap H) u₀ ∘L ContinuousLinearMap.inl ℝ ℝ (E × ℝ) =
        (ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (fun lam ↦ sliceGradient H (p₀, lam)) lam₀)).prod (0 : ℝ →L[ℝ] ℝ) :=
      (HasFDerivAt.comp (f := fun lam : ℝ ↦ (lam, (p₀, μ₀))) lam₀ hΦ_u₀_fd hinl).unique hslice
    rw [heq]; simp
  exact ⟨hΦ_cd, hΦ_snd, hΦ_fst⟩

end KKTHelpers

section ImplicitContinuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

private lemma injective_sphereKKTLin_of_bijective_mhessianOp
    {k : ℕ∞ω} (hk : 2 ≤ k) {H : E → ℝ → ℝ} (hH : ContDiff ℝ k (Function.uncurry H))
    (p₀ : Metric.sphere (0 : E) 1) (lam₀ : ℝ)
    (hbij : Function.Bijective
      (RiemannianNewton.mhessianOp (𝓡 n)
        (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam₀) p₀)) :
    Function.Injective
      (sphereKKTLin (gradHessian (fun x ↦ H x lam₀) (p₀ : E)) (p₀ : E)
        (inner ℝ (p₀ : E) (sliceGradient H ((p₀ : E), lam₀)))) := by
  obtain ⟨-, hG_eq⟩ := contDiff_sliceGradient_and_eq hk hH
  set H₀ : E → ℝ := fun x ↦ H x lam₀
  have hH₀_cd : ContDiffAt ℝ 2 H₀ (p₀ : E) :=
    ((hH.of_le hk).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  set A₀ : E →L[ℝ] E := gradHessian H₀ (p₀ : E)
  set μ₀ : ℝ := inner ℝ (p₀ : E) (sliceGradient H ((p₀ : E), lam₀))
  intro δ₁ δ₂ hδ
  rw [← sub_eq_zero, ← map_sub] at hδ; rw [← sub_eq_zero]
  set δ := δ₁ - δ₂
  have hcomp1 : A₀ δ.1 - μ₀ • δ.1 - δ.2 • (p₀ : E) = 0 := congrArg Prod.fst hδ
  have hδ1_orth : δ.1 ∈ (ℝ ∙ (p₀ : E))ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (congrArg Prod.snd hδ)
  let u : TangentSpace (𝓡 n) p₀ := (TauCeti.sphereTangentEquiv p₀).symm ⟨δ.1, hδ1_orth⟩
  have hu : mvfderiv (𝓡 n) Subtype.val p₀ u = δ.1 := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hproj : sphereTangentProj (p₀ : E)
      (A₀ (mvfderiv (𝓡 n) Subtype.val p₀ u) -
        inner ℝ (gradient H₀ (p₀ : E)) (p₀ : E) • mvfderiv (𝓡 n) Subtype.val p₀ u) = 0 := by
    have hμ₀ : inner ℝ (gradient H₀ (p₀ : E)) (p₀ : E) = μ₀ := by
      rw [← hG_eq (p₀ : E) lam₀, real_inner_comm]
    rw [hu, hμ₀]
    have hproj1 : sphereTangentProj (p₀ : E) (A₀ δ.1 - μ₀ • δ.1) =
        sphereTangentProj (p₀ : E) (A₀ δ.1 - μ₀ • δ.1 - δ.2 • (p₀ : E)) := by
      simp only [map_sub, map_smul, sphereTangentProj_self (norm_eq_of_mem_sphere p₀),
        smul_zero, sub_zero]
    rw [hproj1, hcomp1, map_zero]
  rw [← coe_mhessianOp_sphere_eq_extrinsic hH₀_cd u] at hproj
  have hu0 : u = 0 :=
    hbij.injective ((injective_mvfderiv_subtypeVal_sphere p₀
      (hproj.trans (map_zero _).symm)).trans (map_zero _).symm)
  have hδ1_0 : δ.1 = 0 := by rw [← hu, hu0, map_zero]
  have hδ2_0 : δ.2 = 0 := by
    rw [hδ1_0, map_zero, smul_zero, sub_zero, zero_sub, neg_eq_zero, smul_eq_zero] at hcomp1
    exact hcomp1.resolve_right (ne_zero_of_mem_sphere one_ne_zero p₀)
  exact Prod.ext hδ1_0 hδ2_0

/-- **Local Implicit Function Continuation on $S^n$**:
given $H : E \to \mathbb{R} \to \mathbb{R}$ of class $C^k$ ($k \ge 2$) on $E \times \mathbb{R}$,
a point $p_0 \in S^n$, and $\lambda_0 \in \mathbb{R}$ such that $p_0$ is a critical point of
$H(\cdot, \lambda_0)|_{S^n}$ with bijective Riemannian Hessian operator
`mhessianOp (𝓡 n) (fun x ↦ H (x : E) lam₀) p₀`, there exists a local $C^{k-1}$ critical curve
`p : ℝ → Metric.sphere (0 : E) 1` through `p lam₀ = p₀` which is locally unique and satisfies
the Riemannian Newton continuation tangent identity. -/
theorem exists_local_sphere_critical_branch_of_bijective_mhessianOp
    {k : ℕ∞ω} (hk : 2 ≤ k) {H : E → ℝ → ℝ}
    (hH : ContDiff ℝ k (Function.uncurry H))
    (p₀ : Metric.sphere (0 : E) 1) (lam₀ : ℝ)
    (hcrit : mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam₀) p₀ = 0)
    (hbij : Function.Bijective
      (RiemannianNewton.mhessianOp (𝓡 n)
        (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam₀) p₀)) :
    ∃ p : ℝ → Metric.sphere (0 : E) 1,
      p lam₀ = p₀ ∧
      ContinuousAt p lam₀ ∧
      DifferentiableAt ℝ (Subtype.val ∘ p) lam₀ ∧
      ContMDiffAt 𝓘(ℝ) (𝓡 n) (k - 1) p lam₀ ∧
      (∀ᶠ lam in 𝓝 lam₀,
        mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam) = 0) ∧
      (∀ᶠ q : Metric.sphere (0 : E) 1 × ℝ in 𝓝 (p₀, lam₀),
        mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) q.2) q.1 = 0 ↔
          q.1 = p q.2) ∧
      ∃ pDot : TangentSpace (𝓡 n) p₀,
        mvfderiv (𝓡 n) Subtype.val p₀ pDot = deriv (Subtype.val ∘ p) lam₀ ∧
        mvfderiv (𝓡 n) Subtype.val p₀
          (RiemannianNewton.mhessianOp (𝓡 n)
            (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam₀) p₀ pDot) =
          -sphereTangentProj (p₀ : E)
            (deriv (fun lam ↦ gradient (fun x ↦ H x lam) (p₀ : E)) lam₀) ∧
        RiemannianNewton.mhessianOp (𝓡 n)
          (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam₀) p₀ pDot =
          -(TauCeti.sphereTangentEquiv p₀).symm
            ⟨sphereTangentProj (p₀ : E)
              (deriv (fun lam ↦ gradient (fun x ↦ H x lam) (p₀ : E)) lam₀),
              sphereTangentProj_mem_orthogonal (norm_eq_of_mem_sphere p₀) _⟩ := by
  obtain ⟨hm_ge, -⟩ := sub_one_props_of_two_le hk
  have hm_ne : k - 1 ≠ 0 := fun h0 ↦ absurd (h0 ▸ hm_ge) (by norm_num)
  obtain ⟨hG_cd, hG_eq⟩ := contDiff_sliceGradient_and_eq hk hH
  obtain ⟨hΦ_cd, hΦ_snd_fderiv, hΦ_fst_fderiv⟩ :=
    contDiff_sphereKKTMap_and_fderiv hk hH (p₀ : E) lam₀
  have hH_slice_diff : ∀ (z : E) (lam : ℝ), DifferentiableAt ℝ (fun y : E ↦ H y lam) z := by
    have hH_diff : Differentiable ℝ (Function.uncurry H) :=
      (hH.of_le (le_trans (by norm_num) hk)).differentiable one_ne_zero
    intro z lam
    have h1 : DifferentiableAt ℝ (Function.uncurry H) (z, lam) := hH_diff (z, lam)
    have h2 : DifferentiableAt ℝ (fun y : E ↦ (y, lam)) z :=
      differentiableAt_id.prodMk (differentiableAt_const lam)
    exact h1.comp z h2
  have hG_diff_all : Differentiable ℝ (sliceGradient H) :=
    (hG_cd.of_le hm_ge).differentiable one_ne_zero
  set μ₀ : ℝ := inner ℝ (p₀ : E) (sliceGradient H ((p₀ : E), lam₀))
  set u₀ : ℝ × (E × ℝ) := (lam₀, ((p₀ : E), μ₀))
  set H₀ : E → ℝ := fun x ↦ H x lam₀
  have hH₀_cd : ContDiffAt ℝ 2 H₀ (p₀ : E) :=
    ((hH.of_le hk).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  set A₀ : E →L[ℝ] E := gradHessian H₀ (p₀ : E)
  set L : (E × ℝ) →L[ℝ] (E × ℝ) := sphereKKTLin A₀ (p₀ : E) μ₀
  have hΦ_u₀ : sphereKKTMap H u₀ = (0, 0) := by
    have hcrit0 : mgradient (𝓡 n) (H₀ ∘ Subtype.val) p₀ = 0 := hcrit
    have hc0 := (mgradient_sphere_eq_zero_iff (hH₀_cd.differentiableAt (by norm_num))).mp hcrit0
    have hcrit' : sliceGradient H ((p₀ : E), lam₀) = μ₀ • (p₀ : E) := by
      rw [hG_eq (p₀ : E) lam₀]
      simpa only [μ₀, hG_eq (p₀ : E) lam₀, real_inner_comm (p₀ : E)] using hc0
    exact Prod.ext (by simp [sphereKKTMap, u₀, hcrit']) (by simp [sphereKKTMap, u₀])
  have hinjL : Function.Injective L :=
    injective_sphereKKTLin_of_bijective_mhessianOp hk hH p₀ lam₀ hbij
  let eL : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    (LinearEquiv.ofBijective L.toLinearMap
      ⟨hinjL, LinearMap.injective_iff_surjective.mp
        (show Function.Injective L.toLinearMap from hinjL)⟩).toContinuousLinearEquiv
  have heL : (eL : (E × ℝ) →L[ℝ] (E × ℝ)) = L := by ext z <;> rfl
  have hL_inv :
      (fderiv ℝ (sphereKKTMap H) u₀ ∘L ContinuousLinearMap.inr ℝ ℝ (E × ℝ)).IsInvertible := by
    rw [hΦ_snd_fderiv]; exact ⟨eL, heL⟩
  have cdf : ContDiffAt ℝ (k - 1) (sphereKKTMap H) u₀ := hΦ_cd.contDiffAt
  let ψ : ℝ → E × ℝ := cdf.implicitFunction hm_ne hL_inv
  have hψ_self : ψ lam₀ = ((p₀ : E), μ₀) := cdf.implicitFunction_apply_self hm_ne hL_inv
  have hψ_ev : ∀ᶠ lam in 𝓝 lam₀, sphereKKTMap H (lam, ψ lam) = (0, 0) := by
    simpa only [u₀, hΦ_u₀] using cdf.eventually_apply_implicitFunction hm_ne hL_inv
  have hψ_iff : ∀ᶠ v in 𝓝 u₀, sphereKKTMap H v = (0, 0) ↔ ψ v.1 = v.2 := by
    simpa only [u₀, hΦ_u₀] using cdf.eventually_apply_eq_iff_implicitFunction hm_ne hL_inv
  let x : ℝ → E := fun lam ↦ (ψ lam).1
  let p : ℝ → Metric.sphere (0 : E) 1 := fun lam ↦
    if h : ‖x lam‖ = 1 then ⟨x lam, mem_sphere_zero_iff_norm.mpr h⟩ else p₀
  have hp_self : p lam₀ = p₀ := by
    have hx0 : x lam₀ = (p₀ : E) := congrArg Prod.fst hψ_self
    have hn0 : ‖x lam₀‖ = 1 := by rw [hx0]; exact norm_eq_of_mem_sphere p₀
    dsimp only [p]; split_ifs; exact Subtype.ext hx0
  have hp_ev_coe : (Subtype.val ∘ p) =ᶠ[𝓝 lam₀] x := by
    filter_upwards [hψ_ev] with lam hlam
    have hnorm_sq : (1 / 2 : ℝ) * (inner ℝ (x lam) (x lam) - 1) = 0 := congrArg Prod.snd hlam
    have hnorm1 : ‖x lam‖ = 1 := by
      have hsq : ‖x lam‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; linarith
      nlinarith [norm_nonneg (x lam)]
    dsimp only [Function.comp_apply, p]; split_ifs; rfl
  have hp_coe_cd : ContDiffAt ℝ (k - 1) (Subtype.val ∘ p) lam₀ :=
    (contDiffAt_fst.comp lam₀ (cdf.contDiffAt_implicitFunction hm_ne hL_inv)).congr_of_eventuallyEq
      hp_ev_coe
  have hp_md : ContMDiffAt 𝓘(ℝ) (𝓡 n) (k - 1) p lam₀ :=
    contMDiffAt_sphere_of_contDiffAt_coe hp_coe_cd
  have hp_coe_diff : DifferentiableAt ℝ (Subtype.val ∘ p) lam₀ :=
    (hp_coe_cd.of_le hm_ge).differentiableAt one_ne_zero
  have hp_crit : ∀ᶠ lam in 𝓝 lam₀,
      mgradient (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦ H (y : E) lam) (p lam) = 0 := by
    filter_upwards [hψ_ev, hp_ev_coe] with lam hlam hp_coe
    have hG_stat : sliceGradient H ((p lam : E), lam) = (ψ lam).2 • (p lam : E) := by
      have h1 := congrArg Prod.fst hlam
      change sliceGradient H (x lam, lam) - (ψ lam).2 • x lam = 0 at h1
      change (p lam : E) = x lam at hp_coe
      rw [← hp_coe] at h1; exact sub_eq_zero.mp h1
    change mgradient (𝓡 n) ((fun y : E ↦ H y lam) ∘ Subtype.val) (p lam) = 0
    rw [mgradient_sphere_eq_zero_iff (hH_slice_diff (p lam : E) lam), ← hG_eq (p lam : E) lam,
      hG_stat]
    have hp_inner1 : inner ℝ (p lam : E) (p lam : E) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (p lam), one_pow]
    rw [real_inner_smul_left, hp_inner1, mul_one]
  have hp_uniq : ∀ᶠ q : Metric.sphere (0 : E) 1 × ℝ in 𝓝 (p₀, lam₀),
      mgradient (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦ H (y : E) q.2) q.1 = 0 ↔
        q.1 = p q.2 := by
    let F_aux : Metric.sphere (0 : E) 1 × ℝ → ℝ × (E × ℝ) :=
      fun q ↦ (q.2, ((q.1 : E), inner ℝ (q.1 : E) (sliceGradient H ((q.1 : E), q.2))))
    have hF_aux_cont : ContinuousAt F_aux (p₀, lam₀) :=
      continuousAt_snd.prodMk ((continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk
        ((continuous_subtype_val.continuousAt.comp continuousAt_fst).inner
          (hG_diff_all.continuous.continuousAt.comp
            ((continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd))))
    filter_upwards [hF_aux_cont.eventually hψ_iff, continuousAt_snd.eventually hp_ev_coe,
      continuousAt_snd.eventually hp_crit] with q hq_iff hq_coe hq_crit
    refine ⟨fun hq0 ↦ ?_, fun hqp ↦ hqp ▸ hq_crit⟩
    have hq0' : mgradient (𝓡 n) ((fun y : E ↦ H y q.2) ∘ Subtype.val) q.1 = 0 := hq0
    have hG_stat := (mgradient_sphere_eq_zero_iff (hH_slice_diff (q.1 : E) q.2)).mp hq0'
    rw [← hG_eq (q.1 : E) q.2] at hG_stat
    have hΦ_zero : sphereKKTMap H (F_aux q) = (0, 0) :=
      Prod.ext (by dsimp only [sphereKKTMap, F_aux]; rw [real_inner_comm, ← hG_stat, sub_self])
        (by simp [sphereKKTMap, F_aux])
    have hψq := hq_iff.mp hΦ_zero
    change (p q.2 : E) = x q.2 at hq_coe
    exact Subtype.ext (by rw [hq_coe]; exact (congrArg Prod.fst hψq).symm)
  have hpDot_orth : deriv (Subtype.val ∘ p) lam₀ ∈ (ℝ ∙ (p₀ : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hd := (hp_coe_diff.hasDerivAt.inner ℝ hp_coe_diff.hasDerivAt).deriv
    have hconst : (fun lam ↦ inner ℝ ((Subtype.val ∘ p) lam) ((Subtype.val ∘ p) lam)) =
        fun _ ↦ (1 : ℝ) := funext fun lam ↦ by
      change inner ℝ (p lam : E) (p lam : E) = 1
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere (p lam), one_pow]
    rw [hconst, deriv_const'] at hd
    dsimp only at hd
    have hval0 : (Subtype.val ∘ p) lam₀ = (p₀ : E) := congrArg Subtype.val hp_self
    rw [hval0] at hd
    have hcomm : inner ℝ (deriv (Subtype.val ∘ p) lam₀) (p₀ : E) =
        inner ℝ (p₀ : E) (deriv (Subtype.val ∘ p) lam₀) := real_inner_comm _ _
    linarith
  let pDot : TangentSpace (𝓡 n) p₀ :=
    (TauCeti.sphereTangentEquiv p₀).symm ⟨deriv (Subtype.val ∘ p) lam₀, hpDot_orth⟩
  have hpDot_coe : mvfderiv (𝓡 n) Subtype.val p₀ pDot = deriv (Subtype.val ∘ p) lam₀ := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hhess_ext :
      mvfderiv (𝓡 n) Subtype.val p₀
        (RiemannianNewton.mhessianOp (𝓡 n)
          (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam₀) p₀ pDot) =
        -sphereTangentProj (p₀ : E)
          (deriv (fun lam ↦ gradient (fun x ↦ H x lam) (p₀ : E)) lam₀) := by
    have hψ_strict := cdf.hasStrictFDerivAt_implicitFunction hm_ne hL_inv
    have hinv_eq : L.inverse = (eL.symm : E × ℝ →L[ℝ] E × ℝ) :=
      ContinuousLinearMap.inverse_eq
        (ContinuousLinearMap.ext fun z ↦ by change L (eL.symm z) = z; rw [← heL]; simp)
        (ContinuousLinearMap.ext fun z ↦ by change eL.symm (L z) = z; rw [← heL]; simp)
    have hL_deriv : L (deriv ψ lam₀) =
        (-deriv (fun lam ↦ sliceGradient H ((p₀ : E), lam)) lam₀, (0 : ℝ)) := by
      have hderiv_ψ : deriv ψ lam₀ =
          -L.inverse
            ((fderiv ℝ (sphereKKTMap H) u₀ ∘L ContinuousLinearMap.inl ℝ ℝ (E × ℝ)) 1) := by
        rw [← fderiv_apply_one_eq_deriv, hψ_strict.hasFDerivAt.fderiv, hΦ_snd_fderiv]; simp
      rw [hderiv_ψ, map_neg, hinv_eq, hΦ_fst_fderiv]
      have happ : L ((eL.symm : E × ℝ →L[ℝ] E × ℝ)
          (deriv (fun lam ↦ sliceGradient H ((p₀ : E), lam)) lam₀, 0)) =
          (deriv (fun lam ↦ sliceGradient H ((p₀ : E), lam)) lam₀, (0 : ℝ)) := by
        rw [← heL]; exact eL.apply_symm_apply _
      rw [happ]; ext <;> simp
    have hψ_d : HasDerivAt ψ (deriv ψ lam₀) lam₀ :=
      hψ_strict.hasFDerivAt.differentiableAt.hasDerivAt
    have hd_fst : (deriv ψ lam₀).1 = deriv x lam₀ :=
      (HasFDerivAt.comp_hasDerivAt lam₀ hasFDerivAt_fst hψ_d).deriv.symm
    have hd_snd : (deriv ψ lam₀).2 = deriv (fun lam ↦ (ψ lam).2) lam₀ :=
      (HasFDerivAt.comp_hasDerivAt lam₀ hasFDerivAt_snd hψ_d).deriv.symm
    have hcomp1 : A₀ (deriv x lam₀) - μ₀ • deriv x lam₀ -
        deriv (fun lam ↦ (ψ lam).2) lam₀ • (p₀ : E) =
        -deriv (fun lam ↦ sliceGradient H ((p₀ : E), lam)) lam₀ := by
      simpa only [L, sphereKKTLin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        hd_fst, hd_snd] using congrArg Prod.fst hL_deriv
    have hx_deriv_eq : deriv x lam₀ = deriv (Subtype.val ∘ p) lam₀ :=
      (Filter.EventuallyEq.deriv_eq hp_ev_coe).symm
    have hproj1 := congrArg (sphereTangentProj (p₀ : E)) hcomp1
    simp only [map_sub, map_smul, sphereTangentProj_self (norm_eq_of_mem_sphere p₀), smul_zero,
      sub_zero, map_neg, hx_deriv_eq, ← hpDot_coe] at hproj1
    have hμ₀ : inner ℝ (gradient H₀ (p₀ : E)) (p₀ : E) = μ₀ := by
      rw [← hG_eq (p₀ : E) lam₀, real_inner_comm]
    change mvfderiv (𝓡 n) Subtype.val p₀
        (RiemannianNewton.mhessianOp (𝓡 n) (H₀ ∘ Subtype.val) p₀ pDot) = _
    rw [coe_mhessianOp_sphere_eq_extrinsic hH₀_cd pDot]
    change sphereTangentProj (p₀ : E)
        (A₀ (mvfderiv (𝓡 n) Subtype.val p₀ pDot) -
          inner ℝ (gradient H₀ (p₀ : E)) (p₀ : E) • mvfderiv (𝓡 n) Subtype.val p₀ pDot) = _
    rw [hμ₀]
    simpa only [map_sub, map_smul] using hproj1.trans
      (congrArg (fun f ↦ -sphereTangentProj (p₀ : E) (deriv f lam₀))
        (funext fun lam ↦ hG_eq (p₀ : E) lam))
  refine ⟨p, hp_self, hp_md.continuousAt, hp_coe_diff, hp_md, hp_crit, hp_uniq, pDot, hpDot_coe,
    hhess_ext, ?_⟩
  apply injective_mvfderiv_subtypeVal_sphere p₀
  rw [hhess_ext, map_neg, mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply]

end ImplicitContinuation

/-! ### 2. Extrinsic Lipschitz Variation Along Spherical Curves -/

section CurveLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Extrinsic Lipschitz variation bound along a spherical curve via `HasDerivWithinAt`**:
if `p : ℝ → Metric.sphere c r` has ambient derivative `p' t` within a convex set `s ⊆ ℝ`
satisfying `‖p' t‖ ≤ L` for every `t ∈ s`, then `dist (p t₁) (p t₂) ≤ L * |t₁ - t₂|` for all
`t₁, t₂ ∈ s`. -/
theorem dist_sphere_le_of_norm_hasDerivWithin_coe_le
    {c : E} {r : ℝ} {s : Set ℝ} {p : ℝ → Metric.sphere c r} {p' : ℝ → E} {L : ℝ}
    (hs : Convex ℝ s)
    (hp : ∀ t ∈ s, HasDerivWithinAt (Subtype.val ∘ p) (p' t) s t)
    (hbound : ∀ t ∈ s, ‖p' t‖ ≤ L)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    dist (p t₁) (p t₂) ≤ L * |t₁ - t₂| := by
  rw [Subtype.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hp hbound hs ht₂ ht₁

/-- **Extrinsic Lipschitz variation bound along a spherical curve via `derivWithin`**:
if `Subtype.val ∘ p` is differentiable on a convex set `s ⊆ ℝ` and
`‖derivWithin (Subtype.val ∘ p) s t‖ ≤ L` for every `t ∈ s`, then
`dist (p t₁) (p t₂) ≤ L * |t₁ - t₂|` for all `t₁, t₂ ∈ s`. -/
theorem dist_sphere_le_of_norm_derivWithin_coe_le
    {c : E} {r : ℝ} {s : Set ℝ} {p : ℝ → Metric.sphere c r} {L : ℝ}
    (hs : Convex ℝ s)
    (hp : DifferentiableOn ℝ (Subtype.val ∘ p) s)
    (hbound : ∀ t ∈ s, ‖derivWithin (Subtype.val ∘ p) s t‖ ≤ L)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    dist (p t₁) (p t₂) ≤ L * |t₁ - t₂| :=
  dist_sphere_le_of_norm_hasDerivWithin_coe_le hs (fun t ht ↦ (hp t ht).hasDerivWithinAt)
    hbound ht₁ ht₂

/-- **Extrinsic Lipschitz variation bound along a spherical curve via `deriv`**:
if `Subtype.val ∘ p` is differentiable at every point of a convex set `s ⊆ ℝ` and
`‖deriv (Subtype.val ∘ p) t‖ ≤ L` for every `t ∈ s`, then `dist (p t₁) (p t₂) ≤ L * |t₁ - t₂|`
for all `t₁, t₂ ∈ s`. -/
theorem dist_sphere_le_of_norm_deriv_coe_le
    {c : E} {r : ℝ} {s : Set ℝ} {p : ℝ → Metric.sphere c r} {L : ℝ}
    (hs : Convex ℝ s)
    (hp : ∀ t ∈ s, DifferentiableAt ℝ (Subtype.val ∘ p) t)
    (hbound : ∀ t ∈ s, ‖deriv (Subtype.val ∘ p) t‖ ≤ L)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    dist (p t₁) (p t₂) ≤ L * |t₁ - t₂| :=
  dist_sphere_le_of_norm_hasDerivWithin_coe_le hs
    (fun t ht ↦ (hp t ht).hasDerivAt.hasDerivWithinAt) hbound ht₁ ht₂

end CurveLipschitz

/-! ### 3. Global Uniqueness, Regularity, and Quantitative Stability of Critical Curves -/

private lemma norm_mvfderiv_subtypeVal_sphere
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (p : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 n) p) :
    ‖mvfderiv (𝓡 n) Subtype.val p u‖ = ‖u‖ := by
  have hsq : ‖mvfderiv (𝓡 n) Subtype.val p u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← TauCeti.inner_tangentSpace_sphere p u u]
  nlinarith [norm_nonneg (mvfderiv (𝓡 n) Subtype.val p u), norm_nonneg u]

section GlobalContinuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- **Within-domain differentiability and Newton velocity of a nondegenerate critical curve**:
any continuous curve `p : ℝ → Metric.sphere (0 : E) 1` on a parameter set `s ⊆ ℝ` that consists
of critical points of `H(·, λ)|_{S^n}` with bijective Riemannian Hessian operator `mhessianOp`
automatically admits a unique tangent velocity `pDot : TangentSpace (𝓡 n) (p lam₀)` at each
`lam₀ ∈ s` satisfying `HasDerivWithinAt (Subtype.val ∘ p) (mvfderiv (𝓡 n) Subtype.val _ pDot) s`
and the Riemannian Newton continuation equation. -/
theorem hasDerivWithinAt_critical_curve_of_bijective_mhessianOp
    {H : E → ℝ → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H))
    {s : Set ℝ} {p : ℝ → Metric.sphere (0 : E) 1}
    (hp_cont : ContinuousOn p s)
    (hp_crit : ∀ lam ∈ s,
      mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam) = 0)
    (hbij : ∀ lam ∈ s, Function.Bijective
      (RiemannianNewton.mhessianOp (𝓡 n)
        (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam)))
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ s) :
    ∃! pDot : TangentSpace (𝓡 n) (p lam₀),
      HasDerivWithinAt (Subtype.val ∘ p) (mvfderiv (𝓡 n) Subtype.val (p lam₀) pDot) s lam₀ ∧
      mvfderiv (𝓡 n) Subtype.val (p lam₀)
        (RiemannianNewton.mhessianOp (𝓡 n)
          (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam₀) (p lam₀) pDot) =
        -sphereTangentProj (p lam₀ : E)
          (deriv (fun lam ↦ gradient (fun x ↦ H x lam) (p lam₀ : E)) lam₀) ∧
      RiemannianNewton.mhessianOp (𝓡 n)
        (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam₀) (p lam₀) pDot =
        -(TauCeti.sphereTangentEquiv (p lam₀)).symm
          ⟨sphereTangentProj (p lam₀ : E)
            (deriv (fun lam ↦ gradient (fun x ↦ H x lam) (p lam₀ : E)) lam₀),
            sphereTangentProj_mem_orthogonal (norm_eq_of_mem_sphere (p lam₀)) _⟩ := by
  obtain ⟨r, hr0, -, hr_diff, -, -, hr_uniq, pDot, hpDot_coe, hhess_ext, hhess_op⟩ :=
    exists_local_sphere_critical_branch_of_bijective_mhessianOp le_rfl hH (p lam₀) lam₀
      (hp_crit lam₀ hlam₀) (hbij lam₀ hlam₀)
  have hr_d :
      HasDerivWithinAt (Subtype.val ∘ r) (mvfderiv (𝓡 n) Subtype.val (p lam₀) pDot) s lam₀ := by
    rw [hpDot_coe]; exact hr_diff.hasDerivAt.hasDerivWithinAt
  have htend : Tendsto (fun lam ↦ (p lam, lam)) (𝓝[s] lam₀) (𝓝 (p lam₀, lam₀)) :=
    (hp_cont lam₀ hlam₀).prodMk continuousWithinAt_id
  have hev_eq : (Subtype.val ∘ p) =ᶠ[𝓝[s] lam₀] (Subtype.val ∘ r) := by
    filter_upwards [htend.eventually hr_uniq, self_mem_nhdsWithin] with lam hlam hmem
    exact congrArg Subtype.val (hlam.mp (hp_crit lam hmem))
  have hp_d := hr_d.congr_of_eventuallyEq hev_eq (congrArg Subtype.val hr0.symm)
  exact ⟨pDot, ⟨hp_d, hhess_ext, hhess_op⟩,
    fun qDot hq ↦ (hbij lam₀ hlam₀).injective (hq.2.2.trans hhess_op.symm)⟩

/-- **Global uniqueness of continuous critical curves over a preconnected parameter domain**:
if $H : E \to \mathbb{R} \to \mathbb{R}$ is $C^2$ on $E \times \mathbb{R}$, $s \subseteq \mathbb{R}$
is preconnected, and $p, q : \mathbb{R} \to S^n$ are continuous on $s$, critical for
$H(\cdot, \lambda)|_{S^n}$ on $s$, with `mhessianOp` bijective along `p` on $s$, and agree at one
parameter $\lambda_0 \in s$, then $q(\lambda) = p(\lambda)$ for all $\lambda \in s$. -/
theorem eqOn_of_isPreconnected_critical_curve_of_bijective_mhessianOp
    {H : E → ℝ → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H))
    {s : Set ℝ} (hs : IsPreconnected s)
    {p q : ℝ → Metric.sphere (0 : E) 1}
    (hp_cont : ContinuousOn p s) (hq_cont : ContinuousOn q s)
    (hp_crit : ∀ lam ∈ s,
      mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam) = 0)
    (hq_crit : ∀ lam ∈ s,
      mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (q lam) = 0)
    (hbij : ∀ lam ∈ s, Function.Bijective
      (RiemannianNewton.mhessianOp (𝓡 n)
        (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam)))
    {lam₀ : ℝ} (hlam₀ : lam₀ ∈ s) (hinit : q lam₀ = p lam₀) :
    Set.EqOn q p s := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have hp_sub : Continuous (s.domRestrict p) := continuousOn_iff_continuous_domRestrict.mp hp_cont
  have hq_sub : Continuous (s.domRestrict q) := continuousOn_iff_continuous_domRestrict.mp hq_cont
  let T : Set s := {t : s | q t.1 = p t.1}
  have hT_closed : IsClosed T := isClosed_eq hq_sub hp_sub
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    have hq0 : q t₀.1 = p t₀.1 := ht₀
    obtain ⟨r, -, -, -, -, -, hr_uniq, -⟩ :=
      exists_local_sphere_critical_branch_of_bijective_mhessianOp le_rfl hH (p t₀.1) t₀.1
        (hp_crit t₀.1 t₀.2) (hbij t₀.1 t₀.2)
    have hfp : ContinuousAt (fun t : s ↦ (p t.1, t.1)) t₀ :=
      (hp_sub.prodMk continuous_subtype_val).continuousAt
    have hfq : ContinuousAt (fun t : s ↦ (q t.1, t.1)) t₀ :=
      (hq_sub.prodMk continuous_subtype_val).continuousAt
    have hr_uniq_q : ∀ᶠ z : Metric.sphere (0 : E) 1 × ℝ in 𝓝 (q t₀.1, t₀.1),
        mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) z.2) z.1 = 0 ↔
          z.1 = r z.2 := hq0.symm ▸ hr_uniq
    filter_upwards [hfp.eventually hr_uniq, hfq.eventually hr_uniq_q] with t htp htq
    exact (htq.mp (hq_crit t.1 t.2)).trans (htp.mp (hp_crit t.1 t.2)).symm
  have hT_clopen : IsClopen T := ⟨hT_closed, hT_open⟩
  have hT_univ : T = Set.univ := by
    rcases isClopen_iff.mp hT_clopen with h_empty | h_univ
    · have hmem0 : (⟨lam₀, hlam₀⟩ : s) ∈ T := hinit
      rw [h_empty] at hmem0; exact hmem0.elim
    · exact h_univ
  intro lam hlam
  have hmem : (⟨lam, hlam⟩ : s) ∈ T := hT_univ ▸ Set.mem_univ _
  exact hmem

/-- **Global uniqueness of continuous critical curves along a nondegenerate branch on `[a, b]`**:
given $a \le b$, $H : E \to \mathbb{R} \to \mathbb{R}$ of class $C^2$ on $E \times \mathbb{R}$,
and two continuous curves $p, q : \mathbb{R} \to S^n$ on `Set.Icc a b` that are critical points
of $H(\cdot, \lambda)|_{S^n}$ for every $\lambda \in [a, b]$, if `mhessianOp` is bijective along
`p` on `Set.Icc a b` and `p a = q a`, then `q lam = p lam` for every `lam ∈ Set.Icc a b`. -/
theorem eq_of_continuous_critical_curve_of_bijective_mhessianOp
    {a b : ℝ} (hab : a ≤ b)
    {H : E → ℝ → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H))
    {p q : ℝ → Metric.sphere (0 : E) 1}
    (hp_cont : ContinuousOn p (Set.Icc a b)) (hq_cont : ContinuousOn q (Set.Icc a b))
    (hp_crit : ∀ lam ∈ Set.Icc a b,
      mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam) = 0)
    (hq_crit : ∀ lam ∈ Set.Icc a b,
      mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (q lam) = 0)
    (hbij : ∀ lam ∈ Set.Icc a b, Function.Bijective
      (RiemannianNewton.mhessianOp (𝓡 n)
        (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam)))
    (hinit : p a = q a) :
    ∀ lam ∈ Set.Icc a b, q lam = p lam :=
  eqOn_of_isPreconnected_critical_curve_of_bijective_mhessianOp hH
    (isConnected_Icc hab).isPreconnected hp_cont hq_cont hp_crit hq_crit hbij
    (Set.left_mem_Icc.mpr hab) hinit.symm

/-- **Quantitative Lipschitz stability of a critical curve under uniform Hessian coercivity**:
if $H : E \to \mathbb{R} \to \mathbb{R}$ is $C^2$, $s \subseteq \mathbb{R}$ is convex, $p$ is a
continuous critical curve on $s$, the Riemannian Hessian operator along $p$ satisfies the uniform
lower bound $\alpha \|u\| \le \|H_{h(\cdot,\lambda)}(p(\lambda)) u\|$ with $\alpha > 0$, and the
projected parameter sensitivity satisfies
$\|P_{p(\lambda)} \partial_\lambda \nabla_x H(p(\lambda), \lambda)\| \le M$ on $s$, then
`mhessianOp` is bijective along $p$ on $s$ and `dist (p t₁) (p t₂) ≤ (M / α) * |t₁ - t₂|` for
all `t₁, t₂ ∈ s`. -/
theorem dist_critical_curve_le_of_norm_mhessianOp_ge
    {H : E → ℝ → ℝ} (hH : ContDiff ℝ 2 (Function.uncurry H))
    {s : Set ℝ} (hs : Convex ℝ s)
    {p : ℝ → Metric.sphere (0 : E) 1}
    (hp_cont : ContinuousOn p s)
    (hp_crit : ∀ lam ∈ s,
      mgradient (𝓡 n) (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam) = 0)
    {α M : ℝ} (hα : 0 < α)
    (hcoer : ∀ lam ∈ s, ∀ u : TangentSpace (𝓡 n) (p lam),
      α * ‖u‖ ≤
        ‖RiemannianNewton.mhessianOp (𝓡 n)
          (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam) u‖)
    (hsens : ∀ lam ∈ s,
      ‖sphereTangentProj (p lam : E)
        (deriv (fun μ ↦ gradient (fun x ↦ H x μ) (p lam : E)) lam)‖ ≤ M) :
    (∀ lam ∈ s, Function.Bijective
      (RiemannianNewton.mhessianOp (𝓡 n)
        (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam))) ∧
      ∀ t₁ ∈ s, ∀ t₂ ∈ s, dist (p t₁) (p t₂) ≤ (M / α) * |t₁ - t₂| := by
  have hbij : ∀ lam ∈ s, Function.Bijective
      (RiemannianNewton.mhessianOp (𝓡 n)
        (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam)) := by
    intro lam hlam
    let T := RiemannianNewton.mhessianOp (𝓡 n)
      (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam)
    have hinj : Function.Injective T := fun u₁ u₂ hu ↦ by
      have hle := hcoer lam hlam (u₁ - u₂)
      rw [map_sub, hu, sub_self, norm_zero] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hle hα) (norm_nonneg _)))
    have : FiniteDimensional ℝ (TangentSpace (𝓡 n) (p lam)) :=
      (TauCeti.sphereTangentEquiv (p lam)).toLinearEquiv.symm.finiteDimensional
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp
      (show Function.Injective T.toLinearMap from hinj)⟩
  refine ⟨hbij, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  classical
  let p' : ℝ → E := fun lam ↦
    if hlam : lam ∈ s then
      mvfderiv (𝓡 n) Subtype.val (p lam)
        (hasDerivWithinAt_critical_curve_of_bijective_mhessianOp
          hH hp_cont hp_crit hbij hlam).choose
    else 0
  refine dist_sphere_le_of_norm_hasDerivWithin_coe_le (p' := p') hs ?_ ?_ ht₁ ht₂
  · intro lam hlam
    dsimp only [p']; split_ifs
    exact (hasDerivWithinAt_critical_curve_of_bijective_mhessianOp hH hp_cont hp_crit hbij
      hlam).choose_spec.1.1
  · intro lam hlam
    dsimp only [p']; split_ifs
    let pDot :=
      (hasDerivWithinAt_critical_curve_of_bijective_mhessianOp hH hp_cont hp_crit hbij hlam).choose
    have hhess_ext := (hasDerivWithinAt_critical_curve_of_bijective_mhessianOp hH hp_cont hp_crit
      hbij hlam).choose_spec.1.2.1
    rw [norm_mvfderiv_subtypeVal_sphere (p lam) pDot, le_div_iff₀ hα, mul_comm]
    calc α * ‖pDot‖
        ≤ ‖RiemannianNewton.mhessianOp (𝓡 n)
            (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam) pDot‖ :=
          hcoer lam hlam pDot
      _ = ‖mvfderiv (𝓡 n) Subtype.val (p lam)
            (RiemannianNewton.mhessianOp (𝓡 n)
              (fun x : Metric.sphere (0 : E) 1 ↦ H (x : E) lam) (p lam) pDot)‖ :=
          (norm_mvfderiv_subtypeVal_sphere (p lam) _).symm
      _ = ‖sphereTangentProj (p lam : E)
            (deriv (fun μ ↦ gradient (fun x ↦ H x μ) (p lam : E)) lam)‖ := by
          rw [hhess_ext, norm_neg]
      _ ≤ M := hsens lam hlam

end GlobalContinuation

/-! ### 4. Concrete Continuation and Degeneracy Witnesses on `S^1` -/

section Witnesses

/-- Concrete nondegenerate critical-point and implicit continuation-branch witness on
`S¹ ⊂ EuclideanSpace ℝ (Fin 2)` for `H(x, λ) = (1/2) * (x₀² - x₁²) + λ * x₀ * x₁` at
`(p₀, 0)`, verifying bijectivity of `mhessianOp`, existence of the real-analytic local critical
branch `p(λ)`, and the exact tangent velocity `deriv (Subtype.val ∘ p) 0 = (1 / 2 : ℝ) • e₁`. -/
private theorem sphereContinuation_fin2_branch_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let H : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun x lam ↦ (1 / 2 : ℝ) * (x 0 ^ 2 - x 1 ^ 2) + lam * x 0 * x 1
    let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)⟩
    mgradient (𝓡 1) (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        H (x : EuclideanSpace ℝ (Fin 2)) 0) p₀ = 0 ∧
      Function.Bijective
        (RiemannianNewton.mhessianOp (𝓡 1)
          (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            H (x : EuclideanSpace ℝ (Fin 2)) 0) p₀) ∧
      ∃ p : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        p 0 = p₀ ∧
        ContMDiffAt 𝓘(ℝ) (𝓡 1) ω p 0 ∧
        (∀ᶠ lam in 𝓝 (0 : ℝ),
          mgradient (𝓡 1) (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            H (x : EuclideanSpace ℝ (Fin 2)) lam) (p lam) = 0) ∧
        deriv (Subtype.val ∘ p) 0 = (1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  intro _ H p₀
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let pr₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    pr₀.smulRight e₀ - pr₁.smulRight e₁
  have hp₀_coe : (p₀ : EuclideanSpace ℝ (Fin 2)) = e₀ := rfl
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have he01 : inner ℝ e₀ e₁ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
  have hH_cd : ContDiff ℝ ω (Function.uncurry H) := by
    let fstCLM := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
    let sndCLM := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
    have h0 : ContDiff ℝ ω (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 0) :=
      (pr₀.contDiff (𝕜 := ℝ)).comp (fstCLM.contDiff (𝕜 := ℝ))
    have h1 : ContDiff ℝ ω (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.1 1) :=
      (pr₁.contDiff (𝕜 := ℝ)).comp (fstCLM.contDiff (𝕜 := ℝ))
    have h2 : ContDiff ℝ ω (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ z.2) :=
      sndCLM.contDiff (𝕜 := ℝ)
    exact (contDiff_const.mul ((h0.pow 2).sub (h1.pow 2))).add ((h2.mul h0).mul h1)
  have hgrad_H : ∀ (x : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      gradient (fun y ↦ H y lam) x = (x 0 + lam * x 1) • e₀ + (-x 1 + lam * x 0) • e₁ := by
    intro x lam
    have hcomb := (((pr₀.hasFDerivAt.pow 2).sub (pr₁.hasFDerivAt.pow 2)).const_mul
      (1 / 2 : ℝ)).add ((pr₀.hasFDerivAt.const_mul lam).mul pr₁.hasFDerivAt) (x := x)
    have hd : HasFDerivAt (fun y ↦ H y lam)
        (innerSL ℝ ((x 0 + lam * x 1) • e₀ + (-x 1 + lam * x 0) • e₁)) x := by
      refine hcomb.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, smul_apply, sub_apply, pr₀, pr₁, PiLp.proj_apply, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply, inner_add_left,
        real_inner_smul_left, e₀, e₁, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient
  have hgrad0_fun : gradient (fun x ↦ H x 0) = A₀ := by
    ext x i; rw [hgrad_H]
    fin_cases i <;> simp [A₀, pr₀, pr₁, e₀, e₁, EuclideanSpace.single]
  have hgrad0_p₀ : gradient (fun x ↦ H x 0) (p₀ : EuclideanSpace ℝ (Fin 2)) = e₀ := by
    rw [hgrad0_fun, hp₀_coe]
    ext i; fin_cases i <;> simp [A₀, pr₀, pr₁, e₀, e₁, EuclideanSpace.single]
  have hhess0_op :
      gradHessian (fun x ↦ H x 0) (p₀ : EuclideanSpace ℝ (Fin 2)) = A₀ := by
    rw [gradHessian_def, hgrad0_fun]; exact A₀.hasFDerivAt.fderiv
  have hH0_cd : ContDiffAt ℝ 2 (fun x ↦ H x 0) (p₀ : EuclideanSpace ℝ (Fin 2)) :=
    ((hH_cd.of_le le_top).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hp1 : inner ℝ e₀ e₀ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hcrit : mgradient (𝓡 1) (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      H (x : EuclideanSpace ℝ (Fin 2)) 0) p₀ = 0 := by
    change mgradient (𝓡 1) ((fun x ↦ H x 0) ∘ Subtype.val) p₀ = 0
    rw [mgradient_sphere_eq_zero_iff (hH0_cd.differentiableAt (by norm_num)), hgrad0_p₀, hp₀_coe,
      hp1, one_smul]
  have hneg : ∀ u : TangentSpace (𝓡 1) p₀, u ≠ 0 →
      TauCeti.Manifold.hessian (𝓡 1) (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        H (x : EuclideanSpace ℝ (Fin 2)) 0) p₀ u u < 0 := by
    intro u hu0
    change TauCeti.Manifold.hessian (𝓡 1) ((fun x ↦ H x 0) ∘ Subtype.val) p₀ u u < 0
    rw [hessian_sphere_eq_extrinsic hH0_cd u u, hgrad0_p₀, hhess0_op, hp₀_coe, hp1, mul_one,
      TauCeti.inner_tangentSpace_sphere p₀ u u]
    set w : EuclideanSpace ℝ (Fin 2) := mvfderiv (𝓡 1) Subtype.val p₀ u
    have hw_orth : inner ℝ e₀ w = 0 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p₀ u
    have hw0 : w 0 = 0 := by simpa [e₀, EuclideanSpace.inner_single_left] using hw_orth
    have hw_eq : w = w 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₁, hw0, EuclideanSpace.single]
    have hAw : A₀ w = -(w 1 • e₁) := by
      ext i; fin_cases i <;> simp [A₀, pr₀, pr₁, e₀, e₁, hw0, EuclideanSpace.single]
    have hw_ne : w ≠ 0 := fun h ↦ hu0
      (injective_mvfderiv_subtypeVal_sphere p₀ (h.trans (map_zero _).symm))
    have hw_pos : 0 < inner ℝ w w := real_inner_self_pos.mpr hw_ne
    rw [hAw, ← hw_eq, inner_neg_right]; linarith
  have hinj : Function.Injective
      (RiemannianNewton.mhessianOp (𝓡 1)
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          H (x : EuclideanSpace ℝ (Fin 2)) 0) p₀) :=
    fun u₁ u₂ h ↦ by_contra fun hne ↦ lt_irrefl (0 : ℝ) <| by
      have hlt := hneg (u₁ - u₂) (sub_ne_zero.mpr hne)
      rwa [← RiemannianNewton.inner_mhessianOp, map_sub, h, sub_self,
        inner_zero_left] at hlt
  have hbij : Function.Bijective
      (RiemannianNewton.mhessianOp (𝓡 1)
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          H (x : EuclideanSpace ℝ (Fin 2)) 0) p₀) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp
      (show Function.Injective
        (RiemannianNewton.mhessianOp (𝓡 1)
          (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
            H (x : EuclideanSpace ℝ (Fin 2)) 0) p₀).toLinearMap from hinj)⟩
  obtain ⟨p, hp0, -, -, hp_md, hp_crit, -, pDot, hpDot_coe, hhess_ext, -⟩ :=
    exists_local_sphere_critical_branch_of_bijective_mhessianOp (k := ω) le_top hH_cd p₀ 0
      hcrit hbij
  refine ⟨hcrit, hbij, p, hp0, hp_md, hp_crit, ?_⟩
  set w : EuclideanSpace ℝ (Fin 2) := deriv (Subtype.val ∘ p) 0
  have hw_orth : inner ℝ e₀ w = 0 := by
    rw [← hp₀_coe, ← hpDot_coe]; exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p₀ pDot
  have hw0 : w 0 = 0 := by simpa [e₀, EuclideanSpace.inner_single_left] using hw_orth
  have hw_eq : w = w 1 • e₁ := by
    ext i; fin_cases i <;> simp [e₁, hw0, EuclideanSpace.single]
  have hd_lam : deriv (fun lam : ℝ ↦ gradient (fun x ↦ H x lam) (p₀ : EuclideanSpace ℝ (Fin 2))) 0 =
      e₁ := by
    have hfun : (fun lam : ℝ ↦ gradient (fun x ↦ H x lam) (p₀ : EuclideanSpace ℝ (Fin 2))) =
        fun lam : ℝ ↦ e₀ + lam • e₁ := by
      ext lam i; rw [hgrad_H, hp₀_coe]; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
    rw [hfun]
    have hd : HasDerivAt (fun lam : ℝ ↦ e₀ + lam • e₁) e₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add e₀
    exact hd.deriv
  have htan_e1 : sphereTangentProj e₀ e₁ = e₁ :=
    (sphereTangentProj_eq_self_iff he₀_norm e₁).mpr he01
  rw [hd_lam, hp₀_coe, htan_e1] at hhess_ext
  have hhess_ext' :
      mvfderiv (𝓡 1) Subtype.val p₀
        (RiemannianNewton.mhessianOp (𝓡 1)
          ((fun x ↦ H x 0) ∘ Subtype.val) p₀ pDot) = -e₁ := hhess_ext
  rw [coe_mhessianOp_sphere_eq_extrinsic hH0_cd pDot, hpDot_coe, hgrad0_p₀, hhess0_op, hp₀_coe,
    hp1, one_smul] at hhess_ext'
  have hAw_sub : A₀ w - w = (-(2 * w 1)) • e₁ := by
    ext i; fin_cases i <;> simp [A₀, pr₀, pr₁, e₀, e₁, hw0, EuclideanSpace.single]; ring
  rw [hAw_sub, map_smul, htan_e1] at hhess_ext'
  have hw1 : w 1 = 1 / 2 := by
    have hpair := congrArg (inner ℝ e₁) hhess_ext'
    have he11 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
    rw [real_inner_smul_right, inner_neg_right, he11, mul_one] at hpair
    linarith
  rw [hw_eq, hw1]

/-- Concrete degenerate critical-point witness on `S¹ ⊂ EuclideanSpace ℝ (Fin 2)` for
`F(x) = (1/2) * x₀² + (1/4) * x₁⁴` at `p₁ = e₁`: `p₁` is a critical point (`mgradient = 0`)
where `mhessianOp = 0` and thus fails to be bijective. -/
private theorem sphereContinuation_fin2_degenerate_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 4 : ℝ) * x 1 ^ 4
    let p₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 1 (1 : ℝ), mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1)⟩
    mgradient (𝓡 1) (F ∘ Subtype.val) p₁ = 0 ∧
      RiemannianNewton.mhessianOp (𝓡 1) (F ∘ Subtype.val) p₁ = 0 ∧
      ¬ Function.Bijective
        (RiemannianNewton.mhessianOp (𝓡 1) (F ∘ Subtype.val) p₁) := by
  intro _ F p₁
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let pr₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let A₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    pr₀.smulRight e₀ + (3 : ℝ) • pr₁.smulRight e₁
  have hp₁_coe : (p₁ : EuclideanSpace ℝ (Fin 2)) = e₁ := rfl
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hp1 : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  have hgrad_F : ∀ x : EuclideanSpace ℝ (Fin 2), gradient F x = x 0 • e₀ + x 1 ^ 3 • e₁ := by
    intro x
    have hcomb := ((pr₀.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).add
      ((pr₁.hasFDerivAt.pow 4).const_mul (1 / 4 : ℝ)) (x := x)
    have hd : HasFDerivAt F (innerSL ℝ (x 0 • e₀ + x 1 ^ 3 • e₁)) x := by
      refine hcomb.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, smul_apply, pr₀, pr₁, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, show (4 : ℕ) - 1 = 3 by rfl, innerSL_apply_apply, inner_add_left,
        real_inner_smul_left, e₀, e₁, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient
  have hgrad_p₁ : gradient F (p₁ : EuclideanSpace ℝ (Fin 2)) = e₁ := by
    rw [hgrad_F, hp₁_coe]; ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
  have hF_cd : ContDiffAt ℝ 2 F (p₁ : EuclideanSpace ℝ (Fin 2)) :=
    ((contDiff_const.mul (pr₀.contDiff.pow 2)).add
      (contDiff_const.mul (pr₁.contDiff.pow 4))).contDiffAt
  have hcrit : mgradient (𝓡 1) (F ∘ Subtype.val) p₁ = 0 := by
    rw [mgradient_sphere_eq_zero_iff (hF_cd.differentiableAt (by norm_num)), hgrad_p₁, hp₁_coe,
      hp1, one_smul]
  have hhess_p₁ : gradHessian F (p₁ : EuclideanSpace ℝ (Fin 2)) = A₁ := by
    have hD : HasFDerivAt (gradient F) A₁ (p₁ : EuclideanSpace ℝ (Fin 2)) := by
      rw [funext hgrad_F]
      have hx0 := pr₀.hasFDerivAt (x := (p₁ : EuclideanSpace ℝ (Fin 2)))
      have hx1 := (pr₁.hasFDerivAt (x := (p₁ : EuclideanSpace ℝ (Fin 2)))).pow 3
      refine ((hx0.smul_const e₀).add (hx1.smul_const e₁)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      have hp1_1 : (p₁ : EuclideanSpace ℝ (Fin 2)) 1 = 1 := by simp [p₁, EuclideanSpace.single]
      ext i; fin_cases i <;>
        simp [A₁, pr₀, pr₁, e₀, e₁, hp1_1, PiLp.proj_apply, EuclideanSpace.single]
    exact gradHessian_eq_of_hasFDerivAt hD
  have hop0 : RiemannianNewton.mhessianOp (𝓡 1) (F ∘ Subtype.val) p₁ = 0 := by
    ext u
    apply injective_mvfderiv_subtypeVal_sphere p₁
    rw [coe_mhessianOp_sphere_eq_extrinsic hF_cd u, hgrad_p₁, hhess_p₁, zero_apply, map_zero,
      hp₁_coe, hp1, one_smul]
    set w : EuclideanSpace ℝ (Fin 2) := mvfderiv (𝓡 1) Subtype.val p₁ u
    have hw_orth : inner ℝ e₁ w = 0 := TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p₁ u
    have hw1 : w 1 = 0 := by simpa [e₁, EuclideanSpace.inner_single_left] using hw_orth
    have hdiff : A₁ w - w = 0 := by
      ext i; fin_cases i <;> simp [A₁, pr₀, pr₁, e₀, e₁, hw1, EuclideanSpace.single]
    rw [hdiff, map_zero]
  refine ⟨hcrit, hop0, fun hbij ↦ ?_⟩
  have htan_pos : 0 < Module.finrank ℝ (TangentSpace (𝓡 1) p₁) := by
    rw [finrank_tangentSpace_sphere]; exact Nat.one_pos
  have : Nontrivial (TangentSpace (𝓡 1) p₁) := Module.nontrivial_of_finrank_pos htan_pos
  obtain ⟨u, hu0⟩ := exists_ne (0 : TangentSpace (𝓡 1) p₁)
  exact hu0 (hbij.injective (by rw [hop0, zero_apply, zero_apply]))

end Witnesses

end PaperLib.Optimization

end
