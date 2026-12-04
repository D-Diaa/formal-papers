/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.CentroaffineSupport.SupportCentroaffineLaplacian

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Centro-Affine Support Geometry: Support-Gradient Eigenfunctions and Unit-Ball Laplacians

This module establishes the centro-affine eigenvalue identities for support-gradient height
functions $\varphi_w(y) = \langle D h_K(y), w \rangle$ and specializes the conormal and primal
centro-affine Hessians and Laplacians to the Euclidean unit ball, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Conormal Laplacian of the support-gradient height function**:
  `PaperLib.ConvexBody.centroaffineConormalLaplacian_inner_gradient_add_eq_zero`, proving
  $\Delta^\ast_g \varphi_w(x) + (\dim E - 1)\varphi_w(x) = 0$.
- **Primal Laplacian of the support-gradient height function**:
  `PaperLib.ConvexBody.centroaffinePrimalLaplacian_inner_gradient_add`, proving
  $\Delta_g \varphi_w(x) + (\dim E - 1)\varphi_w(x) = h_K(x) \langle \bar{\nabla}
  \log(h_K^{\dim E + 1} / \mathcal{K}_K)(x), w \rangle$.
- **Unit-ball specialization**: `PaperLib.ConvexBody.centroaffineConormalHessian_unitBall`,
  `PaperLib.ConvexBody.centroaffinePrimalLaplacian_unitBall`, and
  `PaperLib.ConvexBody.centroaffineConormalLaplacian_unitBall`.

## Main results

- `PaperLib.ConvexBody.centroaffineConormalLaplacian_inner_gradient_add_eq_zero`,
  `PaperLib.ConvexBody.centroaffinePrimalLaplacian_inner_gradient_add`: eigenfunction identities for
  support-gradient height functions under the conormal and primal centro-affine Laplacians.
- `PaperLib.ConvexBody.centroaffineConormalHessian_unitBall`,
  `PaperLib.ConvexBody.centroaffinePrimalLaplacian_unitBall`,
  `PaperLib.ConvexBody.centroaffineConormalLaplacian_unitBall`: identification of the unit-ball
  conormal Hessian and primal/conormal Laplacians with the spherical tangential Hessian and its
  trace.

## References

- A. V. Kolesnikov and E. Milman, *Local $L^p$-Brunn–Minkowski inequalities for $p < 1$*,
  *Mem. Amer. Math. Soc.* **277** (2022), no. 1360, doi:10.1090/memo/1360.
- K. Nomizu and T. Sasaki, *Affine Differential Geometry*, Cambridge University Press, 1994.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Cambridge
  University Press, 2014, doi:10.1017/cbo9781139003858.

## Tags

convex body, support function, centro-affine geometry, Laplacian, eigenfunction
-/

public section

noncomputable section

open ConvexBody Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace PaperLib.ConvexBody

/-! ### Private calculus and tangential-extension helpers -/

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E]
    (x : Metric.sphere (0 : E) 1) : (x : E) ≠ 0 := fun h0 ↦ by
  have hnorm := norm_eq_of_mem_sphere x; rw [h0, norm_zero] at hnorm; norm_num at hnorm

private def radialUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} (hz : z ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_pos_iff.mpr hz).le),
      inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne'])⟩

private lemma norm_smul_radialUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} (hz : z ≠ 0) : ‖z‖ • (radialUnit hz : E) = z := by
  dsimp only [radialUnit]; rw [smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hz).ne', one_smul]

private lemma differentiableAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (hk : 1 ≤ k) {f : E → F}
    (hf : ContDiffOn ℝ k f ({0}ᶜ : Set E)) {z : E} (hz : z ≠ 0) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt
    (by exact_mod_cast (by omega : k ≠ 0))

private lemma hasFDerivAt_eq_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {z : E} (hz : z ≠ 0) :
    HasFDerivAt h (innerSL ℝ (gradient h z)) z := by
  convert (differentiableAt_of_contDiffOn (k := 2) (by omega) hh hz).hasGradientAt.hasFDerivAt
    using 1
  ext v; simp

private lemma gradient_differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {z : E} (hz : z ≠ 0) :
    DifferentiableAt ℝ (gradient h) z :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiableAt).comp z
    (((hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).fderiv_right
      le_rfl).differentiableAt one_ne_zero)

private lemma fderiv_gradient_differentiableAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh : ContDiffOn ℝ 3 h ({0}ᶜ : Set E)) {z : E} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ fderiv ℝ (gradient h) w) z := by
  have hd3 : ContDiffAt ℝ 3 h z := hh.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)
  have hd2 : ContDiffAt ℝ 2 (gradient h) z :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (hd3.fderiv_right (by norm_num))
  exact (hd2.fderiv_right le_rfl).differentiableAt one_ne_zero

private lemma hasFDerivAt_norm_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Metric.sphere (0 : E) 1) :
    HasFDerivAt (fun z : E ↦ ‖z‖) (innerSL ℝ (x : E)) (x : E) := by
  have hpos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr (sphere_val_ne_zero x)
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt (x : E)
    (hasStrictFDerivAt_norm_sq (x : E)).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ (x : E) at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1
  ext v
  simp [norm_eq_of_mem_sphere x]

private abbrev sphereTanExt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ) (y : Metric.sphere (0 : E) 1) : E :=
  (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)

private lemma sphereTanExt_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ) (y : Metric.sphere (0 : E) 1) :
    sphereTanExt v y ∈ (ℝ ∙ (y : E))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  dsimp only [sphereTanExt]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y,
    one_pow, mul_one, sub_self]

private lemma sphereTanExt_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ) : sphereTanExt v x = (v : E) := by
  dsimp only [sphereTanExt]
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2, zero_smul, sub_zero]

private lemma hasFDerivAt_sphereZeroHomogExt_sphereTanExt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ) :
    HasFDerivAt (Metric.sphereZeroHomogExt (sphereTanExt v))
      (0 - (((‖(x : E)‖ ^ 2)⁻¹ * ⟪(v : E), (x : E)⟫) • ContinuousLinearMap.id ℝ E +
        ((‖(x : E)‖ ^ 2)⁻¹ • innerSL ℝ (v : E) +
          ⟪(v : E), (x : E)⟫ • fderiv ℝ (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (x : E)).smulRight (x : E)))
      (x : E) := by
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hev : Metric.sphereZeroHomogExt (sphereTanExt v) =ᶠ[𝓝 (x : E)]
      fun z : E ↦ (v : E) - ((‖z‖ ^ 2)⁻¹ * ⟪(v : E), z⟫) • z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz]; dsimp only [sphereTanExt]
    rw [real_inner_smul_right, smul_smul]; congr 2; field_simp [norm_ne_zero_iff.mpr hz]
  have hnsq : DifferentiableAt ℝ (fun z : E ↦ ‖z‖ ^ 2) (x : E) :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero (x : E)
  have hlin := (innerSL ℝ (v : E)).hasFDerivAt (x := (x : E))
  have hd := (hasFDerivAt_const (v : E) (x : E)).sub
    (((hnsq.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne))).hasFDerivAt.mul hlin).smul
      (hasFDerivAt_id (x : E)))
  exact hd.congr_of_eventuallyEq hev

private lemma differentiableAt_sphereZeroHomogExt_sphereTanExt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ) :
    DifferentiableAt ℝ (Metric.sphereZeroHomogExt (sphereTanExt v)) (x : E) :=
  (hasFDerivAt_sphereZeroHomogExt_sphereTanExt v).differentiableAt

private lemma sphereGrad_eq_gradient_sphereZeroHomogExt_of_diff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1}
    (hf : DifferentiableAt ℝ (Metric.sphereZeroHomogExt f) (x : E)) :
    Metric.sphereGrad f x = gradient (Metric.sphereZeroHomogExt f) (x : E) := by
  have hpos : 0 < Module.finrank ℝ E :=
    Module.finrank_pos_iff.mpr ⟨⟨(x : E), 0, sphere_val_ne_zero x⟩⟩
  let d := Module.finrank ℝ E - 1
  let _ : Fact (Module.finrank ℝ E = d + 1) := ⟨(Nat.sub_add_cancel hpos).symm⟩
  exact Metric.sphereGrad_eq_gradient_sphereZeroHomogExt (n := d)
    (Metric.mdifferentiableAt_sphere_iff_differentiableAt_sphereZeroHomogExt.mpr hf)

/-! ### Section 1: Support-gradient eigenfunction identities -/

section SupportGradientLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma sphereGrad_inner_gradient {K : ConvexBody E} (hK : K.IsC2Plus) (w : E)
    (y : Metric.sphere (0 : E) 1) :
    Metric.sphereGrad (fun q : Metric.sphere (0 : E) 1 ↦
      ⟪gradient K.innerSupportFun (q : E), w⟫) y =
      fderiv ℝ (gradient K.innerSupportFun) (y : E) w := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hy_ne : (y : E) ≠ 0 := sphere_val_ne_zero y
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun q ↦ ⟪gradient K.innerSupportFun (q : E), w⟫
  have hev : Metric.sphereZeroHomogExt φ =ᶠ[𝓝 (y : E)]
      fun z : E ↦ ⟪gradient K.innerSupportFun z, w⟫ := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hy_ne] with z hz
    have hgz : gradient K.innerSupportFun z = gradient K.innerSupportFun (radialUnit hz : E) := by
      conv_lhs => rw [← norm_smul_radialUnit hz]
      exact gradient_smul_of_pos hh_diff hh_hom (sphere_val_ne_zero (radialUnit hz))
        (norm_pos_iff.mpr hz)
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz]; dsimp only [φ]; rw [hgz]; rfl
  have hd : HasFDerivAt (fun z : E ↦ ⟪gradient K.innerSupportFun z, w⟫)
      (innerSL ℝ (fderiv ℝ (gradient K.innerSupportFun) (y : E) w)) (y : E) := by
    have hcomp := ((gradient_differentiableAt_of_contDiffOn hh_diff hy_ne).hasFDerivAt.inner ℝ
      (hasFDerivAt_const w (y : E)))
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply, inner_zero_right, zero_add,
      innerSL_apply_apply, inner_fderiv_gradient_symm hh_diff hy_ne w v, real_inner_comm]
  rw [sphereGrad_eq_gradient_sphereZeroHomogExt_of_diff
    (hev.differentiableAt_iff.mpr hd.differentiableAt)]
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, hev.fderiv_eq, hd.fderiv]; ext v; simp

private lemma differentiableAt_sphereZeroHomogExt_tangentialHessian_sphereTanExt
    {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ) :
    DifferentiableAt ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      (tangentialHessian K.innerSupportFun (y : E) ⟨sphereTanExt v y, sphereTanExt_mem v y⟩ :
        E))) (x : E) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hev : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      (tangentialHessian K.innerSupportFun (y : E) ⟨sphereTanExt v y, sphereTanExt_mem v y⟩ :
        E)) =ᶠ[𝓝 (x : E)]
      fun z : E ↦ ‖z‖ • fderiv ℝ (gradient K.innerSupportFun) z
        (Metric.sphereZeroHomogExt (sphereTanExt v) z) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let y : Metric.sphere (0 : E) 1 := radialUnit hz
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz]
    change (tangentialHessian K.innerSupportFun (y : E)
      ⟨sphereTanExt v y, sphereTanExt_mem v y⟩ : E) = _
    rw [coe_tangentialHessian_eq hh_diff hh_hom (sphere_val_ne_zero y),
      Metric.sphereZeroHomogExt_of_ne_zero hz]; dsimp only [y, radialUnit]
    have hgrad_z : fderiv ℝ (gradient K.innerSupportFun) z =
        ‖z‖⁻¹ • fderiv ℝ (gradient K.innerSupportFun) (radialUnit hz : E) := by
      have h1 := fderiv_gradient_smul_of_pos hh_diff hh_hom
        (sphere_val_ne_zero (radialUnit hz)) hz_pos
      rwa [norm_smul_radialUnit hz] at h1
    rw [hgrad_z, smul_apply, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]; rfl
  rw [hev.differentiableAt_iff]
  exact (((contDiffAt_norm (n := 1) ℝ hx_ne).differentiableAt one_ne_zero).smul
    (fderiv_gradient_differentiableAt_of_contDiffOn hK3 hx_ne)).clm_apply
    (differentiableAt_sphereZeroHomogExt_sphereTanExt v)

private lemma centroaffineHessian_inner_gradient {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (w : E) (x : Metric.sphere (0 : E) 1)
    (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineHessian (fun y : Metric.sphere (0 : E) 1 ↦
        ⟪gradient K.innerSupportFun (y : E), w⟫) x u v =
      -K.centroaffineMetric x u v * ⟪gradient K.innerSupportFun (x : E), w⟫ := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ ⟪gradient K.innerSupportFun (y : E), w⟫
  have hev_inner : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      ⟪Metric.sphereGrad φ y, sphereTanExt v y⟫) =
      Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
        ⟪w, (tangentialHessian K.innerSupportFun (y : E)
          ⟨sphereTanExt v y, sphereTanExt_mem v y⟩ : E)⟫) := by
    congr 1; ext y
    rw [sphereGrad_inner_gradient hK w y,
      coe_tangentialHessian_eq hh_diff hh_hom (sphere_val_ne_zero y),
      inner_fderiv_gradient_symm hh_diff (sphere_val_ne_zero y), real_inner_comm]
  have hgw := centroaffineConn_gaussWeingarten hK h0 (sphereTanExt_mem v) u
    (differentiableAt_sphereZeroHomogExt_tangentialHessian_sphereTanExt hK hK3 v)
  have hev_l : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      ⟪w, (tangentialHessian K.innerSupportFun (y : E) ⟨sphereTanExt v y, sphereTanExt_mem v y⟩ :
        E)⟫) =
      fun z : E ↦ ⟪w, Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
        (tangentialHessian K.innerSupportFun (y : E) ⟨sphereTanExt v y, sphereTanExt_mem v y⟩ :
          E)) z⟫ := by
    ext z; rcases eq_or_ne z 0 with rfl | hz <;> simp [Metric.sphereZeroHomogExt_of_ne_zero, *]
  have hfd_w : fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      ⟪w, (tangentialHessian K.innerSupportFun (y : E) ⟨sphereTanExt v y, sphereTanExt_mem v y⟩ :
        E)⟫)) (x : E) (u : E) =
      ⟪w, fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
        (tangentialHessian K.innerSupportFun (y : E) ⟨sphereTanExt v y, sphereTanExt_mem v y⟩ :
          E))) (x : E) (u : E)⟫ := by
    rw [hev_l]
    have hd := (InnerProductSpace.toDual ℝ E w).hasFDerivAt.comp (x : E)
      (differentiableAt_sphereZeroHomogExt_tangentialHessian_sphereTanExt hK hK3 v).hasFDerivAt
    change fderiv ℝ ((InnerProductSpace.toDual ℝ E w) ∘ _) (x : E) (u : E) = _
    rw [hd.fderiv]; rfl
  have hv_ext : (⟨sphereTanExt v x, sphereTanExt_mem v x⟩ : (ℝ ∙ (x : E))ᗮ) = v :=
    Subtype.ext (sphereTanExt_self v)
  rw [centroaffineHessian_def, hev_inner, hfd_w, hgw, hv_ext, sphereGrad_inner_gradient hK w x,
    inner_sub_right, real_inner_smul_right,
    inner_fderiv_gradient_symm hh_diff hx_ne w (K.centroaffineConn x u (sphereTanExt v) : E)]
  rw [real_inner_comm w (gradient K.innerSupportFun (x : E)),
    coe_tangentialHessian_eq hh_diff hh_hom hx_ne]
  ring

/-- **Conormal Laplacian of the support-gradient height function**: for a $C^2_+$ convex body $K$
with $h_K \in C^3(E \setminus \{0\})$ and $0 \in \mathrm{int}(K)$, and any $w \in E$,
$\varphi_w(y) = \langle D h_K(y), w \rangle$ satisfies
$\Delta^\ast_g \varphi_w(x) + (\dim E - 1)\varphi_w(x) = 0$. -/
theorem centroaffineConormalLaplacian_inner_gradient_add_eq_zero {K : ConvexBody E}
    (hK : K.IsC2Plus) (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (w : E) (x : Metric.sphere (0 : E) 1) :
    K.centroaffineConormalLaplacian
        (fun y : Metric.sphere (0 : E) 1 ↦ ⟪gradient K.innerSupportFun (y : E), w⟫) x +
      ((Module.finrank ℝ E : ℝ) - 1) * ⟪gradient K.innerSupportFun (x : E), w⟫ = 0 := by
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ ⟪gradient K.innerSupportFun (y : E), w⟫
  -- Step 1: Identify the tangent-space dimension `dim (ℝ x)ᗮ = dim E - 1`.
  have hfin : (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : E))
    rw [finrank_span_singleton hx_ne] at hsum
    exact_mod_cast
      (by omega : (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ : ℤ) = (Module.finrank ℝ E : ℤ) - 1)
  -- Step 2: Contract the primal Hessian identity against the inverse tangential Hessian.
  rw [centroaffineConormalLaplacian_def]
  dsimp only
  set b := stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ
  have hsum_ij (i : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ)) :
      K.innerSupportFun (x : E) *
        ∑ j : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ),
          K.centroaffineHessian φ x (b i) (b j) *
            ⟪K.tangentialHessianInv x (b j), b i⟫ = -φ x := by
    have hhess_φ : ∀ u v, K.centroaffineHessian φ x u v = -K.centroaffineMetric x u v * φ x :=
      centroaffineHessian_inner_gradient hK hK3 h0 w x
    simp only [hhess_φ, centroaffineMetric_def, neg_mul]
    have hhx : K.innerSupportFun (x : E) ≠ 0 :=
      ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
    have hsym : ∀ j, ⟪K.tangentialHessianInv x (b j), b i⟫ =
        ⟪K.tangentialHessianInv x (b i), b j⟫ := fun j ↦ by
      rw [hK.tangentialHessianInv_isSymmetric x (b j) (b i), real_inner_comm]
    simp_rw [hsym]
    have h1 :
        ∑ j : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ),
          (K.innerSupportFun (x : E))⁻¹ *
            ⟪tangentialHessian K.innerSupportFun (x : E) (b i), b j⟫ *
            φ x * ⟪K.tangentialHessianInv x (b i), b j⟫ =
        ((K.innerSupportFun (x : E))⁻¹ * φ x) *
          ∑ j : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ),
            ⟪tangentialHessian K.innerSupportFun (x : E) (b i), b j⟫ *
              ⟪K.tangentialHessianInv x (b i), b j⟫ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_neg_distrib, h1]
    have hparseval :
        ∑ j : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ),
          ⟪tangentialHessian K.innerSupportFun (x : E) (b i), b j⟫ *
            ⟪K.tangentialHessianInv x (b i), b j⟫ =
          ⟪tangentialHessian K.innerSupportFun (x : E) (b i),
            K.tangentialHessianInv x (b i)⟫ := by
      simpa only [real_inner_comm (K.tangentialHessianInv x (b i))] using
        b.sum_inner_mul_inner (tangentialHessian K.innerSupportFun (x : E) (b i))
          (K.tangentialHessianInv x (b i))
    rw [hparseval, ← hK.tangentialHessianInv_isSymmetric x,
      hK.tangentialHessianInv_apply_tangentialHessian, b.inner_eq_ite]
    simp only [↓reduceIte, mul_one]
    field_simp [hhx]
  -- Step 3: Sum over the orthonormal basis of `(ℝ x)ᗮ`.
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hsum_ij i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hfin]
  dsimp only [φ]; ring

/-- **Primal Laplacian of the support-gradient height function**: for a $C^2_+$ convex body $K$
with $h_K \in C^3(E \setminus \{0\})$ and $0 \in \mathrm{int}(K)$, and any $w \in E$,
$\varphi_w(y) = \langle D h_K(y), w \rangle$ satisfies
$$\Delta_g \varphi_w(x) + (\dim E - 1)\varphi_w(x) =
  h_K(x) \left\langle \bar{\nabla} \log\frac{h_K^{\dim E + 1}}{\mathcal{K}_K}(x),\,
    w \right\rangle.$$ -/
theorem centroaffinePrimalLaplacian_inner_gradient_add {K : ConvexBody E}
    (hK : K.IsC2Plus) (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (w : E) (x : Metric.sphere (0 : E) 1) :
    K.centroaffinePrimalLaplacian
        (fun y : Metric.sphere (0 : E) 1 ↦ ⟪gradient K.innerSupportFun (y : E), w⟫) x +
      ((Module.finrank ℝ E : ℝ) - 1) * ⟪gradient K.innerSupportFun (x : E), w⟫ =
      K.innerSupportFun (x : E) *
        ⟪Metric.sphereGrad (fun y : Metric.sphere (0 : E) 1 ↦
            Real.log ((K.innerSupportFun (y : E)) ^ (Module.finrank ℝ E + 1) /
              K.gaussCurvature y)) x, w⟫ := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  let φ : Metric.sphere (0 : E) 1 → ℝ := fun y ↦ ⟪gradient K.innerSupportFun (y : E), w⟫
  -- Step 1: Compute the spherical gradient `bar∇ φ(x) = A[h_K]_x (P_x w)` and centro-affine
  -- gradient `∇^g φ(x) = h_K(x) P_x w`.
  have hgrad_φx : Metric.sphereGradOrth φ x =
      tangentialHessian K.innerSupportFun (x : E)
        ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto w) := by
    have hw_decomp : w =
        (((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto w : (ℝ ∙ (x : E))ᗮ) : E) +
          ⟪(x : E), w⟫ • (x : E) := by
      have hsub : w - ⟪(x : E), w⟫ • (x : E) ∈ (ℝ ∙ (x : E))ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow,
          mul_one, sub_self]
      have h1 := (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr hsub
      rw [map_sub, map_smul,
        (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff.mpr
          (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
        smul_zero, sub_zero] at h1
      change w = (ℝ ∙ (x : E))ᗮ.starProjection w + _; rw [h1]; abel
    ext1
    rw [Metric.coe_sphereGradOrth, sphereGrad_inner_gradient hK w x]
    conv_lhs => rw [hw_decomp]
    rw [map_add, map_smul, fderiv_gradient_self hh_diff hh_hom hx_ne, smul_zero, add_zero,
      coe_tangentialHessian_eq hh_diff hh_hom hx_ne]
  have hcgrad_φ : (K.centroaffineGrad φ x : E) =
      K.innerSupportFun (x : E) • ((ℝ ∙ (x : E))ᗮ.starProjection w) := by
    rw [centroaffineGrad_def, hgrad_φx, hK.tangentialHessianInv_apply_tangentialHessian]; rfl
  -- Step 2: Combine the Laplacian comparison formula with the conormal eigenvalue identity.
  have hsub := centroaffinePrimalLaplacian_sub_conormalLaplacian hK hK3 h0 φ x
  have hcon := centroaffineConormalLaplacian_inner_gradient_add_eq_zero hK hK3 h0 w x
  have hinner_proj :
      ⟪Metric.sphereGrad (fun y : Metric.sphere (0 : E) 1 ↦
          Real.log ((K.innerSupportFun (y : E)) ^ (Module.finrank ℝ E + 1) /
            K.gaussCurvature y)) x,
        (ℝ ∙ (x : E))ᗮ.starProjection w⟫ =
      ⟪Metric.sphereGrad (fun y : Metric.sphere (0 : E) 1 ↦
          Real.log ((K.innerSupportFun (y : E)) ^ (Module.finrank ℝ E + 1) /
            K.gaussCurvature y)) x, w⟫ := by
    rw [real_inner_comm, Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr (Metric.sphereGrad_mem_orthogonal _ x),
      real_inner_comm]
  rw [hcgrad_φ, real_inner_smul_right, hinner_proj] at hsub
  linarith

end SupportGradientLaplacian

/-! ### Section 2: Unit-ball specializations -/

section UnitBall

/-- On `unitBall n`, the conormal centro-affine Hessian coincides with the spherical tangential
Hessian $\langle A[\tilde{f}]_x u, v \rangle$. -/
theorem centroaffineConormalHessian_unitBall {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : ContDiffOn ℝ 2 (Metric.sphereZeroHomogExt f) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (u v : (ℝ ∙ (x : EuclideanSpace ℝ (Fin n)))ᗮ) :
    (unitBall n).centroaffineConormalHessian f x u v =
      ⟪tangentialHessian (Metric.sphereZeroHomogExt f)
        (x : EuclideanSpace ℝ (Fin n)) u, v⟫ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hnx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  -- Step 1: Express `Hess*_g f` via `A[‖·‖ * fext]_x - g_x f(x)`.
  have hprod := centroaffineConormalHessian_add_metric_mul
    (isC2Plus_unitBall n) (zero_mem_interior_unitBall n) hf x u v
  rw [centroaffineMetric_unitBall, innerSupportFun_unitBall, hnx, inv_one, one_mul] at hprod
  let fext : E → ℝ := Metric.sphereZeroHomogExt f
  have hf_at := differentiableAt_of_contDiffOn (by omega : 1 ≤ 2) hf hx_ne
  have hgrad_f_at := gradient_differentiableAt_of_contDiffOn hf hx_ne
  have hnorm_at : DifferentiableAt ℝ (fun z : E ↦ ‖z‖) (x : E) :=
    (contDiffAt_norm (n := 1) ℝ hx_ne).differentiableAt one_ne_zero
  -- Step 2: Differentiate `z ↦ ‖z‖ * fext z` using `gradient ‖x‖ = x` and `A[‖·‖]_x u = u`.
  have hgrad_norm : gradient (fun z : E ↦ ‖z‖) (x : E) = (x : E) := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert hasFDerivAt_norm_sphere x using 1
    ext w; simp
  have hgrad_nf : gradient (fun z : E ↦ ‖z‖ * fext z) =ᶠ[𝓝 (x : E)]
      fun z : E ↦ fext z • gradient (fun y : E ↦ ‖y‖) z + ‖z‖ • gradient fext z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hnorm_z := (contDiffAt_norm (n := 1) ℝ hz).differentiableAt one_ne_zero
    have hf_z := differentiableAt_of_contDiffOn (by omega : 1 ≤ 2) hf hz
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert hnorm_z.hasGradientAt.hasFDerivAt.mul hf_z.hasGradientAt.hasFDerivAt using 1
    ext w; dsimp only [E, fext]
    simp only [InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left,
      add_apply, smul_apply, smul_eq_mul]; ring
  have hgrad_n_at : DifferentiableAt ℝ (gradient (fun y : E ↦ ‖y‖)) (x : E) :=
    gradient_differentiableAt_of_contDiffOn
      (fun _ hz ↦ (contDiffAt_norm (n := 2) ℝ hz).contDiffWithinAt) hx_ne
  have hfd_nf : fderiv ℝ (gradient (fun z : E ↦ ‖z‖ * fext z)) (x : E) (u : E) =
      ⟪gradient fext (x : E), (u : E)⟫ • (x : E) + f x • (u : E) +
        fderiv ℝ (gradient fext) (x : E) (u : E) := by
    rw [hgrad_nf.fderiv_eq]
    have hd := (hf_at.hasFDerivAt.smul hgrad_n_at.hasFDerivAt).add
      (hnorm_at.hasFDerivAt.smul hgrad_f_at.hasFDerivAt)
    change fderiv ℝ (fext • gradient (fun y : E ↦ ‖y‖) + (fun y : E ↦ ‖y‖) • gradient fext)
      (x : E) (u : E) = _
    rw [hd.fderiv]
    have htang_n : fderiv ℝ (gradient (fun y : E ↦ ‖y‖)) (x : E) (u : E) = (u : E) := by
      have hv := congrArg Subtype.val (LinearMap.congr_fun (tangentialHessian_norm_eq_id hnx) u)
      have hnorm2 : ContDiffOn ℝ 2 (fun y : E ↦ ‖y‖) ({0}ᶜ : Set E) :=
        fun _ hz ↦ (contDiffAt_norm (n := 2) ℝ hz).contDiffWithinAt
      have hnorm_hom : ∀ (z : E) (c : ℝ), 0 ≤ c → ‖c • z‖ = c * ‖z‖ := fun z c hc ↦ by
        rw [norm_smul, Real.norm_of_nonneg hc]
      have horth_n : ⟪(x : E), fderiv ℝ (gradient (fun y : E ↦ ‖y‖)) (x : E) (u : E)⟫ = 0 := by
        rw [real_inner_comm, inner_fderiv_gradient_symm hnorm2 hx_ne (u : E) (x : E),
          fderiv_gradient_self hnorm2 hnorm_hom hx_ne, inner_zero_right]
      rw [coe_tangentialHessian_apply, (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr horth_n)] at hv
      exact hv
    have hnorm_u : fderiv ℝ (fun y : E ↦ ‖y‖) (x : E) (u : E) = 0 := by
      rw [(hasFDerivAt_norm_sphere x).fderiv, innerSL_apply_apply,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hgrad_norm, htang_n,
      (hasFDerivAt_eq_innerSL_gradient hf hx_ne).fderiv, innerSL_apply_apply, hnorm_u, hnx,
      one_smul, zero_smul, add_zero]
    dsimp only [fext]; rw [Metric.sphereZeroHomogExt_coe_sphere]; abel
  -- Step 3: Project onto `(ℝ x)ᗮ` against `v` to isolate `⟨A[fext]_x u, v⟩`.
  have hinner_nf :
      ⟪tangentialHessian (fun z : E ↦ (unitBall n).innerSupportFun z * fext z) (x : E) u, v⟫ =
        f x * ⟪u, v⟫ + ⟪tangentialHessian fext (x : E) u, v⟫ := by
    have hfun : (fun z : E ↦ (unitBall n).innerSupportFun z * fext z) =
        fun z : E ↦ ‖z‖ * fext z := funext fun z ↦ by rw [innerSupportFun_unitBall]
    rw [hfun, inner_tangentialHessian_eq, hfd_nf, inner_tangentialHessian_eq]
    simp only [inner_add_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2, mul_zero, zero_add,
      Submodule.coe_inner]
  rw [hinner_nf] at hprod; linarith

/-- On `unitBall n`, the primal centro-affine Laplacian coincides with the spherical Laplacian
$\mathrm{tr}(A[\tilde{f}]_x)$. -/
theorem centroaffinePrimalLaplacian_unitBall {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : ContDiffOn ℝ 2 (Metric.sphereZeroHomogExt f) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (unitBall n).centroaffinePrimalLaplacian f x =
      LinearMap.trace ℝ (ℝ ∙ (x : EuclideanSpace ℝ (Fin n)))ᗮ
        (tangentialHessian (Metric.sphereZeroHomogExt f) (x : EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let b := stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ
  rw [centroaffinePrimalLaplacian_def, LinearMap.trace_eq_sum_inner _ b]
  simp_rw [centroaffineConormalHessian_unitBall hf x, tangentialHessianInv_unitBall,
    LinearMap.id_apply, innerSupportFun_unitBall, norm_eq_of_mem_sphere x, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [b]
  rw [(stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ).sum_inner_mul_inner, real_inner_comm]

/-- On `unitBall n`, the conormal centro-affine Laplacian coincides with the spherical Laplacian
$\mathrm{tr}(A[\tilde{f}]_x)$. -/
theorem centroaffineConormalLaplacian_unitBall {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : ContDiffOn ℝ 2 (Metric.sphereZeroHomogExt f) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (unitBall n).centroaffineConormalLaplacian f x =
      LinearMap.trace ℝ (ℝ ∙ (x : EuclideanSpace ℝ (Fin n)))ᗮ
        (tangentialHessian (Metric.sphereZeroHomogExt f) (x : EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hK3 : ContDiffOn ℝ 3 (unitBall n).innerSupportFun ({0}ᶜ : Set E) := by
    rw [show (unitBall n).innerSupportFun = fun z : E ↦ ‖z‖ from
      funext (innerSupportFun_unitBall n)]
    exact fun _ hz ↦ (contDiffAt_norm ℝ hz).contDiffWithinAt
  have hsub := centroaffinePrimalLaplacian_sub_conormalLaplacian
    (isC2Plus_unitBall n) hK3 (zero_mem_interior_unitBall n) f x
  have hlog : (fun y : Metric.sphere (0 : E) 1 ↦
      Real.log (((unitBall n).innerSupportFun (y : E)) ^ (Module.finrank ℝ E + 1) /
        (unitBall n).gaussCurvature y)) = fun _ ↦ (0 : ℝ) := by
    ext y; rw [innerSupportFun_unitBall, norm_eq_of_mem_sphere y, one_pow, unitBall_def,
      gaussCurvature_closedBall_one, div_one, Real.log_one]
  rw [hlog, Metric.sphereGrad_const, inner_zero_left, sub_eq_zero] at hsub
  rw [← hsub, centroaffinePrimalLaplacian_unitBall hf x]

end UnitBall

end PaperLib.ConvexBody

end
