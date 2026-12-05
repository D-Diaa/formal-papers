module

public import PaperLib.Geometry.Euclidean.SignedDistance.Weingarten
public import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Basic

import PaperLib.Geometry.MeasureTheory.TangentialCalculus
import PaperLib.Geometry.MeasureTheory.TangentialDerivative.Rademacher
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.ImageCone
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Euclidean.Volume.Density
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Coarea.Real
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Extrinsic Mean Curvature, Closed-Hypersurface Divergence, and Surface Integration by Parts

Geometric measure theory and tangential integral calculus on compact level sets of eikonal
signed-distance functions in `EuclideanSpace ℝ (Fin d)`:

1. **Extrinsic mean curvature vector**: `extrinsicMeanCurvatureVec` defined coordinatewise by the
   surface Laplacian of ambient coordinates, trace-gradient identity `extrinsicMeanCurvatureVec φ x
   = -(euclideanHessian φ x).trace • gradient φ x` on open $C^2$ eikonal sets, sign-flip invariance
   `extrinsicMeanCurvatureVec (-φ) x = extrinsicMeanCurvatureVec φ x`, and tangential-normal
   divergence splitting.
2. **Rectifiability, finiteness, and approximate tangent hyperplanes**: compactness, Borel
   measurability, strict and countable `(d - 1)`-rectifiability, finite Hausdorff measure
   `μHE[d - 1] (levelSet φ s) < ⊤`, and pointwise approximate tangent hyperplane
   `(ℝ ∙ gradient φ y)ᗮ` at every point of `levelSet φ s`.
3. **Closed-hypersurface tangential divergence theorem**: parallel level-set tube-Jacobian transfer
   via `levelShiftMap` and `approxTangentialJacobian`, signed tubular coarea reduction, and
   `∫ y in levelSet φ 0, tangentialDiv φ F y ∂μHE[d - 1] = 0` for global and local $C^1$ tangential
   vector fields.
4. **General divergence theorem and surface integration by parts**: general closed-hypersurface
   divergence theorem against `extrinsicMeanCurvatureVec`, Laplace–Beltrami Green's first identity,
   and Capillary–Marangoni surface-tension integration by parts.
5. **Sphere evaluations and witnesses**: `extrinsicMeanCurvatureVec` on `sphereSignedDist`, a
   non-vacuity witness on $S^2 \subseteq \mathbb{R}^3$, and a sharpness counterexample for
   tangentiality.

## Main declarations

- `EuclideanGeometry.extrinsicMeanCurvatureVec`, `EuclideanGeometry.extrinsicMeanCurvatureVec_neg`,
  `EuclideanGeometry.extrinsicMeanCurvatureVec_eq_neg_trace_smul_gradient`,
  `EuclideanGeometry.sum_inner_tangentialGrad_coord_eq_tangentialDiv`.
- `EuclideanGeometry.isCompact_levelSet`, `EuclideanGeometry.measurableSet_levelSet`,
  `EuclideanGeometry.isCountableLipschitzImage_levelSet`,
  `EuclideanGeometry.countablyRectifiable_levelSet`,
  `EuclideanGeometry.euclideanHausdorffMeasure_levelSet_lt_top`,
  `EuclideanGeometry.isApproximateTangentPlaneAt_levelSet`.
- `EuclideanGeometry.setIntegral_levelSet_tubeJacobian_smul_comp_closestPointMap`,
  `EuclideanGeometry.integral_tangentialDiv_eq_zero_of_isEikonalOn`,
  `EuclideanGeometry.integral_tangentialDiv_eq_zero_of_contDiffOn`.
- `EuclideanGeometry.integral_tangentialDiv_eq_neg_integral_inner_extrinsicMeanCurvatureVec`,
  `EuclideanGeometry.integral_tangentialDiv_smul_tangentialGrad_mul_eq_neg`,
  `EuclideanGeometry.integral_surfaceLaplacian_mul_eq_neg`,
  `EuclideanGeometry.integral_inner_smul_extrinsicMeanCurvatureVec_add_tangentialGrad_eq_neg`.
- `EuclideanGeometry.extrinsicMeanCurvatureVec_sphereSignedDist_of_mem_sphere`,
  `EuclideanGeometry.exists_tangentialDiv_ne_zero_and_integral_eq_zero_fin3`,
  `EuclideanGeometry.integral_tangentialDiv_id_sphereSignedDist_one_fin3`.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Private calculus and measure-theoretic helpers -/

section PrivateHelpers
variable {d : ℕ} {φ u : EuclideanSpace ℝ (Fin d) → ℝ}
  {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {W : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}

private lemma differentiableAt_gradient_of_contDiffAt_two (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
    |>.toContinuousLinearMap).contDiff.contDiffAt.comp x
    (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma hasFDerivAt_innerSL_gradient (hf : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (gradient φ x)) x := by
  have h := hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt; convert h using 1; ext v; rfl

private lemma fderiv_eq_innerSL_gradient (hf : DifferentiableAt ℝ φ x) :
    fderiv ℝ φ x = innerSL ℝ (gradient φ x) := (hasFDerivAt_innerSL_gradient hf).fderiv

private lemma fderiv_coord_eq_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → EuclideanSpace ℝ (Fin d)} {z : E} (hH : DifferentiableAt ℝ H z) (i : Fin d) (v : E) :
    fderiv ℝ (fun y ↦ H y i) z v = fderiv ℝ H z v i := by
  let p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i
  have hproj : HasFDerivAt (fun y ↦ H y i) (p.comp (fderiv ℝ H z)) z :=
    p.hasFDerivAt.comp z hH.hasFDerivAt
  rw [hproj.fderiv]; rfl

private lemma euclideanDiv_congr_eventuallyEq (h : F =ᶠ[𝓝 x] G) :
    euclideanDiv F x = euclideanDiv G x := by
  rw [euclideanDiv_def, euclideanDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i := h.mono fun _ hy ↦ congrArg (· i) hy
  rw [hi.fderiv_eq]

private lemma tangentialDiv_congr_eventuallyEq (h : F =ᶠ[𝓝 x] G) :
    tangentialDiv φ F x = tangentialDiv φ G x := by
  rw [tangentialDiv_def, tangentialDiv_def, euclideanDiv_congr_eventuallyEq h, h.fderiv_eq]

private lemma euclideanDiv_sub (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    euclideanDiv (fun y ↦ F y - G y) x = euclideanDiv F x - euclideanDiv G x := by
  rw [euclideanDiv_eq_sum_inner (hF.fun_sub hG), euclideanDiv_eq_sum_inner hF,
    euclideanDiv_eq_sum_inner hG, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(hF.hasFDerivAt.fun_sub hG.hasFDerivAt).fderiv, FunLike.coe_sub, Pi.sub_apply,
      inner_sub_right]

private lemma continuousOn_tangentialGrad (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W)
    (hu : ContDiffOn ℝ 1 u W) : ContinuousOn (tangentialGrad φ u) W := by
  have hgφ := (contDiffOn_gradient_of_contDiffOn (n := 0) hW hφ).continuousOn
  have hgu := (contDiffOn_gradient_of_contDiffOn (n := 0) hW hu).continuousOn
  rw [show tangentialGrad φ u = fun x ↦ gradient u x - ⟪gradient φ x, gradient u x⟫ • gradient φ x
    from funext (tangentialGrad_eq_sub φ u)]
  exact hgu.sub (((continuous_inner (𝕜 := ℝ)).comp_continuousOn (hgφ.prodMk hgu)).smul hgφ)

private lemma contDiffOn_one_tangentialGrad (hW : IsOpen W) (hφ : ContDiffOn ℝ 2 φ W)
    (hu : ContDiffOn ℝ 2 u W) : ContDiffOn ℝ 1 (tangentialGrad φ u) W := by
  have hgφ := contDiffOn_gradient_of_contDiffOn (n := 1) hW hφ
  have hgu := contDiffOn_gradient_of_contDiffOn (n := 1) hW hu
  rw [show tangentialGrad φ u = fun x ↦ gradient u x - ⟪gradient φ x, gradient u x⟫ • gradient φ x
    from funext (tangentialGrad_eq_sub φ u)]
  exact hgu.sub ((hgφ.inner ℝ hgu).smul hgφ)

private lemma continuousOn_tangentialDiv (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W)
    (hF : ContDiffOn ℝ 1 F W) : ContinuousOn (tangentialDiv φ F) W := by
  have hgφ := (contDiffOn_gradient_of_contDiffOn (n := 0) hW hφ).continuousOn
  have hfd : ContinuousOn (fderiv ℝ F) W :=
    (hF.continuousOn_fderivWithin hW.uniqueDiffOn le_rfl).congr fun z hz ↦
      (fderivWithin_of_isOpen hW hz).symm
  have hdiv : ContinuousOn (euclideanDiv F) W :=
    (continuousOn_finsetSum (f := fun (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) ↦
        ⟪stdBasisVec i, fderiv ℝ F z (stdBasisVec i)⟫) (s := Finset.univ) fun _ _ ↦
        (continuous_inner (𝕜 := ℝ)).comp_continuousOn
          (continuousOn_const.prodMk (hfd.clm_apply continuousOn_const))).congr fun z hz ↦
      euclideanDiv_eq_sum_inner ((hF z hz).differentiableWithinAt one_ne_zero
        |>.differentiableAt (hW.mem_nhds hz))
  rw [show tangentialDiv φ F =
      fun z ↦ euclideanDiv F z - ⟪fderiv ℝ F z (gradient φ z), gradient φ z⟫
    from funext (tangentialDiv_def φ F)]
  exact hdiv.sub ((continuous_inner (𝕜 := ℝ)).comp_continuousOn ((hfd.clm_apply hgφ).prodMk hgφ))

private lemma one_le_of_isEikonalOn_nonempty (heik : IsEikonalOn φ W) (hx : x ∈ W) : 1 ≤ d := by
  by_contra hd0; have hd : d = 0 := by omega
  subst hd; have h1 : ‖gradient φ x‖ = 1 := heik.2 x hx
  rw [Subsingleton.elim (gradient φ x) 0, norm_zero] at h1; exact zero_ne_one h1
end PrivateHelpers

/-! ### Extrinsic mean curvature vector and pointwise operator identities -/

section ExtrinsicMeanCurvature
variable {d : ℕ}

/-- The extrinsic mean curvature vector $\mathbf{H}_\varphi(x) \in \mathbb{R}^d$ associated with a
scalar function $\varphi \colon \mathbb{R}^d \to \mathbb{R}$, defined coordinatewise by
$\mathbf{H}_\varphi(x)_i = \Delta_\Gamma(y \mapsto y_i)(x)$. -/
noncomputable def extrinsicMeanCurvatureVec (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ surfaceLaplacian φ (fun y ↦ y i) x

lemma extrinsicMeanCurvatureVec_def (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    extrinsicMeanCurvatureVec φ x = WithLp.toLp 2 fun i ↦ surfaceLaplacian φ (fun y ↦ y i) x := rfl

@[simp, grind =] lemma extrinsicMeanCurvatureVec_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    extrinsicMeanCurvatureVec φ x i = surfaceLaplacian φ (fun y ↦ y i) x := rfl

@[simp] lemma tangentProjMatrix_neg (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : tangentProjMatrix (-φ) x = tangentProjMatrix φ x := by
  have hg : gradient (-φ) x = -gradient φ x := by simp [gradient, fderiv_neg]
  ext i j; simp [tangentProjMatrix_apply, hg]

@[simp] lemma tangentialGrad_neg_left (φ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : tangentialGrad (-φ) u x = tangentialGrad φ u x := by
  rw [tangentialGrad_def, tangentialGrad_def, tangentProjMatrix_neg]

@[simp] lemma surfaceLaplacian_neg_left (φ u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : surfaceLaplacian (-φ) u x = surfaceLaplacian φ u x := by
  rw [surfaceLaplacian_def, surfaceLaplacian_def,
    show tangentialGrad (-φ) u = tangentialGrad φ u from funext (tangentialGrad_neg_left φ u)]

/-- Sign-flip invariance of the extrinsic mean curvature vector:
$\mathbf{H}_{-\varphi}(x) = \mathbf{H}_\varphi(x)$. -/
@[simp] theorem extrinsicMeanCurvatureVec_neg (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    extrinsicMeanCurvatureVec (-φ) x = extrinsicMeanCurvatureVec φ x := by ext i; simp

lemma hasGradientAt_coord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (stdBasisVec i) x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (stdBasisVec i) =
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i by ext v; simp [inner_stdBasisVec_left]]
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt

@[simp] lemma gradient_coord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) x = stdBasisVec i :=
  (hasGradientAt_coord i x).gradient

lemma tangentialGrad_coord (φ : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    tangentialGrad φ (fun y ↦ y i) x = matVecMul (tangentProjMatrix φ x) (stdBasisVec i) := by
  rw [tangentialGrad_def, gradient_coord]

/-- When $\|\nabla\varphi(x)\| = 1$ and $v$ is differentiable at $x$, the coordinate contraction
$\sum_i \langle \nabla_\Gamma x_i, \nabla_\Gamma v_i \rangle$ equals $\mathrm{div}_\Gamma v(x)$. -/
theorem sum_inner_tangentialGrad_coord_eq_tangentialDiv {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hnorm : ‖gradient φ x‖ = 1) (hv : DifferentiableAt ℝ v x) :
    (∑ i : Fin d, ⟪tangentialGrad φ (fun z ↦ z i) x, tangentialGrad φ (fun z ↦ v z i) x⟫) =
      tangentialDiv φ v x := by
  have hsum : (∑ i : Fin d,
      ⟪tangentialGrad φ (fun z ↦ z i) x, tangentialGrad φ (fun z ↦ v z i) x⟫) =
      ∑ i : Fin d, ⟪stdBasisVec i, fderiv ℝ v x
        (matVecMul (tangentProjMatrix φ x) (stdBasisVec i))⟫ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi : DifferentiableAt ℝ (fun z ↦ v z i) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt.comp x hv
    rw [tangentialGrad_coord, tangentialGrad_def,
      ← inner_matVecMul_of_isSymm (tangentProjMatrix_isSymm φ x),
      matVecMul_tangentProjMatrix_idempotent hnorm, real_inner_comm]
    have h1 : ⟪gradient (fun z ↦ v z i) x, matVecMul (tangentProjMatrix φ x) (stdBasisVec i)⟫ =
        fderiv ℝ (fun z ↦ v z i) x (matVecMul (tangentProjMatrix φ x) (stdBasisVec i)) := by
      change innerSL ℝ (gradient (fun z ↦ v z i) x)
        (matVecMul (tangentProjMatrix φ x) (stdBasisVec i)) = _
      rw [← fderiv_eq_innerSL_gradient hvi]
    rw [h1, fderiv_coord_eq_proj hv, inner_stdBasisVec_left]
  rw [hsum, tangentialDiv_eq_trace hv, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.trace_comp_comm',
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_stdBasisVec_left, stdBasisVec_eq_basisFun, ← matVecMul_def]

/-- On an open $C^2$ eikonal set $U$, $\Delta_\Gamma(y \mapsto y_i)(x) =
-\mathrm{tr}(H_\varphi(x))\,\nabla\varphi(x)_i$ at every $x \in U$. -/
theorem surfaceLaplacian_coord_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (i : Fin d) :
    surfaceLaplacian φ (fun y ↦ y i) x = -(euclideanHessian φ x).trace * gradient φ x i := by
  have hg := differentiableAt_gradient_of_contDiffAt_two ((hC2 x hx).contDiffAt (hU.mem_nhds hx))
  have hgi : DifferentiableAt ℝ (fun z ↦ gradient φ z i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt.comp x hg
  have hrew : tangentialGrad φ (fun y ↦ y i) =
      fun z ↦ stdBasisVec i - (gradient φ z i) • gradient φ z := funext fun z ↦ by
    rw [tangentialGrad_eq_sub, gradient_coord, inner_stdBasisVec_right]
  have hinner0 : ⟪gradient (fun z ↦ gradient φ z i) x, gradient φ x⟫ = 0 := by
    have h1 : ⟪gradient (fun z ↦ gradient φ z i) x, gradient φ x⟫ =
        fderiv ℝ (fun z ↦ gradient φ z i) x (gradient φ x) := by
      change innerSL ℝ (gradient (fun z ↦ gradient φ z i) x) (gradient φ x) = _
      rw [← fderiv_eq_innerSL_gradient hgi]
    rw [h1, fderiv_coord_eq_proj hg, fderiv_gradient_self_eq_zero hU hC2 heik hx, PiLp.zero_apply]
  have hsmul : DifferentiableAt ℝ (fun z ↦ (gradient φ z i) • gradient φ z) x := hgi.smul hg
  rw [surfaceLaplacian_def, hrew, euclideanDiv_sub (differentiableAt_const _) hsmul,
    euclideanDiv_const, euclideanDiv_smul hgi hg, hinner0, zero_add, zero_sub,
    ← trace_euclideanHessian_eq_euclideanDiv_gradient, mul_comm, neg_mul]

/-- On an open $C^2$ eikonal set $U$, the extrinsic mean curvature vector satisfies
$\mathbf{H}_\varphi(x) = -\mathrm{tr}(H_\varphi(x))\,\nabla\varphi(x)$ for every $x \in U$. -/
theorem extrinsicMeanCurvatureVec_eq_neg_trace_smul_gradient {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    extrinsicMeanCurvatureVec φ x = -(euclideanHessian φ x).trace • gradient φ x := by
  ext i; rw [extrinsicMeanCurvatureVec_apply, surfaceLaplacian_coord_eq hU hC2 heik hx i,
    PiLp.smul_apply, smul_eq_mul]

/-- On an open $C^2$ eikonal set $U$, $\mathrm{div}_\Gamma(\nabla\varphi)(x) =
\mathrm{tr}(H_\varphi(x))$ for every $x \in U$. -/
theorem tangentialDiv_gradient_eq_trace_euclideanHessian {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    tangentialDiv φ (gradient φ) x = (euclideanHessian φ x).trace := by
  rw [tangentialDiv_def, fderiv_gradient_self_eq_zero hU hC2 heik hx, inner_zero_left, sub_zero,
    trace_euclideanHessian_eq_euclideanDiv_gradient]

/-- Tangential-normal decomposition of `tangentialDiv` on an open $C^2$ eikonal set:
$\mathrm{div}_\Gamma F(x) = \mathrm{div}_\Gamma(P_\varphi F)(x) - \langle \mathbf{H}_\varphi(x),
F(x) \rangle$. -/
theorem tangentialDiv_eq_tangentialDiv_tangentProj_sub_inner_extrinsicMeanCurvatureVec
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) (hF : DifferentiableAt ℝ F x) :
    tangentialDiv φ F x =
      tangentialDiv φ (fun z ↦ matVecMul (tangentProjMatrix φ z) (F z)) x -
        ⟪extrinsicMeanCurvatureVec φ x, F x⟫ := by
  have hg := differentiableAt_gradient_of_contDiffAt_two ((hC2 x hx).contDiffAt (hU.mem_nhds hx))
  have hfn : DifferentiableAt ℝ (fun z ↦ ⟪gradient φ z, F z⟫) x := hg.inner ℝ hF
  have hrew : (fun z ↦ matVecMul (tangentProjMatrix φ z) (F z)) =
      fun z ↦ F z - ⟪gradient φ z, F z⟫ • gradient φ z :=
    funext fun z ↦ matVecMul_tangentProjMatrix φ z (F z)
  have hsmul : DifferentiableAt ℝ (fun z ↦ ⟪gradient φ z, F z⟫ • gradient φ z) x := hfn.smul hg
  rw [hrew, tangentialDiv_sub hF hsmul, tangentialDiv_smul hfn hg,
    inner_tangentialGrad_gradient_eq_zero (heik.2 x hx), zero_add,
    tangentialDiv_gradient_eq_trace_euclideanHessian hU hC2 heik hx,
    extrinsicMeanCurvatureVec_eq_neg_trace_smul_gradient hU hC2 heik hx, real_inner_smul_left]
  ring
end ExtrinsicMeanCurvature

/-! ### Rectifiability, finite Hausdorff measure, and approximate tangent hyperplane -/

section LevelSetRectifiability
variable {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {r R s : ℝ}

/-- Every level set of a continuous function on $\mathbb{R}^d$ is Borel measurable. -/
theorem measurableSet_levelSet (hcont : Continuous φ) (s : ℝ) : MeasurableSet (levelSet φ s) :=
  (isClosed_levelSet hcont s).measurableSet

/-- If `closedTube φ r` is compact and `φ` is continuous, then `levelSet φ s` is compact for every
$s$ with $|s| \le r$. -/
theorem isCompact_levelSet (hcont : Continuous φ) (hcomp : IsCompact (closedTube φ r))
    (hs : |s| ≤ r) : IsCompact (levelSet φ s) :=
  hcomp.of_isClosed_subset (isClosed_levelSet hcont s) (levelSet_subset_closedTube hs)

private lemma exists_local_straightening_homeomorph [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin d)}
    (hHy : H y = 0)
    (hH_strict : HasStrictFDerivAt H
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (ρ : ℝ),
      (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = H ∧
      y ∈ e.source ∧ 0 < ρ ∧ closedBall 0 ρ ⊆ e.target ∧
      LipschitzOnWith (4 / 3) e.symm e.target ∧
      AntilipschitzWith (3 / 2) (e.target.domRestrict e.symm) ∧
      HasFDerivAt e.symm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
  let f' := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))
  obtain ⟨S₀, hS₀_nhds, hS₀_app⟩ :=
    hH_strict.approximates_deriv_on_nhds (c := (1 / 4 : ℝ≥0)) (Or.inr (by norm_num))
  obtain ⟨V₁, hV₁_sub, hV₁_open, hyV₁⟩ := _root_.mem_nhds_iff.mp hS₀_nhds
  have hV₁_app := hS₀_app.mono_set hV₁_sub
  have hN_eq : ‖(f'.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖₊ = 1 :=
    Subtype.ext ContinuousLinearMap.norm_id
  have hc : Subsingleton (EuclideanSpace ℝ (Fin d)) ∨
      (1 / 4 : ℝ≥0) < ‖(f'.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖₊⁻¹ :=
    Or.inr (by rw [hN_eq]; norm_num)
  let e := hV₁_app.toOpenPartialHomeomorph H V₁ hc hV₁_open
  have he_coe : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = H :=
    hV₁_app.toOpenPartialHomeomorph_coe H V₁ hc hV₁_open
  have hy_src : y ∈ e.source := by rwa [hV₁_app.toOpenPartialHomeomorph_source H V₁ hc hV₁_open]
  have h0_target : (0 : EuclideanSpace ℝ (Fin d)) ∈ e.target := by
    rw [← hHy, ← he_coe]; exact e.map_source hy_src
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_target.mem_nhds h0_target)
  have h14 : (1 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hc_val : ‖(f'.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖₊ *
      (‖(f'.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖₊⁻¹ - (1 / 4 : ℝ≥0))⁻¹ *
      (1 / 4 : ℝ≥0) = (1 / 3 : ℝ≥0) := by
    rw [hN_eq]; ext; simp only [inv_one, one_mul, NNReal.coe_mul, NNReal.coe_inv]
    rw [NNReal.coe_sub h14]; norm_num
  have hinv_app : ApproximatesLinearOn e.symm
      (f' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) e.target (1 / 3) := by
    rw [show (e.symm : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (hV₁_app.toPartialEquiv hc).symm from rfl,
      hV₁_app.toOpenPartialHomeomorph_target H V₁ hc hV₁_open, ← hc_val]
    exact hV₁_app.to_inv hc
  have hsymm_lip : LipschitzOnWith (4 / 3) e.symm e.target := by
    have hl := hinv_app.lipschitzWith
    rw [show ‖(f' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖₊ = 1 from hN_eq,
      show (1 : ℝ≥0) + 1 / 3 = 4 / 3 by norm_num] at hl
    exact lipschitzOnWith_iff_restrict.mpr hl
  have h13 : (1 / 3 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hc_anti : (‖(f'.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖₊⁻¹ -
      (1 / 3 : ℝ≥0))⁻¹ = (3 / 2 : ℝ≥0) := by
    rw [hN_eq]; ext; simp only [inv_one, NNReal.coe_inv]; rw [NNReal.coe_sub h13]; norm_num
  have hsymm_anti : AntilipschitzWith (3 / 2) (e.target.domRestrict e.symm) := by
    rw [← hc_anti]; exact hinv_app.antilipschitzWith (Or.inr (by rw [hN_eq]; norm_num))
  have hsymm_fd : HasFDerivAt e.symm (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
    have hev : ∀ᶠ x in 𝓝 y, e.symm (H x) = x := by
      simpa only [he_coe] using e.eventually_left_inverse hy_src
    have hst := hH_strict.to_local_left_inverse hev; rw [hHy] at hst; exact hst.hasFDerivAt
  exact ⟨e, ρ, he_coe, hy_src, hρ_pos, hρ_sub, hsymm_lip, hsymm_anti, hsymm_fd⟩

private lemma exists_local_bilipschitz_chart_of_contDiffAt {y : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 1 φ y) (hnorm : ‖gradient φ y‖ = 1) (hy : y ∈ levelSet φ s) :
    ∃ (V₀ : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
      (Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d))
      (eT : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] ↥(ℝ ∙ gradient φ y)ᗮ),
      IsOpen V₀ ∧ y ∈ V₀ ∧ 0 < ρ ∧ Φ 0 = y ∧ LipschitzOnWith (4 / 3) Φ (closedBall 0 ρ) ∧
      AntilipschitzWith (3 / 2) ((ball 0 ρ).domRestrict Φ) ∧
      HasFDerivAt Φ
        ((ℝ ∙ gradient φ y)ᗮ.subtypeL.comp eT.toLinearIsometry.toContinuousLinearMap) 0 ∧
      Φ '' ball 0 ρ = V₀ ∩ levelSet φ s := by
  set n₀ : EuclideanSpace ℝ (Fin d) := gradient φ y
  have hn_ne : n₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨n₀, 0, hn_ne⟩⟩
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ n₀)ᗮ
  have hfin_T : finrank ℝ T = d - 1 := by
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n₀)
    rw [finrank_span_singleton hn_ne, finrank_euclideanSpace_fin] at h2
    change finrank ℝ (ℝ ∙ n₀)ᗮ = d - 1; omega
  let eT : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] T :=
    ((stdOrthonormalBasis ℝ T).reindex (finCongr hfin_T)).repr.symm
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ z - s - ⟪n₀, z - y⟫
  let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ (z - y) + q z • n₀
  have hHy : H y = 0 := by simp [H, q, mem_levelSet_iff.mp hy]
  have hH_inner (z : EuclideanSpace ℝ (Fin d)) : ⟪n₀, H z⟫ = φ z - s := by
    have hn_sq : ⟪n₀, n₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    simp only [H, q, inner_add_right, real_inner_smul_right, hn_sq, mul_one]; ring
  have hφ_strict : HasStrictFDerivAt φ (innerSL ℝ n₀) y :=
    hφ.hasStrictFDerivAt (hasFDerivAt_innerSL_gradient (hφ.differentiableAt one_ne_zero))
      one_ne_zero
  have hsub_y : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasStrictFDerivAt_id (𝕜 := ℝ) y).sub_const y
  have hq_strict : HasStrictFDerivAt q (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y := by
    have hlin : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪n₀, z - y⟫)
        (innerSL ℝ n₀) y := by
      rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪n₀, z - y⟫) =
          fun z ↦ (innerSL ℝ n₀) z - ⟪n₀, y⟫ from funext fun z ↦ inner_sub_right n₀ z y]
      exact (ContinuousLinearMap.hasStrictFDerivAt (𝕜 := ℝ) (innerSL ℝ n₀) (x := y)).sub_const
        ⟪n₀, y⟫
    simpa only [sub_self] using (hφ_strict.sub_const s).fun_sub hlin
  have hH_strict : HasStrictFDerivAt H
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) y := by
    convert hsub_y.add (hq_strict.smul_const n₀) using 1; ext v; simp
  obtain ⟨e, ρ, he_coe, hy_src, hρ_pos, hρ_sub, hsymm_lip, hsymm_anti, hsymm_fd⟩ :=
    exists_local_straightening_homeomorph hHy hH_strict
  let ιT : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    T.subtypeL.comp eT.toLinearIsometry.toContinuousLinearMap
  have hιT_iso : Isometry ιT := isometry_subtype_coe.comp eT.isometry
  let Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) := e.symm ∘ ιT
  let V₀ : Set (EuclideanSpace ℝ (Fin d)) := e.source ∩ e ⁻¹' ball 0 ρ
  have hιT_cb : MapsTo ιT (closedBall 0 ρ) e.target := fun u hu ↦ hρ_sub (by
    rw [mem_closedBall_zero_iff] at hu ⊢; simpa [ιT, Submodule.norm_coe, eT.norm_map] using hu)
  have hιT_b : MapsTo ιT (ball 0 ρ) e.target := fun u hu ↦ hιT_cb (ball_subset_closedBall hu)
  have hΦ_fd : HasFDerivAt Φ ιT 0 := by
    rw [← map_zero ιT] at hsymm_fd
    simpa [Φ] using hsymm_fd.comp (0 : EuclideanSpace ℝ (Fin (d - 1))) ιT.hasFDerivAt
  refine ⟨V₀, ρ, Φ, eT, e.isOpen_inter_preimage isOpen_ball,
    ⟨hy_src, by rw [mem_preimage, he_coe, hHy]; exact mem_ball_self hρ_pos⟩, hρ_pos,
    by dsimp only [Φ, Function.comp_apply]; rw [map_zero, ← hHy, ← he_coe]; exact e.left_inv hy_src,
    by simpa [Φ, mul_one] using hsymm_lip.comp hιT_iso.lipschitzWith.lipschitzOnWith hιT_cb,
    fun u₁ u₂ ↦ by
      simpa [Φ, Subtype.edist_eq, domRestrict_apply, hιT_iso.edist_eq] using
        hsymm_anti ⟨ιT u₁.1, hιT_b u₁.2⟩ ⟨ιT u₂.1, hιT_b u₂.2⟩, hΦ_fd, ?_⟩
  ext z; constructor
  · rintro ⟨u, hu, rfl⟩; have htarget : ιT u ∈ e.target := hιT_b hu
    have he_eq : H (e.symm (ιT u)) = ιT u := by rw [← he_coe]; exact e.right_inv htarget
    have hnorm_u : ‖ιT u‖ < ρ := by
      simpa [ιT, Submodule.norm_coe, eT.norm_map] using mem_ball_zero_iff.mp hu
    have horth : ⟪n₀, ιT u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (eT u).2
    refine ⟨⟨e.map_target htarget, by
      dsimp only [Φ, Function.comp_apply]
      rw [mem_preimage, he_coe, he_eq, mem_ball_zero_iff]; exact hnorm_u⟩, ?_⟩
    dsimp only [Φ, Function.comp_apply]
    have hφz := hH_inner (e.symm (ιT u)); rw [mem_levelSet_iff]; rw [he_eq, horth] at hφz; linarith
  · rintro ⟨⟨hz_src, hz_ball⟩, hz_lev⟩
    have hHz_ball : H z ∈ ball 0 ρ := by rwa [mem_preimage, he_coe] at hz_ball
    have hHz_T : H z ∈ T := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hH_inner z,
        mem_levelSet_iff.mp hz_lev, sub_self]
    refine ⟨eT.symm ⟨H z, hHz_T⟩,
      by rw [mem_ball_zero_iff]; simpa using mem_ball_zero_iff.mp hHz_ball, ?_⟩
    dsimp only [Φ, Function.comp_apply]
    rw [show ιT (eT.symm ⟨H z, hHz_T⟩) = H z by simp [ιT], ← he_coe]; exact e.left_inv hz_src

/-- At any regular unit-gradient point $y \in \mathrm{levelSet}\,\varphi\,s$ where $\varphi$ is
$C^1$, $(\mathbb{R} \cdot \nabla\varphi(y))^\perp$ is an approximate tangent $(d - 1)$-plane. -/
theorem isApproximateTangentPlaneAt_levelSet_of_contDiffAt {y : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 1 φ y) (hnorm : ‖gradient φ y‖ = 1) (hy : y ∈ levelSet φ s) :
    MeasureTheory.IsApproximateTangentPlaneAt (d - 1) (levelSet φ s) y (ℝ ∙ gradient φ y)ᗮ := by
  obtain ⟨V₀, ρ, Φ, eT, hV₀_open, hyV₀, hρ_pos, hΦ0, hΦ_lip_cb, hΦ_anti, hΦ_fd, hΦ_img⟩ :=
    exists_local_bilipschitz_chart_of_contDiffAt hφ hnorm hy
  let k := d - 1; let T : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ gradient φ y)ᗮ
  let ιT : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    T.subtypeL.comp eT.toLinearIsometry.toContinuousLinearMap
  have hrange : LinearMap.range ιT.toLinearMap = T := by
    ext w; exact ⟨by rintro ⟨u, rfl⟩; exact (eT u).2, fun hw ↦ ⟨eT.symm ⟨w, hw⟩, by simp [ιT]⟩⟩
  have hdimT : finrank ℝ T = k := by
    simpa [finrank_euclideanSpace_fin] using eT.toLinearEquiv.finrank_eq.symm
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hV₀_open.mem_nhds hyV₀)
  have hloc_eq {r' : ℝ} (hr : r' ≤ r₀) :
      levelSet φ s ∩ closedBall y r' = Φ '' ball 0 ρ ∩ closedBall (Φ 0) r' := by
    rw [hΦ0, hΦ_img]; ext z; simp only [mem_inter_iff]
    exact ⟨fun ⟨hzL, hzB⟩ ↦ ⟨⟨hr₀_sub (closedBall_subset_closedBall hr hzB), hzL⟩, hzB⟩,
      fun ⟨⟨_, hzL⟩, hzB⟩ ↦ ⟨hzL, hzB⟩⟩
  have hd0 : Tendsto (fun r' ↦ μHE[k] (ball (0 : EuclideanSpace ℝ (Fin k)) ρ ∩ closedBall 0 r') /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r')) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hρ_pos] with r' ⟨hr_pos, hr_lt⟩
    rw [inter_eq_right.mpr (closedBall_subset_ball hr_lt),
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact (ENNReal.div_self ((measure_ball_pos volume _ hr_pos).trans_le
      (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne).symm
  rw [MeasureTheory.isApproximateTangentPlaneAt_iff]; refine ⟨hdimT, ?_, fun ε hε ↦ ?_⟩
  · have hliminf := (hΦ_lip_cb.mono ball_subset_closedBall)
      |>.le_liminf_euclideanHausdorffMeasure_image_inter_closedBall_div hΦ_anti
      (by norm_num) (by norm_num) (mem_ball_self hρ_pos) hd0
    have hcongr : (fun r' ↦ μHE[k] (Φ '' ball 0 ρ ∩ closedBall (Φ 0) r') /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r')) =ᶠ[𝓝[>] 0]
        fun r' ↦ μHE[k] (levelSet φ s ∩ closedBall y r') /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r') := by
      filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r' ⟨_, hr_lt⟩; rw [hloc_eq hr_lt.le]
    rw [← Filter.limsup_congr hcongr]
    exact ((ENNReal.inv_pos.mpr (ENNReal.pow_ne_top ENNReal.coe_ne_top)).trans_le hliminf).trans_le
      (liminf_le_limsup ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩
        ⟨0, Eventually.of_forall fun _ ↦ zero_le⟩)
  · obtain ⟨r₁, hr₁_pos, hcone⟩ := hΦ_fd.hasFDerivWithinAt.exists_pos_forall_infDist_range_le
      (mem_ball_self hρ_pos) hΦ_anti hε
    rw [hrange, hΦ0] at hcone; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀_pos hr₁_pos)] with r' ⟨_, hr_lt⟩
    have hempty : {z ∈ levelSet φ s ∩ closedBall y r' |
        ε * dist z y < infDist (z - y) (T : Set (EuclideanSpace ℝ (Fin d)))} = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨hzLB, hlt⟩ ↦ by
        have hz' : z ∈ Φ '' ball 0 ρ ∩ closedBall (Φ 0) r' := by
          rwa [← hloc_eq (hr_lt.le.trans (min_le_left _ _))]
        exact not_lt_of_ge (hcone z hz'.1 ((mem_closedBall.mp (hΦ0 ▸ hz'.2)).trans_lt
          (hr_lt.trans_le (min_le_right _ _)))) hlt
    rw [hempty, measure_empty, ENNReal.zero_div]

/-- On an open $C^2$ eikonal tube `openTube φ R` ($r < R$), at every $y \in \mathrm{levelSet}\,
\varphi\,s$ ($|s| \le r$), $(\mathbb{R} \cdot \nabla\varphi(y))^\perp$ is an approximate tangent
$(d - 1)$-plane of `levelSet φ s`. -/
theorem isApproximateTangentPlaneAt_levelSet (hrR : r < R) (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R)) (hs : |s| ≤ r)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ levelSet φ s) :
    MeasureTheory.IsApproximateTangentPlaneAt (d - 1) (levelSet φ s) y (ℝ ∙ gradient φ y)ᗮ := by
  have hy_tube : y ∈ openTube φ R := levelSet_subset_openTube (hs.trans_lt hrR) hy
  exact isApproximateTangentPlaneAt_levelSet_of_contDiffAt
    (((hC2.of_le (by norm_num)) y hy_tube).contDiffAt ((isOpen_openTube hcont R).mem_nhds hy_tube))
    (heik.2 y hy_tube) hy

private lemma isCountableLipschitzImage_and_measure_lt_top_levelSet (hrR : r < R)
    (hcont : Continuous φ) (hC2 : ContDiffOn ℝ 2 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r)) (hs : |s| ≤ r) :
    MeasureTheory.IsCountableLipschitzImage (d - 1) (levelSet φ s) ∧
      μHE[d - 1] (levelSet φ s) < ⊤ := by
  have hK : IsCompact (levelSet φ s) := isCompact_levelSet hcont hcomp hs
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hchart (y : levelSet φ s) : ∃ (V₀ : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ)
      (Φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)),
      IsOpen V₀ ∧ y.1 ∈ V₀ ∧ LipschitzOnWith (4 / 3) Φ (closedBall 0 ρ) ∧
      V₀ ∩ levelSet φ s ⊆ Φ '' closedBall 0 ρ := by
    have hy_tube : y.1 ∈ openTube φ R := levelSet_subset_openTube (hs.trans_lt hrR) y.2
    obtain ⟨V₀, ρ, Φ, _, hV₀_open, hyV₀, _, _, hΦ_lip, _, _, hΦ_img⟩ :=
      exists_local_bilipschitz_chart_of_contDiffAt
        (((hC2.of_le (by norm_num)) y.1 hy_tube).contDiffAt (hU.mem_nhds hy_tube))
        (heik.2 y.1 hy_tube) y.2
    exact ⟨V₀, ρ, Φ, hV₀_open, hyV₀, hΦ_lip, hΦ_img ▸ image_mono ball_subset_closedBall⟩
  choose V₀ ρ Φ hV₀_open hyV₀ hΦ_lip hsub using hchart
  obtain ⟨F_fin, hcover⟩ := hK.elim_finite_subcover V₀ hV₀_open fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, hyV₀ ⟨x, hx⟩⟩
  have hinc : levelSet φ s ⊆ ⋃ y ∈ F_fin, Φ y '' closedBall 0 (ρ y) := fun x hx ↦ by
    obtain ⟨y, hyF, hxV⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion₂.mpr ⟨y, hyF, hsub y ⟨hxV, hx⟩⟩
  refine ⟨(MeasureTheory.IsCountableLipschitzImage.sUnion
      (F_fin.finite_toSet.image fun y ↦ Φ y '' closedBall 0 (ρ y)).countable ?_).mono fun x hx ↦ ?_,
    lt_of_le_of_lt ((measure_mono hinc).trans (measure_biUnion_finset_le F_fin _))
      (ENNReal.sum_lt_top.mpr fun y _ ↦ ?_)⟩
  · rintro _ ⟨y, _, rfl⟩
    exact MeasureTheory.IsCountableLipschitzImage.of_lipschitzOnWith (hΦ_lip y)
  · obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hinc hx)
    exact mem_sUnion.mpr ⟨Φ y '' closedBall 0 (ρ y), ⟨y, hyF, rfl⟩, hxy⟩
  · refine lt_of_le_of_lt ((hΦ_lip y).euclideanHausdorffMeasure_image_le (d - 1)) ?_
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) measure_closedBall_lt_top

/-- Under compact closed-tube hypotheses, every `levelSet φ s` ($|s| \le r < R$) is strictly
countably $(d - 1)$-rectifiable (`MeasureTheory.IsCountableLipschitzImage (d - 1)`). -/
theorem isCountableLipschitzImage_levelSet (hrR : r < R) (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    (hcomp : IsCompact (closedTube φ r)) (hs : |s| ≤ r) :
    MeasureTheory.IsCountableLipschitzImage (d - 1) (levelSet φ s) :=
  (isCountableLipschitzImage_and_measure_lt_top_levelSet hrR hcont hC2 heik hcomp hs).1

/-- Under compact closed-tube hypotheses, every `levelSet φ s` ($|s| \le r < R$) is countably
$(d - 1)$-rectifiable (`TauCeti.CountablyRectifiable (d - 1)`). -/
theorem countablyRectifiable_levelSet (hrR : r < R) (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    (hcomp : IsCompact (closedTube φ r)) (hs : |s| ≤ r) :
    TauCeti.CountablyRectifiable (d - 1) (levelSet φ s) :=
  (isCountableLipschitzImage_levelSet hrR hcont hC2 heik hcomp hs).countablyRectifiable

/-- Under compact closed-tube hypotheses, every `levelSet φ s` ($|s| \le r < R$) has finite
$(d - 1)$-dimensional Euclidean Hausdorff measure `μHE[d - 1] (levelSet φ s) < ⊤`. -/
theorem euclideanHausdorffMeasure_levelSet_lt_top (hrR : r < R) (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    (hcomp : IsCompact (closedTube φ r)) (hs : |s| ≤ r) : μHE[d - 1] (levelSet φ s) < ⊤ :=
  (isCountableLipschitzImage_and_measure_lt_top_levelSet hrR hcont hC2 heik hcomp hs).2
end LevelSetRectifiability

/-! ### Parallel level-set Jacobian transfer and closed-hypersurface tangential divergence -/

section ParallelTransferAndTangentialDiv
variable {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {r R s : ℝ}

private lemma integral_euclideanDiv_eq_zero
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : ContDiff ℝ 1 G) (hG_cs : HasCompactSupport G) :
    Integrable (euclideanDiv G) volume ∧ ∫ x, euclideanDiv G x = 0 := by
  rcases d with _ | n
  · rw [show euclideanDiv G = 0 from funext fun _ ↦ by simp [euclideanDiv_def]]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · let e : (Fin (n + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm
    let Y : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ e.symm (G (e u))
    have hdivY := MeasureTheory.integral_divergence_eq_zero (n := n) (F := ℝ)
      (e.symm.contDiff.comp (hG.comp e.contDiff))
      ((hG_cs.comp_homeomorph e.toHomeomorph).comp_left (map_zero e.symm))
    have hdiv_eq (u : Fin (n + 1) → ℝ) :
        (∑ i : Fin (n + 1), fderiv ℝ Y u (Pi.single i 1) i) = euclideanDiv G (e u) := by
      have hGu : DifferentiableAt ℝ G (e u) := hG.differentiable one_ne_zero (e u)
      rw [euclideanDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomp : HasFDerivAt Y (e.symm.toContinuousLinearMap.comp
          ((fderiv ℝ G (e u)).comp e.toContinuousLinearMap)) u :=
        (e.symm.hasFDerivAt.comp (e u) hGu.hasFDerivAt).comp u e.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        fderiv_coord_eq_proj hGu]
      have hei : e (Pi.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [e, PiLp.single_apply]
      change (e.symm (fderiv ℝ G (e u) (e (Pi.single i 1)))) i = _; rw [hei]; rfl
    have he_mp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    refine ⟨(he_mp.integrable_comp_emb he_emb).mp
      (hdivY.1.congr (Eventually.of_forall hdiv_eq)), ?_⟩
    rw [← he_mp.integral_comp he_emb (euclideanDiv G)]
    exact (integral_congr_ae (Eventually.of_forall hdiv_eq)).symm.trans hdivY.2

private lemma exists_lipschitzOnWith_levelShiftMap (hrR : r < R) (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r)) (hs : |s| ≤ r) :
    ∃ K : ℝ≥0, LipschitzOnWith K (levelShiftMap φ s) (levelSet φ 0) := by
  have hr0 : 0 ≤ r := (abs_nonneg s).trans hs
  have hK0 : IsCompact (levelSet φ 0) := isCompact_levelSet hcont hcomp (by simpa using hr0)
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  obtain ⟨ψ, hψ_sm, -, hψ1, hψ_cpt, hψ_ts⟩ := hK0.exists_contDiff_cutoff_eventuallyEq_one hU
    (levelSet_subset_openTube (by simpa using hr0.trans_lt hrR))
  let g_cut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ψ z • (s • gradient φ z)
  have hg_c1 : ContDiff ℝ 1 g_cut :=
    ((contDiffOn_gradient_of_contDiffOn (n := 1) hU hC2).const_smul s)
      |>.contDiff_smul_of_tsupport_subset hU (hψ_sm.of_le (by simp)).contDiffOn hψ_ts
  obtain ⟨L₀, hL₀⟩ := hg_c1.lipschitzWith_of_hasCompactSupport hψ_cpt.smul_right one_ne_zero
  have hScut_eq : ∀ y ∈ levelSet φ 0, levelShiftMap φ s y = y + g_cut y := fun y hy ↦ by
    rw [levelShiftMap_def]; simp [g_cut, (hψ1 y hy).self_of_nhds]
  exact ⟨1 + L₀, fun x hx y hy ↦ by
    rw [hScut_eq x hx, hScut_eq y hy]; exact (LipschitzWith.id.add hL₀) x y⟩

private lemma normDet_weingartenShiftMatrix_subtype (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R)) (hs : |s| < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ levelSet φ 0) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (weingartenShiftMatrix φ s y)).comp
        (ℝ ∙ gradient φ y)ᗮ.subtypeL).normDet = (weingartenShiftMatrix φ s y).det ∧
      (weingartenShiftMatrix φ s y).det * tubeJacobian φ (levelShiftMap φ s y) = 1 := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hy_tube : y ∈ openTube φ R :=
    levelSet_subset_openTube (by simpa using (abs_nonneg s).trans_lt hs) hy
  have hd1 : 1 ≤ d := one_le_of_isEikonalOn_nonempty heik hy_tube
  set e : EuclideanSpace ℝ (Fin d) := gradient φ y
  have he : ‖e‖ = 1 := heik.2 y hy_tube
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he; exact zero_ne_one he
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ e)ᗮ
  set W := weingartenShiftMatrix φ s y
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) W
  have hAe : A e = e := by
    rw [← matVecMul_def]; exact matVecMul_weingartenShiftMatrix_gradient_eq hU hC2 heik hy_tube s
  have hW_symm := weingartenShiftMatrix_isSymm ((hC2 y hy_tube).contDiffAt (hU.mem_nhds hy_tube)) s
  have horth (u : T) : ⟪e, A u.1⟫ = 0 := by
    rw [← matVecMul_def, ← inner_matVecMul_of_isSymm hW_symm, matVecMul_def, hAe]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2
  let ι_lin : WithLp 2 (ℝ × T) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin d)) e).coprod T.subtype) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (ℝ × T)).toLinearMap
  let ι : WithLp 2 (ℝ × T) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := ι_lin
      norm_map' := fun p ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have horth_p :
            ⟪(WithLp.ofLp p).1 • e, ((WithLp.ofLp p).2 : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
          rw [real_inner_smul_left,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp (WithLp.ofLp p).2.2, mul_zero]
        change ‖(WithLp.ofLp p).1 • e + ((WithLp.ofLp p).2 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = _
        rw [norm_add_sq_real, horth_p, mul_zero, add_zero, norm_smul, he, mul_one,
          WithLp.prod_norm_sq_eq_of_L2]; rfl }
  have hcomp_eq : A.toLinearMap ∘ₗ ι.toLinearMap =
      (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin d)) e).coprod
        (A.toLinearMap ∘ₗ T.subtype) ∘ₗ (WithLp.linearEquiv 2 ℝ (ℝ × T)).toLinearMap := by
    refine LinearMap.ext fun p ↦ ?_
    change A ((WithLp.ofLp p).1 • e + ((WithLp.ofLp p).2 : EuclideanSpace ℝ (Fin d))) =
      (WithLp.ofLp p).1 • e + A ((WithLp.ofLp p).2 : EuclideanSpace ℝ (Fin d))
    rw [map_add, map_smul, hAe]
  have hfin_T : finrank ℝ T = d - 1 := by
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he_ne, finrank_euclideanSpace_fin] at h2
    change finrank ℝ (ℝ ∙ e)ᗮ = d - 1; omega
  have hfin_eq : finrank ℝ (WithLp 2 (ℝ × T)) = finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × T)).finrank_eq, finrank_prod, Module.finrank_self, hfin_T,
      finrank_euclideanSpace_fin]; omega
  have hnd_eq : (A.comp T.subtypeL).normDet = A.toLinearMap.normDet := by
    change (A.toLinearMap ∘ₗ T.subtype).normDet = _
    rw [← LinearMap.normDet_toSpanSingleton_coprod he horth, ← hcomp_eq,
      LinearMap.normDet_comp_of_finrank_eq _ _ hfin_eq, ι.normDet_eq_one, mul_one]
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A.toLinearMap = W := by
    ext i j; simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, A,
      ContinuousLinearMap.coe_coe, ← matVecMul_def, ← stdBasisVec_eq_basisFun,
      matVecMul_stdBasisVec_apply]
  have hA_nd : A.toLinearMap.normDet = |W.det| := by
    rw [A.toLinearMap.normDet_eq_norm_det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ), hmat, Real.norm_eq_abs]
  set x := levelShiftMap φ s y
  have hx_lev : x ∈ levelSet φ s := levelShiftMap_mem_levelSet hcont hC2 heik hs hy
  have hdet_mul : (weingartenRetractMatrix φ s x).det * W.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det
      (weingartenRetractMatrix_mul_weingartenShiftMatrix_of_shift hcont hC2 heik hy_tube
        (h := s) (by simpa [mem_levelSet_iff.mp hy] using hs))
  have hJ_eq : tubeJacobian φ x = (weingartenRetractMatrix φ s x).det := by
    rw [tubeJacobian_def, mem_levelSet_iff.mp hx_lev]
  have hJ_pos : 0 < tubeJacobian φ x :=
    tubeJacobian_pos hcont hC2 heik (levelSet_subset_openTube hs hx_lev)
  have hW_pos : 0 < W.det := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (hJ_eq ▸ hJ_pos.le) hle]
  rw [hnd_eq, hA_nd, abs_of_pos hW_pos]; exact ⟨rfl, by rw [hJ_eq, mul_comm, hdet_mul]⟩

/-- Along `levelSet φ 0` ($|s| \le r < R$), at $\mathcal{H}^{d-1}$-almost every $y$, the
approximate tangential Jacobian of `levelShiftMap φ s` equals $\det W^+_{\varphi,s}(y)$ and its
product with `tubeJacobian φ (levelShiftMap φ s y)` equals $1$. -/
theorem ae_approxTangentialJacobian_levelShiftMap (hrR : r < R) (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    (hcomp : IsCompact (closedTube φ r)) (hs : |s| ≤ r) :
    ∀ᵐ y ∂μHE[d - 1], y ∈ levelSet φ 0 →
      MeasureTheory.approxTangentialJacobian (d - 1) (levelShiftMap φ s) (levelSet φ 0) y =
        (weingartenShiftMatrix φ s y).det ∧
      MeasureTheory.approxTangentialJacobian (d - 1) (levelShiftMap φ s) (levelSet φ 0) y *
        tubeJacobian φ (levelShiftMap φ s y) = 1 := by
  have hr0 : 0 ≤ r := (abs_nonneg s).trans hs; have hsR : |s| < R := hs.trans_lt hrR
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hM_meas : MeasurableSet (levelSet φ 0) := measurableSet_levelSet hcont 0
  have hM_rect :=
    countablyRectifiable_levelSet (s := 0) hrR hcont hC2 heik hcomp (by simpa using hr0)
  have hM_fin := euclideanHausdorffMeasure_levelSet_lt_top (s := 0) hrR hcont hC2 heik hcomp
    (by simpa using hr0)
  have _ : IsFiniteMeasure (μHE[d - 1].restrict (levelSet φ 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hM_fin⟩
  obtain ⟨K_s, hLip_s⟩ := exists_lipschitzOnWith_levelShiftMap hrR hcont hC2 hcomp hs
  filter_upwards [MeasureTheory.ae_isApproxTangentialFDerivAt_approxTangentialFDeriv
    hM_rect hM_meas.nullMeasurableSet hLip_s] with y hy_rad hy0
  obtain ⟨⟨_, hP_uniq⟩, ⟨_, hL_uniq⟩, _, _⟩ := hy_rad hy0
  have hy_tube : y ∈ openTube φ R := levelSet_subset_openTube (by simpa using hr0.trans_lt hrR) hy0
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ gradient φ y)ᗮ
  have hTan := isApproximateTangentPlaneAt_levelSet hrR hcont hC2 heik (by simpa using hr0) hy0
  have hfd_S := hasFDerivAt_levelShiftMap
    (differentiableAt_gradient_of_contDiffAt_two
      ((hC2 y hy_tube).contDiffAt (hU.mem_nhds hy_tube))) s
  have hcomp_sub :
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (weingartenShiftMatrix φ s y)).comp T.starProjection).comp
        T.subtypeL =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (weingartenShiftMatrix φ s y)).comp T.subtypeL := by
    ext u; simp [T.starProjection_eq_self_iff.mpr u.2]
  obtain ⟨hnd, hprod⟩ := normDet_weingartenShiftMatrix_subtype hcont hC2 heik hsR hy0
  rw [MeasureTheory.approxTangentialJacobian_def, (hP_uniq T hTan).symm,
    (hL_uniq _ (hfd_S.isApproxTangentialFDerivAt hTan)).symm, hcomp_sub, hnd]
  exact ⟨rfl, hprod⟩

/-- **Parallel level-set tube-Jacobian transfer formula**: for $|s| \le r < R$ and any Banach-valued
map $g \colon \mathbb{R}^d \to V$, integrating $J_\varphi(x) \bullet g(P_\varphi(x))$ over
`levelSet φ s` equals integrating $g(y)$ over `levelSet φ 0`. -/
theorem setIntegral_levelSet_tubeJacobian_smul_comp_closestPointMap {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (hrR : r < R) (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    (hcomp : IsCompact (closedTube φ r)) (hs : |s| ≤ r) (g : EuclideanSpace ℝ (Fin d) → V) :
    ∫ x in levelSet φ s, tubeJacobian φ x • g (closestPointMap φ x) ∂μHE[d - 1] =
      ∫ y in levelSet φ 0, g y ∂μHE[d - 1] := by
  have hr0 : 0 ≤ r := (abs_nonneg s).trans hs; have hsR : |s| < R := hs.trans_lt hrR
  have hM_meas : MeasurableSet (levelSet φ 0) := measurableSet_levelSet hcont 0
  have hM_rect :=
    countablyRectifiable_levelSet (s := 0) hrR hcont hC2 heik hcomp (by simpa using hr0)
  have hM_fin := euclideanHausdorffMeasure_levelSet_lt_top (s := 0) hrR hcont hC2 heik hcomp
    (by simpa using hr0)
  have _ : IsFiniteMeasure (μHE[d - 1].restrict (levelSet φ 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hM_fin⟩
  obtain ⟨K_s, hLip_s⟩ := exists_lipschitzOnWith_levelShiftMap hrR hcont hC2 hcomp hs
  have himg : levelShiftMap φ s '' levelSet φ 0 = levelSet φ s := by
    ext x; exact ⟨by rintro ⟨y, hy0, rfl⟩; exact levelShiftMap_mem_levelSet hcont hC2 heik hsR hy0,
      fun hx ↦ ⟨levelRetractMap φ s x, levelRetractMap_mem_levelSet_zero hcont hC2 heik hsR hx,
        levelShiftMap_levelRetractMap hcont hC2 heik hsR hx⟩⟩
  have hinj : InjOn (levelShiftMap φ s) (levelSet φ 0) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    rw [← levelRetractMap_levelShiftMap hcont hC2 heik hsR hy₁,
      ← levelRetractMap_levelShiftMap hcont hC2 heik hsR hy₂, heq]
  rw [← himg, MeasureTheory.integral_image_eq_integral_approxTangentialJacobian_smul
    hM_meas hM_rect hLip_s hinj]
  refine setIntegral_congr_ae hM_meas
    ((ae_approxTangentialJacobian_levelShiftMap hrR hcont hC2 heik hcomp hs).mono fun y hy hy0 ↦ ?_)
  have hcp : closestPointMap φ (levelShiftMap φ s y) = y := by
    rw [closestPointMap_eq_levelRetractMap_of_mem_levelSet
      (levelShiftMap_mem_levelSet hcont hC2 heik hsR hy0)]
    exact levelRetractMap_levelShiftMap hcont hC2 heik hsR hy0
  rw [smul_smul, (hy hy0).2, one_smul, hcp]

private lemma signed_coarea_openTube (hrR : r < R) (hcont : Continuous φ)
    (heik : IsEikonalOn φ (openTube φ R)) {D : EuclideanSpace ℝ (Fin d) → ℝ}
    (hD_cont : Continuous D) (hD_int : Integrable D volume) :
    ∫ x in openTube φ r, D x =
      ∫ s' : ℝ, ∫ x in openTube φ r ∩ φ ⁻¹' {s'}, D x ∂μHE[d - 1] := by
  have hUR := isOpen_openTube hcont R; have hUr := isOpen_openTube hcont r
  have hsub_R : openTube φ r ⊆ openTube φ R := fun _ hx ↦ (mem_openTube_iff.mp hx).trans hrR
  let D_pos : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun x ↦ Real.toNNReal (D x)
  let D_neg : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun x ↦ Real.toNNReal (-D x)
  have hDp_m : Measurable D_pos := measurable_real_toNNReal.comp hD_cont.measurable
  have hDn_m : Measurable D_neg := measurable_real_toNNReal.comp hD_cont.neg.measurable
  have hd_r : ∀ x ∈ openTube φ r, DifferentiableAt ℝ φ x := fun x hx ↦
    (heik.1 x (hsub_R hx)).differentiableAt (hUR.mem_nhds (hsub_R hx))
  have hsurj_r : ∀ x ∈ openTube φ r, Function.Surjective (fderiv ℝ φ x) := fun x hx t ↦
    ⟨t • gradient φ x, by
      rw [fderiv_eq_innerSL_gradient (hd_r x hx), innerSL_apply_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, heik.2 x (hsub_R hx), one_pow, mul_one]⟩
  have hcoj_r : ∀ x ∈ openTube φ r, (fderiv ℝ φ x).adjoint.normDet = 1 := fun x hx ↦ by
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, fderiv_eq_innerSL_gradient (hd_r x hx)]
    change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient φ x)‖ = 1
    rw [LinearIsometryEquiv.norm_map, heik.2 x (hsub_R hx)]
  have hpart_int (u : EuclideanSpace ℝ (Fin d) → ℝ≥0) (hu : Measurable u)
      (hle : ∀ x, (u x : ℝ) ≤ |D x|) :
      IntegrableOn (fun x ↦ (fderiv ℝ φ x).adjoint.normDet * (u x : ℝ)) (openTube φ r) volume := by
    have hu_int : IntegrableOn (fun x ↦ (u x : ℝ)) (openTube φ r) volume :=
      hD_int.norm.integrableOn.mono' hu.coe_nnreal_real.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_eq_abs]; exact hle x)
    exact hu_int.congr_fun (fun x hx ↦ by rw [hcoj_r x hx, one_mul]) hUr.measurableSet
  have hDp_int := hpart_int D_pos hDp_m fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  have hDn_int := hpart_int D_neg hDn_m fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)
  have hs_nm := hUr.measurableSet.nullMeasurableSet (μ := volume)
  have hco_p := integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber
    hs_nm hd_r hsurj_r hDp_m hDp_int
  have hco_n := integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber
    hs_nm hd_r hsurj_r hDn_m hDn_int
  have hfib_p := ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul
    hs_nm hd_r hsurj_r hDp_m hDp_int
  have hfib_n := ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul
    hs_nm hd_r hsurj_r hDn_m hDn_int
  have hout_p := integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
    hs_nm hd_r hsurj_r hDp_m hDp_int
  have hout_n := integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
    hs_nm hd_r hsurj_r hDn_m hDn_int
  rw [finrank_euclideanSpace_fin, Module.finrank_self] at hco_p hco_n hfib_p hfib_n hout_p hout_n
  have hsplit (x : EuclideanSpace ℝ (Fin d)) : D x = (D_pos x : ℝ) - (D_neg x : ℝ) := by
    change D x = max (D x) 0 - max (-D x) 0; rcases le_total 0 (D x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), sub_neg_eq_add, zero_add]
  have hlhs : ∫ x in openTube φ r, D x =
      (∫ x in openTube φ r, (fderiv ℝ φ x).adjoint.normDet * (D_pos x : ℝ)) -
        ∫ x in openTube φ r, (fderiv ℝ φ x).adjoint.normDet * (D_neg x : ℝ) := by
    rw [← integral_sub hDp_int hDn_int]; exact setIntegral_congr_fun hUr.measurableSet fun x hx ↦ by
      rw [hcoj_r x hx, one_mul, one_mul, ← hsplit x]
  rw [hlhs, hco_p, hco_n, ← integral_sub hout_p hout_n]; refine integral_congr_ae ?_
  filter_upwards [hfib_p, hfib_n] with s' hp hn; rw [← integral_sub hp hn]; simp_rw [← hsplit]

/-- **Closed-hypersurface tangential divergence theorem (global $C^1$ form)**: if $0 < r < R$,
$\varphi$ is continuous globally and $C^3$ and eikonal on `openTube φ R` with `closedTube φ r`
compact, and $F \colon \mathbb{R}^d \to \mathbb{R}^d$ is $C^1$ and orthogonal to $\nabla\varphi$
along `levelSet φ 0`, then $\int_{\Gamma_0} \mathrm{div}_\Gamma F\,d\mathcal{H}^{d-1} = 0$. -/
theorem integral_tangentialDiv_eq_zero_of_isEikonalOn (hr : 0 < r) (hrR : r < R)
    (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    (htan : ∀ y ∈ levelSet φ 0, ⟪F y, gradient φ y⟫ = 0) :
    ∫ y in levelSet φ 0, tangentialDiv φ F y ∂μHE[d - 1] = 0 := by
  have hC2 : ContDiffOn ℝ 2 φ (openTube φ R) := hC3.of_le (by norm_num)
  have hUR : IsOpen (openTube φ R) := isOpen_openTube hcont R
  let β : ContDiffBump (0 : ℝ) := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let η : ℝ → ℝ := β.normed volume; have hη_sm : ContDiff ℝ ∞ η := β.contDiff_normed
  have hη_ts : tsupport η ⊆ Icc (-(3 * r / 4)) (3 * r / 4) := by
    have h1 : tsupport η = closedBall (0 : ℝ) (3 * r / 4) := β.tsupport_normed_eq
    rw [h1, Real.closedBall_eq_Icc, zero_sub, zero_add]
  have hηφ_ts : tsupport (η ∘ φ) ⊆ closedTube φ (3 * r / 4) :=
    closure_minimal (fun _ hx ↦ mem_closedTube_iff.mpr (abs_le.mpr (hη_ts (subset_tsupport η hx))))
      (isClosed_closedTube hcont (3 * r / 4))
  have hsub_r : closedTube φ (3 * r / 4) ⊆ openTube φ r := fun _ hx ↦
    (mem_closedTube_iff.mp hx).trans_lt (by linarith)
  have hsub_R : openTube φ r ⊆ openTube φ R := fun _ hx ↦ (mem_openTube_iff.mp hx).trans hrR
  let g_tube : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ tubeJacobian φ x • pushforwardField φ F x
  have hg_c1 : ContDiffOn ℝ 1 g_tube (openTube φ R) :=
    (contDiffOn_tubeJacobian (n := 1) hUR hC3).smul
      (contDiffOn_pushforwardField (n := 1) hcont hC3 heik hF.contDiffOn)
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ (η ∘ φ) x • g_tube x
  have hG_c1 : ContDiff ℝ 1 G := hg_c1.contDiff_smul_of_tsupport_subset hUR
    ((hη_sm.of_le (by simp)).comp_contDiffOn (hC3.of_le (by norm_num)))
    (hηφ_ts.trans (hsub_r.trans hsub_R))
  have hG_cpt : HasCompactSupport G := HasCompactSupport.of_support_subset_isCompact
    (hcomp.of_isClosed_subset (isClosed_closedTube hcont (3 * r / 4))
      fun _ hx ↦ (mem_closedTube_iff.mp hx).trans (by linarith))
    ((Function.support_smul_subset_left _ _).trans ((subset_tsupport _).trans hηφ_ts))
  obtain ⟨hD_int, hD_zero⟩ := integral_euclideanDiv_eq_zero hG_c1 hG_cpt
  have hD_compl : ∀ x ∉ openTube φ r, euclideanDiv G x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport G := fun hm ↦ hx (hsub_r (hηφ_ts (tsupport_smul_subset_left _ _ hm)))
    rw [euclideanDiv_congr_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot),
      show (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun _ ↦ 0 from rfl,
      euclideanDiv_const]
  have hD_on_tube : ∀ x ∈ openTube φ r, euclideanDiv G x =
      η (φ x) * (tubeJacobian φ x * tangentialDiv φ F (closestPointMap φ x)) := fun x hxr ↦ by
    have hxR : x ∈ openTube φ R := hsub_R hxr
    have hd_φ := (heik.1 x hxR).differentiableAt (hUR.mem_nhds hxR)
    have hd_ηφ : HasFDerivAt (η ∘ φ) (deriv η (φ x) • innerSL ℝ (gradient φ x)) x :=
      ((hη_sm.differentiable (by simp) (φ x)).hasDerivAt).comp_hasFDerivAt x
        (hasFDerivAt_innerSL_gradient hd_φ)
    have hd_gtube :=
      (hg_c1 x hxR).differentiableWithinAt one_ne_zero |>.differentiableAt (hUR.mem_nhds hxR)
    have horth_g : ⟪gradient (η ∘ φ) x, g_tube x⟫ = 0 := by
      have h1 : ⟪gradient (η ∘ φ) x, g_tube x⟫ = fderiv ℝ (η ∘ φ) x (g_tube x) := by
        change innerSL ℝ (gradient (η ∘ φ) x) (g_tube x) = _
        rw [← fderiv_eq_innerSL_gradient hd_ηφ.differentiableAt]
      rw [h1, hd_ηφ.fderiv, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        real_inner_smul_right, real_inner_comm,
        inner_pushforwardField_gradient_eq hcont hC2 heik F hxR,
        htan _ (closestPointMap_mem_levelSet_zero hcont hC2 heik hxR), mul_zero, smul_eq_mul,
        mul_zero]
    rw [show G = fun z ↦ (η ∘ φ) z • g_tube z from rfl,
      euclideanDiv_smul hd_ηφ.differentiableAt hd_gtube, horth_g, zero_add, Function.comp_apply,
      euclideanDiv_tubeJacobian_smul_pushforwardField hcont hC3 heik hxR
        (hF.differentiable one_ne_zero _)
        (htan _ (closestPointMap_mem_levelSet_zero hcont hC2 heik hxR))]
  have hD_cont : Continuous (euclideanDiv G) := by
    rw [show euclideanDiv G = fun x ↦ ∑ i : Fin d, ⟪stdBasisVec i, fderiv ℝ G x (stdBasisVec i)⟫
      from funext fun x ↦ euclideanDiv_eq_sum_inner (hG_c1.differentiable one_ne_zero x)]
    exact continuous_finsetSum
      (f := fun (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦
        ⟪stdBasisVec i, fderiv ℝ G x (stdBasisVec i)⟫) Finset.univ fun _ _ ↦
      (continuous_inner (𝕜 := ℝ)).comp
        (continuous_const.prodMk ((hG_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hcoarea := signed_coarea_openTube hrR hcont heik hD_cont hD_int
  set M₀ : ℝ := ∫ y in levelSet φ 0, tangentialDiv φ F y ∂μHE[d - 1]
  have hfib_pt (s' : ℝ) :
      (∫ x in openTube φ r ∩ φ ⁻¹' {s'}, euclideanDiv G x ∂μHE[d - 1]) = η s' * M₀ := by
    by_cases hs_lt : |s'| < r
    · have hfib_eq : openTube φ r ∩ φ ⁻¹' {s'} = levelSet φ s' := by
        ext x; simp only [mem_inter_iff, mem_openTube_iff, mem_preimage, mem_singleton_iff,
          mem_levelSet_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rwa [h], h⟩⟩
      rw [hfib_eq, setIntegral_congr_fun (measurableSet_levelSet hcont s') fun x hx ↦ by
        rw [hD_on_tube x (levelSet_subset_openTube hs_lt hx), mem_levelSet_iff.mp hx],
        integral_const_mul]
      congr 1; simpa only [smul_eq_mul] using
        setIntegral_levelSet_tubeJacobian_smul_comp_closestPointMap hrR hcont hC2 heik hcomp
          hs_lt.le (tangentialDiv φ F)
    · have hemp : openTube φ r ∩ φ ⁻¹' {s'} = ∅ :=
        eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦
          hs_lt (by simpa [mem_singleton_iff.mp hx2] using mem_openTube_iff.mp hx1)
      have hη0 : η s' = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hs_lt ((abs_le.mpr (hη_ts hm)).trans_lt (by linarith))
      rw [hemp, setIntegral_empty, hη0, zero_mul]
  have hzero : (∫ s' : ℝ, η s' * M₀) = 0 := by
    simp_rw [← hfib_pt]
    rw [← hcoarea, setIntegral_eq_integral_of_forall_compl_eq_zero hD_compl, hD_zero]
  rwa [integral_mul_const, β.integral_normed, one_mul] at hzero

/-- **Closed-hypersurface tangential divergence theorem (local $C^1$ form)**: if $F$ is $C^1$ on an
open neighborhood $U$ of `levelSet φ 0` and orthogonal to $\nabla\varphi$ along `levelSet φ 0`,
then $\int_{\Gamma_0} \mathrm{div}_\Gamma F\,d\mathcal{H}^{d-1} = 0$. -/
theorem integral_tangentialDiv_eq_zero_of_contDiffOn (hr : 0 < r) (hrR : r < R)
    (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hsub : levelSet φ 0 ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiffOn ℝ 1 F U)
    (htan : ∀ y ∈ levelSet φ 0, ⟪F y, gradient φ y⟫ = 0) :
    ∫ y in levelSet φ 0, tangentialDiv φ F y ∂μHE[d - 1] = 0 := by
  have hK0 : IsCompact (levelSet φ 0) := isCompact_levelSet hcont hcomp (by simpa using hr.le)
  obtain ⟨χ, hχ_sm, -, hχ1, -, hχ_ts⟩ := hK0.exists_contDiff_cutoff_eventuallyEq_one hU hsub
  let F_cut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ χ z • F z
  have hFc_c1 : ContDiff ℝ 1 F_cut :=
    hF.contDiff_smul_of_tsupport_subset hU (hχ_sm.of_le (by simp)).contDiffOn hχ_ts
  have hFc_tan : ∀ y ∈ levelSet φ 0, ⟪F_cut y, gradient φ y⟫ = 0 := fun y hy ↦ by
    dsimp only [F_cut]; rw [(hχ1 y hy).self_of_nhds, one_smul, htan y hy]
  have hev (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ levelSet φ 0) : F_cut =ᶠ[𝓝 y] F :=
    (hχ1 y hy).mono fun z hz ↦ by dsimp only [F_cut]; rw [hz, one_smul]
  rw [setIntegral_congr_fun (measurableSet_levelSet hcont 0) fun y hy ↦
    (tangentialDiv_congr_eventuallyEq (hev y hy)).symm]
  exact integral_tangentialDiv_eq_zero_of_isEikonalOn hr hrR hcont hC3 heik hcomp hFc_c1 hFc_tan
end ParallelTransferAndTangentialDiv

/-! ### General closed-hypersurface divergence theorem and curvature / surface IBP -/

section GeneralDivergenceAndSurfaceIBP
variable {d : ℕ} {φ w D v σ : EuclideanSpace ℝ (Fin d) → ℝ} {r R : ℝ}
  {U : Set (EuclideanSpace ℝ (Fin d))}

private lemma continuousOn_extrinsicMeanCurvatureVec {W : Set (EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hC3 : ContDiffOn ℝ 3 φ W) (heik : IsEikonalOn φ W) :
    ContinuousOn (extrinsicMeanCurvatureVec φ) W := by
  have hg := (contDiffOn_gradient_of_contDiffOn (n := 0) hW (hC3.of_le (by norm_num))).continuousOn
  have htr : ContinuousOn (fun z ↦ (euclideanHessian φ z).trace) W :=
    continuousOn_finsetSum (f := fun i z ↦ euclideanHessian φ z i i) (s := Finset.univ)
      fun i _ ↦ (contDiffOn_euclideanHessian_apply (n := 1) hW hC3 i i).continuousOn
  exact (htr.neg.smul hg).congr fun _ hz ↦
    extrinsicMeanCurvatureVec_eq_neg_trace_smul_gradient hW (hC3.of_le (by norm_num)) heik hz

private lemma integrableOn_levelSet_zero_of_continuousOn {V : Type*} [NormedAddCommGroup V]
    (hr : 0 < r) (hrR : r < R) (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hsubW : levelSet φ 0 ⊆ W)
    {g : EuclideanSpace ℝ (Fin d) → V} (hg : ContinuousOn g W) :
    IntegrableOn g (levelSet φ 0) μHE[d - 1] := by
  have hK0 : IsCompact (levelSet φ 0) := isCompact_levelSet hcont hcomp (by simpa using hr.le)
  have hfin0 := euclideanHausdorffMeasure_levelSet_lt_top (s := 0) hrR hcont
    (hC3.of_le (by norm_num)) heik hcomp (by simpa using hr.le)
  obtain ⟨M, hM⟩ := hK0.exists_bound_of_continuousOn (hg.mono hsubW)
  have _ : IsFiniteMeasure (μHE[d - 1].restrict (levelSet φ 0)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact Integrable.of_bound ((hg.mono hsubW).aestronglyMeasurable hK0.isClosed.measurableSet) M
    ((ae_restrict_mem hK0.isClosed.measurableSet).mono fun x hx ↦ hM x hx)

/-- **General closed-hypersurface divergence theorem (local $C^1$ form)**: for any vector field
$F$ that is $C^1$ on an open neighborhood $U$ of `levelSet φ 0`,
$\int_{\Gamma_0} \mathrm{div}_\Gamma F\,d\mathcal{H}^{d-1} = -\int_{\Gamma_0} \langle
\mathbf{H}_\varphi, F \rangle\,d\mathcal{H}^{d-1}$. -/
theorem integral_tangentialDiv_eq_neg_integral_extrinsicMeanCurvatureVec_of_open
    (hr : 0 < r) (hrR : r < R) (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    (hU : IsOpen U) (hsub : levelSet φ 0 ⊆ U)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiffOn ℝ 1 F U) :
    ∫ y in levelSet φ 0, tangentialDiv φ F y ∂μHE[d - 1] =
      -∫ y in levelSet φ 0, ⟪extrinsicMeanCurvatureVec φ y, F y⟫ ∂μHE[d - 1] := by
  let W := U ∩ openTube φ R; have hW : IsOpen W := hU.inter (isOpen_openTube hcont R)
  have hsubW : levelSet φ 0 ⊆ W :=
    subset_inter hsub (levelSet_subset_openTube (by simpa using hr.trans hrR))
  have hC3W : ContDiffOn ℝ 3 φ W := hC3.mono inter_subset_right
  have hC2W : ContDiffOn ℝ 2 φ W := hC3W.of_le (by norm_num)
  have heikW : IsEikonalOn φ W := heik.mono inter_subset_right
  have hFW : ContDiffOn ℝ 1 F W := hF.mono inter_subset_left
  have hgW : ContDiffOn ℝ 1 (gradient φ) W := contDiffOn_gradient_of_contDiffOn (n := 1) hW hC2W
  let F_tan : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ matVecMul (tangentProjMatrix φ z) (F z)
  have hFtan_c1 : ContDiffOn ℝ 1 F_tan W := by
    rw [show F_tan = fun z ↦ F z - ⟪gradient φ z, F z⟫ • gradient φ z from
      funext fun z ↦ matVecMul_tangentProjMatrix φ z (F z)]
    exact hFW.sub ((hgW.inner ℝ hFW).smul hgW)
  have hFtan_zero := integral_tangentialDiv_eq_zero_of_contDiffOn hr hrR hcont hC3 heik hcomp hW
    hsubW hFtan_c1 fun y hy ↦
      inner_matVecMul_tangentProjMatrix_gradient_eq_zero (heikW.2 y (hsubW hy)) (F y)
  have hint1 : IntegrableOn (tangentialDiv φ F_tan) (levelSet φ 0) μHE[d - 1] :=
    integrableOn_levelSet_zero_of_continuousOn hr hrR hcont hC3 heik hcomp hsubW
      (continuousOn_tangentialDiv hW (hC2W.of_le (by norm_num)) hFtan_c1)
  have hint2 : IntegrableOn (fun y ↦ ⟪extrinsicMeanCurvatureVec φ y, F y⟫)
      (levelSet φ 0) μHE[d - 1] :=
    integrableOn_levelSet_zero_of_continuousOn hr hrR hcont hC3 heik hcomp hsubW
      ((continuous_inner (𝕜 := ℝ)).comp_continuousOn
        ((continuousOn_extrinsicMeanCurvatureVec hW hC3W heikW).prodMk hFW.continuousOn))
  rw [setIntegral_congr_fun (measurableSet_levelSet hcont 0) (g := fun y ↦
      tangentialDiv φ F_tan y - ⟪extrinsicMeanCurvatureVec φ y, F y⟫) fun y hy ↦
      tangentialDiv_eq_tangentialDiv_tangentProj_sub_inner_extrinsicMeanCurvatureVec
        hW hC2W heikW (hsubW hy) ((hFW y (hsubW hy)).differentiableWithinAt one_ne_zero
          |>.differentiableAt (hW.mem_nhds (hsubW hy))),
    integral_sub hint1 hint2, hFtan_zero, zero_sub]

/-- **General closed-hypersurface divergence theorem (global $C^1$ form)**: for any globally $C^1$
ambient vector field $F \colon \mathbb{R}^d \to \mathbb{R}^d$,
$\int_{\Gamma_0} \mathrm{div}_\Gamma F\,d\mathcal{H}^{d-1} = -\int_{\Gamma_0} \langle
\mathbf{H}_\varphi, F \rangle\,d\mathcal{H}^{d-1}$. -/
theorem integral_tangentialDiv_eq_neg_integral_inner_extrinsicMeanCurvatureVec
    (hr : 0 < r) (hrR : r < R) (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F) :
    ∫ y in levelSet φ 0, tangentialDiv φ F y ∂μHE[d - 1] =
      -∫ y in levelSet φ 0, ⟪extrinsicMeanCurvatureVec φ y, F y⟫ ∂μHE[d - 1] :=
  integral_tangentialDiv_eq_neg_integral_extrinsicMeanCurvatureVec_of_open hr hrR hcont hC3 heik
    hcomp isOpen_univ (subset_univ _) hF.contDiffOn

/-- **Laplace–Beltrami Green's first identity (local form)**: for $C^2$ scalar $w$ and $C^1$
scalars $D, v$ on an open neighborhood $U$ of `levelSet φ 0`,
$\int_{\Gamma_0} \mathrm{div}_\Gamma(D\,\nabla_\Gamma w)\,v\,d\mathcal{H}^{d-1} = -\int_{\Gamma_0}
D\,\langle \nabla_\Gamma w, \nabla_\Gamma v \rangle\,d\mathcal{H}^{d-1}$. -/
theorem integral_tangentialDiv_smul_tangentialGrad_mul_eq_neg
    (hr : 0 < r) (hrR : r < R) (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    (hU : IsOpen U) (hsub : levelSet φ 0 ⊆ U)
    (hw : ContDiffOn ℝ 2 w U) (hD : ContDiffOn ℝ 1 D U) (hv : ContDiffOn ℝ 1 v U) :
    ∫ y in levelSet φ 0,
        tangentialDiv φ (fun z ↦ D z • tangentialGrad φ w z) y * v y ∂μHE[d - 1] =
      -∫ y in levelSet φ 0, D y * ⟪tangentialGrad φ w y, tangentialGrad φ v y⟫ ∂μHE[d - 1] := by
  let W := U ∩ openTube φ R; have hW : IsOpen W := hU.inter (isOpen_openTube hcont R)
  have hsubW : levelSet φ 0 ⊆ W :=
    subset_inter hsub (levelSet_subset_openTube (by simpa using hr.trans hrR))
  have hC2W : ContDiffOn ℝ 2 φ W := (hC3.of_le (by norm_num)).mono inter_subset_right
  have heikW : IsEikonalOn φ W := heik.mono inter_subset_right
  have hwW : ContDiffOn ℝ 2 w W := hw.mono inter_subset_left
  have hDW : ContDiffOn ℝ 1 D W := hD.mono inter_subset_left
  have hvW : ContDiffOn ℝ 1 v W := hv.mono inter_subset_left
  let J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ D z • tangentialGrad φ w z
  have hJ_c1 : ContDiffOn ℝ 1 J W := hDW.smul (contDiffOn_one_tangentialGrad hW hC2W hwW)
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ v z • J z
  have hF_c1 : ContDiffOn ℝ 1 F W := hvW.smul hJ_c1
  have hF_zero := integral_tangentialDiv_eq_zero_of_contDiffOn hr hrR hcont hC3 heik hcomp hW
    hsubW hF_c1 fun y hy ↦ by
      dsimp only [F, J]; rw [real_inner_smul_left, real_inner_smul_left,
        inner_tangentialGrad_gradient_eq_zero (heikW.2 y (hsubW hy)), mul_zero, mul_zero]
  have hint1 : IntegrableOn (fun y ↦ tangentialDiv φ J y * v y) (levelSet φ 0) μHE[d - 1] :=
    integrableOn_levelSet_zero_of_continuousOn hr hrR hcont hC3 heik hcomp hsubW
      ((continuousOn_tangentialDiv hW (hC2W.of_le (by norm_num)) hJ_c1).mul hvW.continuousOn)
  have hint2 : IntegrableOn (fun y ↦ D y * ⟪tangentialGrad φ w y, tangentialGrad φ v y⟫)
      (levelSet φ 0) μHE[d - 1] :=
    integrableOn_levelSet_zero_of_continuousOn hr hrR hcont hC3 heik hcomp hsubW
      (hDW.continuousOn.mul ((continuous_inner (𝕜 := ℝ)).comp_continuousOn
        ((continuousOn_tangentialGrad hW (hC2W.of_le (by norm_num))
          (hwW.of_le (by norm_num))).prodMk
          (continuousOn_tangentialGrad hW (hC2W.of_le (by norm_num)) hvW))))
  have hpt : EqOn (tangentialDiv φ F)
      (fun y ↦ tangentialDiv φ J y * v y + D y * ⟪tangentialGrad φ w y, tangentialGrad φ v y⟫)
      (levelSet φ 0) := fun y hy ↦ by
    have hvy := (hvW y (hsubW hy)).differentiableWithinAt one_ne_zero
      |>.differentiableAt (hW.mem_nhds (hsubW hy))
    have hJy := (hJ_c1 y (hsubW hy)).differentiableWithinAt one_ne_zero
      |>.differentiableAt (hW.mem_nhds (hsubW hy))
    rw [show F = fun z ↦ v z • J z from rfl, tangentialDiv_smul hvy hJy]
    simp only [J, real_inner_smul_right, real_inner_comm (tangentialGrad φ v y)]; ring
  rw [setIntegral_congr_fun (measurableSet_levelSet hcont 0) hpt, integral_add hint1 hint2]
    at hF_zero
  exact eq_neg_of_add_eq_zero_left hF_zero

/-- **Laplace–Beltrami Green's first identity (global form)**. -/
theorem integral_tangentialDiv_smul_tangentialGrad_mul_eq_neg_of_contDiff
    (hr : 0 < r) (hrR : r < R) (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    (hw : ContDiff ℝ 2 w) (hD : ContDiff ℝ 1 D) (hv : ContDiff ℝ 1 v) :
    ∫ y in levelSet φ 0,
        tangentialDiv φ (fun z ↦ D z • tangentialGrad φ w z) y * v y ∂μHE[d - 1] =
      -∫ y in levelSet φ 0, D y * ⟪tangentialGrad φ w y, tangentialGrad φ v y⟫ ∂μHE[d - 1] :=
  integral_tangentialDiv_smul_tangentialGrad_mul_eq_neg hr hrR hcont hC3 heik hcomp
    isOpen_univ (subset_univ _) hw.contDiffOn hD.contDiffOn hv.contDiffOn

/-- **Constant-diffusivity `surfaceLaplacian` Green's first identity**: for any constant
$c \in \mathbb{R}$, $C^2$ scalar $w$, and $C^1$ scalar $v$ on an open neighborhood $U$ of
`levelSet φ 0`, $\int_{\Gamma_0} (c\,\Delta_\Gamma w)\,v\,d\mathcal{H}^{d-1} = -\int_{\Gamma_0}
c\,\langle \nabla_\Gamma w, \nabla_\Gamma v \rangle\,d\mathcal{H}^{d-1}$. -/
theorem integral_const_mul_surfaceLaplacian_mul_eq_neg (c : ℝ) (hr : 0 < r) (hrR : r < R)
    (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    (hU : IsOpen U) (hsub : levelSet φ 0 ⊆ U)
    (hw : ContDiffOn ℝ 2 w U) (hv : ContDiffOn ℝ 1 v U) :
    ∫ y in levelSet φ 0, (c * surfaceLaplacian φ w y) * v y ∂μHE[d - 1] =
      -∫ y in levelSet φ 0, c * ⟪tangentialGrad φ w y, tangentialGrad φ v y⟫ ∂μHE[d - 1] := by
  rw [← integral_tangentialDiv_smul_tangentialGrad_mul_eq_neg hr hrR hcont hC3 heik hcomp hU hsub
    hw contDiffOn_const hv]
  let W := U ∩ openTube φ R; have hW : IsOpen W := hU.inter (isOpen_openTube hcont R)
  have hsubW : levelSet φ 0 ⊆ W :=
    subset_inter hsub (levelSet_subset_openTube (by simpa using hr.trans hrR))
  have hC2W : ContDiffOn ℝ 2 φ W := (hC3.of_le (by norm_num)).mono inter_subset_right
  have heikW : IsEikonalOn φ W := heik.mono inter_subset_right
  have htg_c1 : ContDiffOn ℝ 1 (tangentialGrad φ w) W :=
    contDiffOn_one_tangentialGrad hW hC2W (hw.mono inter_subset_left)
  refine setIntegral_congr_fun (measurableSet_levelSet hcont 0) fun y hy ↦ ?_
  have hyW : y ∈ W := hsubW hy
  have htg_d :=
    (htg_c1 y hyW).differentiableWithinAt one_ne_zero |>.differentiableAt (hW.mem_nhds hyW)
  have htan_ev : (fun z ↦ ⟪tangentialGrad φ w z, gradient φ z⟫) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hW.mem_nhds hyW] with z hz using
      inner_tangentialGrad_gradient_eq_zero (heikW.2 z hz)
  rw [tangentialDiv_const_smul c htg_d,
    tangentialDiv_eq_euclideanDiv_of_inner_gradient_eq_zero hW hC2W heikW hyW htg_d htan_ev,
    ← surfaceLaplacian_def]

/-- **Unweighted `surfaceLaplacian` Green's first identity**:
$\int_{\Gamma_0} \Delta_\Gamma w\,v\,d\mathcal{H}^{d-1} = -\int_{\Gamma_0} \langle \nabla_\Gamma w,
\nabla_\Gamma v \rangle\,d\mathcal{H}^{d-1}$. -/
theorem integral_surfaceLaplacian_mul_eq_neg (hr : 0 < r) (hrR : r < R) (hcont : Continuous φ)
    (hC3 : ContDiffOn ℝ 3 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    (hcomp : IsCompact (closedTube φ r)) (hU : IsOpen U) (hsub : levelSet φ 0 ⊆ U)
    (hw : ContDiffOn ℝ 2 w U) (hv : ContDiffOn ℝ 1 v U) :
    ∫ y in levelSet φ 0, surfaceLaplacian φ w y * v y ∂μHE[d - 1] =
      -∫ y in levelSet φ 0, ⟪tangentialGrad φ w y, tangentialGrad φ v y⟫ ∂μHE[d - 1] := by
  simpa using integral_const_mul_surfaceLaplacian_mul_eq_neg 1 hr hrR hcont hC3 heik hcomp hU
    hsub hw hv

/-- **Capillary–Marangoni surface-tension integration by parts (local $C^1$ form)**: for $C^1$
surface tension $\sigma \colon \mathbb{R}^d \to \mathbb{R}$ and $C^1$ test velocity
$v_f \colon \mathbb{R}^d \to \mathbb{R}^d$ on an open neighborhood $U$ of `levelSet φ 0`,
$\int_{\Gamma_0} \langle \sigma\,\mathbf{H}_\varphi + \nabla_\Gamma \sigma, v_f \rangle\,
d\mathcal{H}^{d-1} = -\int_{\Gamma_0} \sigma \sum_i \langle \nabla_\Gamma x_i,
\nabla_\Gamma (v_f)_i \rangle\,d\mathcal{H}^{d-1}$. -/
theorem integral_inner_smul_extrinsicMeanCurvatureVec_add_tangentialGrad_eq_neg
    {v_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hr : 0 < r) (hrR : r < R) (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    (hU : IsOpen U) (hsub : levelSet φ 0 ⊆ U) (hσ : ContDiffOn ℝ 1 σ U)
    (hv : ContDiffOn ℝ 1 v_f U) :
    ∫ y in levelSet φ 0,
        ⟪σ y • extrinsicMeanCurvatureVec φ y + tangentialGrad φ σ y, v_f y⟫ ∂μHE[d - 1] =
      -∫ y in levelSet φ 0, σ y *
        (∑ i : Fin d, ⟪tangentialGrad φ (fun z ↦ z i) y, tangentialGrad φ (fun z ↦ v_f z i) y⟫)
        ∂μHE[d - 1] := by
  let W := U ∩ openTube φ R; have hW : IsOpen W := hU.inter (isOpen_openTube hcont R)
  have hsubW : levelSet φ 0 ⊆ W :=
    subset_inter hsub (levelSet_subset_openTube (by simpa using hr.trans hrR))
  have hC3W : ContDiffOn ℝ 3 φ W := hC3.mono inter_subset_right
  have hC1W : ContDiffOn ℝ 1 φ W := hC3W.of_le (by norm_num)
  have heikW : IsEikonalOn φ W := heik.mono inter_subset_right
  have hσW : ContDiffOn ℝ 1 σ W := hσ.mono inter_subset_left
  have hvW : ContDiffOn ℝ 1 v_f W := hv.mono inter_subset_left
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ σ z • v_f z
  have hF_c1 : ContDiffOn ℝ 1 F U := hσ.smul hv
  have hdiv := integral_tangentialDiv_eq_neg_integral_extrinsicMeanCurvatureVec_of_open
    hr hrR hcont hC3 heik hcomp hU hsub hF_c1
  have hint_H : IntegrableOn (fun y ↦ ⟪σ y • extrinsicMeanCurvatureVec φ y, v_f y⟫)
      (levelSet φ 0) μHE[d - 1] :=
    integrableOn_levelSet_zero_of_continuousOn hr hrR hcont hC3 heik hcomp hsubW
      ((continuous_inner (𝕜 := ℝ)).comp_continuousOn
        ((hσW.continuousOn.smul
          (continuousOn_extrinsicMeanCurvatureVec hW hC3W heikW)).prodMk hvW.continuousOn))
  have hint_g : IntegrableOn (fun y ↦ ⟪tangentialGrad φ σ y, v_f y⟫) (levelSet φ 0) μHE[d - 1] :=
    integrableOn_levelSet_zero_of_continuousOn hr hrR hcont hC3 heik hcomp hsubW
      ((continuous_inner (𝕜 := ℝ)).comp_continuousOn
        ((continuousOn_tangentialGrad hW hC1W hσW).prodMk hvW.continuousOn))
  have hint_rhs : IntegrableOn (fun y ↦ σ y * tangentialDiv φ v_f y) (levelSet φ 0) μHE[d - 1] :=
    integrableOn_levelSet_zero_of_continuousOn hr hrR hcont hC3 heik hcomp hsubW
      (hσW.continuousOn.mul (continuousOn_tangentialDiv hW hC1W hvW))
  have hpt_F : EqOn (tangentialDiv φ F)
      (fun y ↦ ⟪tangentialGrad φ σ y, v_f y⟫ + σ y * tangentialDiv φ v_f y) (levelSet φ 0) :=
    fun y hy ↦ tangentialDiv_smul
      ((hσW y (hsubW hy)).differentiableWithinAt one_ne_zero
        |>.differentiableAt (hW.mem_nhds (hsubW hy)))
      ((hvW y (hsubW hy)).differentiableWithinAt one_ne_zero
        |>.differentiableAt (hW.mem_nhds (hsubW hy)))
  have hrhs_eq : EqOn
      (fun y ↦ σ y *
        (∑ i : Fin d, ⟪tangentialGrad φ (fun z ↦ z i) y, tangentialGrad φ (fun z ↦ v_f z i) y⟫))
      (fun y ↦ σ y * tangentialDiv φ v_f y) (levelSet φ 0) := fun y hy ↦ by
    dsimp only; rw [sum_inner_tangentialGrad_coord_eq_tangentialDiv (heikW.2 y (hsubW hy))
      ((hvW y (hsubW hy)).differentiableWithinAt one_ne_zero
        |>.differentiableAt (hW.mem_nhds (hsubW hy)))]
  have hH_symm : (∫ y in levelSet φ 0, ⟪extrinsicMeanCurvatureVec φ y, F y⟫ ∂μHE[d - 1]) =
      ∫ y in levelSet φ 0, ⟪σ y • extrinsicMeanCurvatureVec φ y, v_f y⟫ ∂μHE[d - 1] :=
    setIntegral_congr_fun (measurableSet_levelSet hcont 0) fun y _ ↦ by
      dsimp only [F]; rw [real_inner_smul_right, real_inner_smul_left]
  rw [setIntegral_congr_fun (measurableSet_levelSet hcont 0) hpt_F, integral_add hint_g hint_rhs,
    hH_symm] at hdiv
  rw [setIntegral_congr_fun (measurableSet_levelSet hcont 0) fun y _ ↦ inner_add_left _ _ _,
    integral_add hint_H hint_g,
    setIntegral_congr_fun (measurableSet_levelSet hcont 0) hrhs_eq]
  linarith

/-- **Capillary–Marangoni surface-tension integration by parts (global $C^1$ form)**. -/
theorem integral_inner_smul_extrinsicMeanCurvatureVec_add_tangentialGrad_of_contDiff
    {v_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hr : 0 < r) (hrR : r < R) (hcont : Continuous φ) (hC3 : ContDiffOn ℝ 3 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (hcomp : IsCompact (closedTube φ r))
    (hσ : ContDiff ℝ 1 σ) (hv : ContDiff ℝ 1 v_f) :
    ∫ y in levelSet φ 0,
        ⟪σ y • extrinsicMeanCurvatureVec φ y + tangentialGrad φ σ y, v_f y⟫ ∂μHE[d - 1] =
      -∫ y in levelSet φ 0, σ y *
        (∑ i : Fin d, ⟪tangentialGrad φ (fun z ↦ z i) y, tangentialGrad φ (fun z ↦ v_f z i) y⟫)
        ∂μHE[d - 1] :=
  integral_inner_smul_extrinsicMeanCurvatureVec_add_tangentialGrad_eq_neg hr hrR hcont hC3 heik
    hcomp isOpen_univ (subset_univ _) hσ.contDiffOn hv.contDiffOn
end GeneralDivergenceAndSurfaceIBP

/-! ### Sphere curvature evaluations, non-vacuity witness, and sharpness counterexample -/

section SphereWitnesses

/-- The coordinate hyperplane signed-distance function has vanishing extrinsic mean curvature
vector everywhere on $\mathbb{R}^{d+1}$. -/
@[simp, grind =] theorem extrinsicMeanCurvatureVec_coordSignedDist (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    extrinsicMeanCurvatureVec (coordSignedDist d) x = 0 := by
  rw [extrinsicMeanCurvatureVec_eq_neg_trace_smul_gradient isOpen_univ
    ((contDiff_coordSignedDist d).of_le le_top).contDiffOn
    (isEikonalOn_coordSignedDist d univ) (mem_univ x)]; simp

/-- At every $x \ne 0$ in $\mathbb{R}^d$, the extrinsic mean curvature vector of
`sphereSignedDist R` equals $-((d - 1) / \|x\|^2)\,x$. -/
theorem extrinsicMeanCurvatureVec_sphereSignedDist {d : ℕ} (R : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    extrinsicMeanCurvatureVec (sphereSignedDist R) x = -(((d : ℝ) - 1) / ‖x‖ ^ 2) • x := by
  have hC2 : ContDiffOn ℝ 2 (sphereSignedDist (d := d) R) ({0}ᶜ) := fun _ hy ↦
    ((contDiffAt_norm ℝ hy).sub contDiffAt_const).contDiffWithinAt
  rw [extrinsicMeanCurvatureVec_eq_neg_trace_smul_gradient isOpen_compl_singleton hC2
      (isEikonalOn_sphereSignedDist R) hx,
    euclideanHessian_sphereSignedDist_eq_inv_norm_smul_tangentProjMatrix R hx,
    Matrix.trace_smul, trace_tangentProjMatrix ((isEikonalOn_sphereSignedDist R).2 x hx),
    gradient_sphereSignedDist R hx, smul_eq_mul, smul_smul]
  congr 1; field_simp [norm_ne_zero_iff.mpr hx]

/-- On `Metric.sphere 0 R` ($R > 0$) in $\mathbb{R}^d$, the extrinsic mean curvature vector of
`sphereSignedDist R` evaluates to $-((d - 1) / R^2)\,x$. -/
theorem extrinsicMeanCurvatureVec_sphereSignedDist_of_mem_sphere {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R) :
    extrinsicMeanCurvatureVec (sphereSignedDist R) x = -(((d : ℝ) - 1) / R ^ 2) • x := by
  have hnorm : ‖x‖ = R := by simpa [mem_sphere_zero_iff_norm] using hx
  rw [extrinsicMeanCurvatureVec_sphereSignedDist R (norm_ne_zero_iff.mp (hnorm ▸ hR.ne')), hnorm]

private lemma openTube_sphereSignedDist_subset_compl_zero {d : ℕ} {r R : ℝ} (hrR : r < R) :
    openTube (sphereSignedDist (d := d) R) r ⊆ ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ :=
  fun x hx ↦ norm_ne_zero_iff.mp (by
    have hlt := (abs_lt.mp (mem_openTube_iff.mp hx)).1
    rw [sphereSignedDist_apply] at hlt; linarith)

private lemma contDiffOn_openTube_sphereSignedDist {d : ℕ} {r R : ℝ} (hrR : r < R)
    (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (sphereSignedDist (d := d) R) (openTube (sphereSignedDist R) r) := fun _ hx ↦
  (((contDiffAt_norm ℝ (openTube_sphereSignedDist_subset_compl_zero hrR hx)).of_le le_top).sub
    contDiffAt_const).contDiffWithinAt

private lemma isEikonalOn_openTube_sphereSignedDist {d : ℕ} {r R : ℝ} (hrR : r < R) :
    IsEikonalOn (sphereSignedDist (d := d) R) (openTube (sphereSignedDist R) r) :=
  (isEikonalOn_sphereSignedDist R).mono (openTube_sphereSignedDist_subset_compl_zero hrR)

private lemma isCompact_closedTube_sphereSignedDist {d : ℕ} (r R : ℝ) :
    IsCompact (closedTube (sphereSignedDist (d := d) R) r) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (|R| + max r 0)).of_isClosed_subset
    (isClosed_closedTube (continuous_sphereSignedDist R) r) fun x hx ↦ ?_
  have hle := (abs_le.mp (mem_closedTube_iff.mp hx)).2
  rw [sphereSignedDist_apply] at hle; rw [mem_closedBall_zero_iff]
  linarith [le_abs_self R, le_max_left r 0]

/-- Concrete non-vacuity witness on the unit sphere in $\mathbb{R}^3$: there exist a signed-distance
function $\varphi$ and a $C^1$ tangential vector field $F$ satisfying every hypothesis of
`integral_tangentialDiv_eq_zero_of_isEikonalOn` ($r = 1/2$, $R = 3/4$) such that
$\mathrm{div}_\Gamma F$ is nonzero on `levelSet φ 0` while its integral over `levelSet φ 0`
vanishes. -/
theorem exists_tangentialDiv_ne_zero_and_integral_eq_zero_fin3 :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      Continuous φ ∧ ContDiffOn ℝ 3 φ (openTube φ (3 / 4)) ∧
      IsEikonalOn φ (openTube φ (3 / 4)) ∧ IsCompact (closedTube φ (1 / 2)) ∧
      ContDiff ℝ 1 F ∧ (∀ y ∈ levelSet φ 0, ⟪F y, gradient φ y⟫ = 0) ∧
      (∃ y ∈ levelSet φ 0, tangentialDiv φ F y ≠ 0) ∧
      ∫ y in levelSet φ 0, tangentialDiv φ F y ∂μHE[2] = 0 := by
  let φ : EuclideanSpace ℝ (Fin 3) → ℝ := sphereSignedDist 1
  let p (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    (-(p 0 x * p 2 x)) • stdBasisVec 0 + (-(p 1 x * p 2 x)) • stdBasisVec 1 +
      (p 0 x ^ 2 + p 1 x ^ 2) • stdBasisVec 2
  have hrR : (3 / 4 : ℝ) < 1 := by norm_num
  have hcont : Continuous φ := continuous_sphereSignedDist 1
  have hC3 : ContDiffOn ℝ 3 φ (openTube φ (3 / 4)) := contDiffOn_openTube_sphereSignedDist hrR 3
  have heik : IsEikonalOn φ (openTube φ (3 / 4)) := isEikonalOn_openTube_sphereSignedDist hrR
  have hcomp : IsCompact (closedTube φ (1 / 2)) := isCompact_closedTube_sphereSignedDist (1 / 2) 1
  have hF_c1 : ContDiff ℝ 1 F :=
    ((((p 0).contDiff.mul (p 2).contDiff).neg.smul contDiff_const).add
      (((p 1).contDiff.mul (p 2).contDiff).neg.smul contDiff_const)).add
      ((((p 0).contDiff.pow 2).add ((p 1).contDiff.pow 2)).smul contDiff_const)
  have horth_all {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) : ⟪F z, gradient φ z⟫ = 0 := by
    have hFz : ⟪F z, z⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [F, p, stdBasisVec_apply]; ring
    rw [gradient_sphereSignedDist 1 hz, real_inner_smul_right, hFz, mul_zero]
  have htan : ∀ y ∈ levelSet φ 0, ⟪F y, gradient φ y⟫ = 0 := fun y hy ↦ by
    have hy_norm : ‖y‖ = 1 := by
      simpa [φ, levelSet_zero_sphereSignedDist, mem_sphere_zero_iff_norm] using hy
    exact horth_all (norm_ne_zero_iff.mp (hy_norm ▸ one_ne_zero))
  refine ⟨φ, F, hcont, hC3, heik, hcomp, hF_c1, htan, ?_,
    integral_tangentialDiv_eq_zero_of_isEikonalOn (by norm_num) (by norm_num) hcont hC3 heik
      hcomp hF_c1 htan⟩
  let e₂ : EuclideanSpace ℝ (Fin 3) := stdBasisVec 2
  have he₂_ne : e₂ ≠ 0 := norm_ne_zero_iff.mp (by simp [e₂])
  refine ⟨e₂, by simp [φ, e₂], ?_⟩
  have htan_ev : (fun z ↦ ⟪F z, gradient φ z⟫) =ᶠ[𝓝 e₂] 0 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds he₂_ne] with z hz using horth_all hz
  have hC2_compl : ContDiffOn ℝ 2 φ ({0}ᶜ) := fun _ hz ↦
    ((contDiffAt_norm ℝ hz).sub contDiffAt_const).contDiffWithinAt
  rw [tangentialDiv_eq_euclideanDiv_of_inner_gradient_eq_zero isOpen_compl_singleton hC2_compl
      (isEikonalOn_sphereSignedDist 1) he₂_ne (hF_c1.differentiable one_ne_zero e₂) htan_ev,
    euclideanDiv_def, Fin.sum_univ_three]
  have hF0 : (fun y ↦ F y 0) = fun y ↦ -(p 0 y * p 2 y) :=
    funext fun y ↦ by simp [F, p, stdBasisVec_apply]
  have hF1 : (fun y ↦ F y 1) = fun y ↦ -(p 1 y * p 2 y) :=
    funext fun y ↦ by simp [F, p, stdBasisVec_apply]
  have hF2 : (fun y ↦ F y 2) = fun y ↦ p 0 y * p 0 y + p 1 y * p 1 y :=
    funext fun y ↦ by simp [F, p, stdBasisVec_apply, sq]
  have hd0 := (((p 0).hasFDerivAt (x := e₂)).fun_mul (p 2).hasFDerivAt).fun_neg
  have hd1' := (((p 1).hasFDerivAt (x := e₂)).fun_mul (p 2).hasFDerivAt).fun_neg
  have hd2 := (((p 0).hasFDerivAt (x := e₂)).fun_mul (p 0).hasFDerivAt).fun_add
    (((p 1).hasFDerivAt (x := e₂)).fun_mul (p 1).hasFDerivAt)
  rw [hF0, hF1, hF2, hd0.fderiv, hd1'.fderiv, hd2.fderiv]; simp [p, e₂, stdBasisVec_apply]

/-- Exact evaluation on $S^2 \subseteq \mathbb{R}^3$ for the non-tangential radial vector field
$F = \mathrm{id}$: $\int_{S^2} \mathrm{div}_\Gamma(\mathrm{id})\,d\mathcal{H}^2 = 8\pi$. -/
theorem integral_tangentialDiv_id_sphereSignedDist_one_fin3 :
    ∫ y in levelSet (sphereSignedDist (d := 3) 1) 0,
      tangentialDiv (sphereSignedDist 1) id y ∂μHE[2] = 8 * Real.pi := by
  have hpt : EqOn (tangentialDiv (sphereSignedDist (d := 3) 1) id) (fun _ ↦ (2 : ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun y hy ↦ by
    have hy0 : y ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hy]; exact one_ne_zero)
    rw [tangentialDiv_def, euclideanDiv_id, fderiv_id, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, (isEikonalOn_sphereSignedDist 1).2 y hy0]; norm_num
  have hmeas := TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by simp)
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by push_cast; ring
  have hvol : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
    rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma, h32,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
      Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
  rw [levelSet_zero_sphereSignedDist, setIntegral_congr_fun isClosed_sphere.measurableSet hpt,
    setIntegral_const, Measure.real_def, hmeas, hvol,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring

/-- Sharpness counterexample showing that the tangentiality hypothesis
$\langle F(y), \nabla\varphi(y) \rangle = 0$ in `integral_tangentialDiv_eq_zero_of_isEikonalOn`
cannot be omitted: for $F = \mathrm{id}$ on the unit sphere in $\mathbb{R}^3$, all other
hypotheses hold while $\int_{S^2} \mathrm{div}_\Gamma F\,d\mathcal{H}^2 \ne 0$. -/
theorem exists_not_tangential_integral_tangentialDiv_ne_zero_fin3 :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      Continuous φ ∧ ContDiffOn ℝ 3 φ (openTube φ (3 / 4)) ∧
      IsEikonalOn φ (openTube φ (3 / 4)) ∧ IsCompact (closedTube φ (1 / 2)) ∧
      ContDiff ℝ 1 F ∧ ∫ y in levelSet φ 0, tangentialDiv φ F y ∂μHE[2] ≠ 0 := by
  refine ⟨sphereSignedDist 1, id, continuous_sphereSignedDist 1,
    contDiffOn_openTube_sphereSignedDist (by norm_num) 3,
    isEikonalOn_openTube_sphereSignedDist (by norm_num),
    isCompact_closedTube_sphereSignedDist (1 / 2) 1, contDiff_id, ?_⟩
  rw [integral_tangentialDiv_id_sphereSignedDist_one_fin3]; positivity
end SphereWitnesses

end EuclideanGeometry
