module

public import PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
public import PaperLib.Geometry.Convex.CentroaffineSupport.SphericalCalculus
public import PaperLib.Geometry.Convex.CentroaffineSupport.SupportLaplacian
public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Centro-Affine Support Geometry: Metric, Connections, and Difference Tensor

This module develops the centro-affine differential geometry of smooth strictly convex bodies
($C^2_+$ / $C^3_+$) containing the origin in their interior on a finite-dimensional real inner
product space $(E, \langle \cdot, \cdot \rangle)$:

- **Tangential Hessian inverse and centro-affine metric**: `ConvexBody.tangentialHessianOf`,
  the apply-level inverse properties of `ConvexBody.tangentialHessianInv`, and the centro-affine
  metric `ConvexBody.centroaffineMetric` defined by
  $g_x(u, v) = h_K(x)^{-1} \langle A[h_K]_x u, v \rangle$ on
  $T_x \mathbb{S} = (\mathbb{R} x)^\perp$, together with symmetry and positive definiteness.
- **Centro-affine gradient**: `ConvexBody.centroaffineGrad`
  ($\nabla^g f(x) = h_K(x) A[h_K]_x^{-1} \bar{\nabla} f(x)$) and
  `ConvexBody.centroaffineGradNormSq`, satisfying
  $g_x(\nabla^g f(x), u) = \langle \bar{\nabla} f(x), u \rangle = df_x(u)$ and
  $\|\nabla^g f(x)\|_{g_x}^2 = h_K(x) \langle A[h_K]_x^{-1} \bar{\nabla} f(x),
  \bar{\nabla} f(x) \rangle$.
- **Primal and conormal centro-affine connections and difference tensor**:
  `ConvexBody.centroaffineConn`, `ConvexBody.centroaffineConormalConn`, and
  `ConvexBody.centroaffineDiffTensor`
  ($Q_x(u, v) = \nabla^*_u \tilde{v}(x) - \nabla_u \tilde{v}(x)$), establishing the primal and
  conormal Gauss–Weingarten equations, metric conjugacy of $\nabla$ and $\nabla^*$,
  torsion-freeness of $\nabla$ and $\nabla^*$, and total symmetry of the cubic form
  $g_x(Q_x(w_1, u), w_2)$.
- **Unit-ball specialization**: explicit evaluations on `ConvexBody.unitBall`.

## Main declarations

- `ConvexBody.tangentialHessianOf`, `ConvexBody.centroaffineMetric`,
  `ConvexBody.centroaffineMetric_symm`, `ConvexBody.IsC2Plus.centroaffineMetric_pos`.
- `ConvexBody.centroaffineGrad`, `ConvexBody.centroaffineGradNormSq`,
  `ConvexBody.centroaffineMetric_centroaffineGrad_left`,
  `ConvexBody.centroaffineMetric_centroaffineGrad_eq_mfderiv`,
  `ConvexBody.centroaffineGradNormSq_eq_inner_sphereGrad`.
- `ConvexBody.centroaffineConn`, `ConvexBody.centroaffineConormalConn`,
  `ConvexBody.centroaffineDiffTensor`, `ConvexBody.centroaffineConn_gaussWeingarten`,
  `ConvexBody.centroaffineConormalConn_gaussWeingarten`, `ConvexBody.centroaffineConn_conjugate`,
  `ConvexBody.centroaffineConormalConn_torsionFree`,
  `ConvexBody.centroaffineDiffTensor_eq_sub_conn`, `ConvexBody.inner_centroaffineDiffTensor_eq`,
  `ConvexBody.centroaffineMetric_centroaffineDiffTensor_symm_left`,
  `ConvexBody.centroaffineMetric_centroaffineDiffTensor_symm_right`,
  `ConvexBody.centroaffineDiffTensor_symm`, `ConvexBody.centroaffineConn_torsionFree`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped BigOperators ContDiff Gradient Manifold Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Private calculus and linear algebra helpers -/

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E]
    (x : Metric.sphere (0 : E) 1) : (x : E) ≠ 0 := fun h0 ↦ by
  have hnorm := norm_eq_of_mem_sphere x; rw [h0, norm_zero] at hnorm; norm_num at hnorm

private lemma innerSupportFun_ne_zero_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1) :
    K.innerSupportFun (x : E) ≠ 0 :=
  ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'

private lemma differentiableAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (hk : 1 ≤ k) {f : E → F}
    (hf : ContDiffOn ℝ k f ({0}ᶜ : Set E)) {z : E} (hz : z ≠ 0) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)).differentiableAt
    (by exact_mod_cast (by omega : k ≠ 0))

private lemma hasFDerivAt_eq_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {z : E} (hz : z ≠ 0) :
    HasFDerivAt h (innerSL ℝ (gradient h z)) z := by
  have hdiff := differentiableAt_of_contDiffOn (k := 2) (by omega) hh hz
  convert hdiff.hasGradientAt.hasFDerivAt using 1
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

private lemma fderiv_inner_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun z ↦ ⟪f z, g z⟫) x v = ⟪fderiv ℝ f x v, g x⟫ + ⟪f x, fderiv ℝ g x v⟫ := by
  rw [(hf.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    real_inner_comm]
  ring

/-! ### Section 1: Tangential Hessian inverse and centro-affine metric -/

section MetricAndGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The tangential Hessian $A[F]_x \colon (\mathbb{R} x)^\perp \to (\mathbb{R} x)^\perp$ of a
function $F \colon E \to \mathbb{R}$ at a unit direction $x \in \mathbb{S}^{d-1}$. -/
def tangentialHessianOf (F : E → ℝ) (x : Metric.sphere (0 : E) 1) :
    (ℝ ∙ (x : E))ᗮ →ₗ[ℝ] (ℝ ∙ (x : E))ᗮ :=
  tangentialHessian F (x : E)

/-- Definitional unfolding of `ConvexBody.tangentialHessianOf`. -/
theorem tangentialHessianOf_def (F : E → ℝ) (x : Metric.sphere (0 : E) 1) :
    tangentialHessianOf F x = tangentialHessian F (x : E) := (rfl)

@[simp, grind =]
theorem tangentialHessianOf_apply (F : E → ℝ) (x : Metric.sphere (0 : E) 1)
    (v : (ℝ ∙ (x : E))ᗮ) :
    tangentialHessianOf F x v = tangentialHessian F (x : E) v := (rfl)

/-- Right-inverse property $A[h_K]_x (A[h_K]_x^{-1} v) = v$ for a $C^2_+$ convex body. -/
theorem IsC2Plus.tangentialHessian_apply_tangentialHessianInv {K : ConvexBody E}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : E) 1) (v : (ℝ ∙ (x : E))ᗮ) :
    tangentialHessian K.innerSupportFun (x : E) (tangentialHessianInv K x v) = v :=
  LinearMap.congr_fun (hK.tangentialHessian_comp_tangentialHessianInv x) v

/-- Left-inverse property $A[h_K]_x^{-1} (A[h_K]_x v) = v$ for a $C^2_+$ convex body. -/
theorem IsC2Plus.tangentialHessianInv_apply_tangentialHessian {K : ConvexBody E}
    (hK : K.IsC2Plus) (x : Metric.sphere (0 : E) 1) (v : (ℝ ∙ (x : E))ᗮ) :
    tangentialHessianInv K x (tangentialHessian K.innerSupportFun (x : E) v) = v :=
  LinearMap.congr_fun (hK.tangentialHessianInv_comp_tangentialHessian x) v

/-- For `unitBall n`, `tangentialHessianInv` is the identity on `(ℝ ∙ (x : E))ᗮ`. -/
@[simp]
theorem tangentialHessianInv_unitBall {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    tangentialHessianInv (unitBall n) x = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  have h := (isC2Plus_unitBall n).tangentialHessianInv_apply_tangentialHessian x v
  rwa [tangentialHessian_unitBall, LinearMap.id_apply] at h

/-- The **centro-affine metric** $g_x(u, v) = h_K(x)^{-1} \langle A[h_K]_x u, v \rangle$ of a
convex body $K$ at a unit direction $x \in \mathbb{S}^{d-1}$. -/
def centroaffineMetric (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u v : (ℝ ∙ (x : E))ᗮ) : ℝ :=
  (K.innerSupportFun (x : E))⁻¹ * ⟪tangentialHessian K.innerSupportFun (x : E) u, v⟫

/-- Definitional unfolding of `ConvexBody.centroaffineMetric`. -/
theorem centroaffineMetric_def (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x u v =
      (K.innerSupportFun (x : E))⁻¹ * ⟪tangentialHessian K.innerSupportFun (x : E) u, v⟫ :=
  (rfl)

@[simp]
theorem centroaffineMetric_zero_left (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (v : (ℝ ∙ (x : E))ᗮ) : K.centroaffineMetric x 0 v = 0 := by
  simp [centroaffineMetric_def]

@[simp]
theorem centroaffineMetric_zero_right (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u : (ℝ ∙ (x : E))ᗮ) : K.centroaffineMetric x u 0 = 0 := by
  simp [centroaffineMetric_def]

/-- Left additivity of the centro-affine metric. -/
theorem centroaffineMetric_add_left (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u₁ u₂ v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (u₁ + u₂) v =
      K.centroaffineMetric x u₁ v + K.centroaffineMetric x u₂ v := by
  simp only [centroaffineMetric_def, map_add, inner_add_left, mul_add]

/-- Right additivity of the centro-affine metric. -/
theorem centroaffineMetric_add_right (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u v₁ v₂ : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x u (v₁ + v₂) =
      K.centroaffineMetric x u v₁ + K.centroaffineMetric x u v₂ := by
  simp only [centroaffineMetric_def, inner_add_right, mul_add]

/-- Left homogeneity of the centro-affine metric. -/
theorem centroaffineMetric_smul_left (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (c : ℝ) (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (c • u) v = c * K.centroaffineMetric x u v := by
  simp only [centroaffineMetric_def, map_smul, real_inner_smul_left]; ring

/-- Right homogeneity of the centro-affine metric. -/
theorem centroaffineMetric_smul_right (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (c : ℝ) (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x u (c • v) = c * K.centroaffineMetric x u v := by
  simp only [centroaffineMetric_def, real_inner_smul_right]; ring

@[simp]
theorem centroaffineMetric_neg_left (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (-u) v = -K.centroaffineMetric x u v := by
  simpa only [neg_one_smul, neg_one_mul] using K.centroaffineMetric_smul_left x (-1) u v

@[simp]
theorem centroaffineMetric_neg_right (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x u (-v) = -K.centroaffineMetric x u v := by
  simpa only [neg_one_smul, neg_one_mul] using K.centroaffineMetric_smul_right x (-1) u v

/-- Left subadditivity of the centro-affine metric. -/
theorem centroaffineMetric_sub_left (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u₁ u₂ v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (u₁ - u₂) v =
      K.centroaffineMetric x u₁ v - K.centroaffineMetric x u₂ v := by
  rw [sub_eq_add_neg, K.centroaffineMetric_add_left, K.centroaffineMetric_neg_left,
    sub_eq_add_neg]

/-- Right subadditivity of the centro-affine metric. -/
theorem centroaffineMetric_sub_right (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u v₁ v₂ : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x u (v₁ - v₂) =
      K.centroaffineMetric x u v₁ - K.centroaffineMetric x u v₂ := by
  rw [sub_eq_add_neg, K.centroaffineMetric_add_right, K.centroaffineMetric_neg_right,
    sub_eq_add_neg]

/-- Symmetry of the centro-affine metric $g_x(u, v) = g_x(v, u)$ when $h_K \in C^2(E \setminus
\{0\})$. -/
theorem centroaffineMetric_symm {K : ConvexBody E}
    (hh : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E)) (x : Metric.sphere (0 : E) 1)
    (u v : (ℝ ∙ (x : E))ᗮ) : K.centroaffineMetric x u v = K.centroaffineMetric x v u := by
  simp only [centroaffineMetric_def]
  rw [tangentialHessian_isSymmetric hh (sphere_val_ne_zero x) u v, real_inner_comm]

/-- Positive definiteness of the centro-affine metric $g_x(u, u) > 0$ ($u \ne 0$) for a $C^2_+$
convex body with $0 \in \mathrm{int}(K)$. -/
theorem IsC2Plus.centroaffineMetric_pos {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    {u : (ℝ ∙ (x : E))ᗮ} (hu : u ≠ 0) : 0 < K.centroaffineMetric x u u :=
  mul_pos (inv_pos.mpr ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x))
    (hK.tangentialHessian_pos x hu)

/-- Nonnegativity of $g_x(u, u)$ for a $C^2_+$ convex body with $0 \in \mathrm{int}(K)$. -/
theorem IsC2Plus.centroaffineMetric_nonneg {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (u : (ℝ ∙ (x : E))ᗮ) : 0 ≤ K.centroaffineMetric x u u := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact (hK.centroaffineMetric_pos h0 x hu).le

/-- Nondegeneracy of the centro-affine metric: if $g_x(u, v) = 0$ for all $v$, then $u = 0$. -/
theorem IsC2Plus.eq_zero_of_forall_centroaffineMetric_eq_zero {K : ConvexBody E}
    (hK : K.IsC2Plus) (h0 : (0 : E) ∈ interior (K : Set E)) {x : Metric.sphere (0 : E) 1}
    {u : (ℝ ∙ (x : E))ᗮ} (hu : ∀ v : (ℝ ∙ (x : E))ᗮ, K.centroaffineMetric x u v = 0) :
    u = 0 := by
  by_contra hne
  exact (hK.centroaffineMetric_pos h0 x hne).ne' (hu u)

/-- On `unitBall n`, the centro-affine metric coincides with the ambient Euclidean inner
product on `(ℝ ∙ (x : E))ᗮ`. -/
@[simp]
theorem centroaffineMetric_unitBall {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (u v : (ℝ ∙ (x : EuclideanSpace ℝ (Fin n)))ᗮ) :
    (unitBall n).centroaffineMetric x u v = ⟪u, v⟫ := by
  simp [centroaffineMetric_def, norm_eq_of_mem_sphere x]

/-- The **centro-affine gradient** $\nabla^g f(x) = h_K(x) A[h_K]_x^{-1} \bar{\nabla} f(x) \in
(\mathbb{R} x)^\perp$ of $f \colon \mathbb{S}^{d-1} \to \mathbb{R}$. -/
def centroaffineGrad (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) : (ℝ ∙ (x : E))ᗮ :=
  K.innerSupportFun (x : E) • tangentialHessianInv K x (Metric.sphereGradOrth f x)

/-- Definitional unfolding of `ConvexBody.centroaffineGrad`. -/
theorem centroaffineGrad_def (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) :
    K.centroaffineGrad f x =
      K.innerSupportFun (x : E) • tangentialHessianInv K x (Metric.sphereGradOrth f x) :=
  (rfl)

/-- The squared centro-affine gradient norm $\|\nabla^g f(x)\|_{g_x}^2 = g_x(\nabla^g f(x),
\nabla^g f(x))$. -/
def centroaffineGradNormSq (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) : ℝ :=
  K.centroaffineMetric x (K.centroaffineGrad f x) (K.centroaffineGrad f x)

/-- Definitional unfolding of `ConvexBody.centroaffineGradNormSq`. -/
theorem centroaffineGradNormSq_def (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) :
    K.centroaffineGradNormSq f x =
      K.centroaffineMetric x (K.centroaffineGrad f x) (K.centroaffineGrad f x) :=
  (rfl)

/-- Riesz duality of the centro-affine gradient: $g_x(\nabla^g f(x), u) =
\langle \bar{\nabla} f(x), u \rangle$ for every $u \in (\mathbb{R} x)^\perp$. -/
theorem centroaffineMetric_centroaffineGrad_left {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) (u : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (K.centroaffineGrad f x) u = ⟪Metric.sphereGrad f x, (u : E)⟫ := by
  have hhx : K.innerSupportFun (x : E) ≠ 0 :=
    ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
  rw [centroaffineMetric_def, centroaffineGrad_def, map_smul,
    hK.tangentialHessian_apply_tangentialHessianInv, real_inner_smul_left, ← mul_assoc,
    inv_mul_cancel₀ hhx, one_mul, Submodule.coe_inner, Metric.coe_sphereGradOrth]

/-- Right Riesz duality of the centro-affine gradient: $g_x(u, \nabla^g f(x)) =
\langle \bar{\nabla} f(x), u \rangle$. -/
theorem centroaffineMetric_centroaffineGrad_right {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) (u : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x u (K.centroaffineGrad f x) = ⟪Metric.sphereGrad f x, (u : E)⟫ := by
  rw [centroaffineMetric_symm (isC2Plus_iff.mp hK).1 x u (K.centroaffineGrad f x),
    centroaffineMetric_centroaffineGrad_left hK h0 f x u]

/-- Differential pairing of the centro-affine gradient: $g_x(\nabla^g f(x), u) = df_x(u)$. -/
theorem centroaffineMetric_centroaffineGrad_eq_mfderiv {n : ℕ}
    [Fact (Module.finrank ℝ E = n + 1)] {x : Metric.sphere (0 : E) 1}
    {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f x)
    (u : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (K.centroaffineGrad f x) u =
      mfderiv (𝓡 n) 𝓘(ℝ) f x ((TauCeti.sphereTangentEquiv x).symm u) := by
  rw [Metric.mfderiv_sphere_apply_eq_inner_sphereGrad hf, LinearIsometryEquiv.apply_symm_apply,
    centroaffineMetric_centroaffineGrad_left hK h0 f x u]

/-- Quadratic expansion of the squared centro-affine gradient norm:
$\|\nabla^g f(x)\|_{g_x}^2 = h_K(x) \langle A[h_K]_x^{-1} \bar{\nabla} f(x), \bar{\nabla} f(x)
\rangle$. -/
theorem centroaffineGradNormSq_eq_inner_sphereGrad {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) :
    K.centroaffineGradNormSq f x =
      K.innerSupportFun (x : E) *
        ⟪(tangentialHessianInv K x (Metric.sphereGradOrth f x) : E), Metric.sphereGrad f x⟫ := by
  rw [centroaffineGradNormSq_def, centroaffineMetric_centroaffineGrad_left hK h0,
    centroaffineGrad_def, SetLike.val_smul, real_inner_smul_right, real_inner_comm]

/-- On `unitBall n`, `(unitBall n).centroaffineGrad f x` has ambient value
`Metric.sphereGrad f x`. -/
@[simp]
theorem coe_centroaffineGrad_unitBall {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (((unitBall n).centroaffineGrad f x : (ℝ ∙ (x : EuclideanSpace ℝ (Fin n)))ᗮ) :
      EuclideanSpace ℝ (Fin n)) = Metric.sphereGrad f x := by
  simp [centroaffineGrad_def, norm_eq_of_mem_sphere x]

end MetricAndGrad

/-! ### Section 2: Primal and conormal centro-affine connections and difference tensor -/

section ConnectionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **primal centro-affine connection** $\nabla_u V(x) \in (\mathbb{R} x)^\perp$ of a vector
field $V \colon \mathbb{S}^{d-1} \to E$ along $u \in (\mathbb{R} x)^\perp$, induced by the
centro-affine immersion $X(x) = D h_K(x)$ with transversal normal $\xi(x) = D h_K(x)$. -/
def centroaffineConn [FiniteDimensional ℝ E] (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u : (ℝ ∙ (x : E))ᗮ) (V : Metric.sphere (0 : E) 1 → E) : (ℝ ∙ (x : E))ᗮ :=
  tangentialHessianInv K x
    ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
      (fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
        (tangentialHessian K.innerSupportFun (y : E)
          ((ℝ ∙ (y : E))ᗮ.orthogonalProjectionOnto (V y)) : E))) (x : E) (u : E) +
        K.centroaffineMetric x u ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto (V x)) •
          gradient K.innerSupportFun (x : E)))

/-- Definitional unfolding of `ConvexBody.centroaffineConn`. -/
theorem centroaffineConn_def [FiniteDimensional ℝ E] (K : ConvexBody E)
    (x : Metric.sphere (0 : E) 1) (u : (ℝ ∙ (x : E))ᗮ) (V : Metric.sphere (0 : E) 1 → E) :
    K.centroaffineConn x u V =
      tangentialHessianInv K x
        ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
          (fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
            (tangentialHessian K.innerSupportFun (y : E)
              ((ℝ ∙ (y : E))ᗮ.orthogonalProjectionOnto (V y)) : E))) (x : E) (u : E) +
            K.centroaffineMetric x u ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto (V x)) •
              gradient K.innerSupportFun (x : E))) :=
  (rfl)

/-- The **conormal centro-affine connection** $\nabla^\ast_u V(x) \in (\mathbb{R} x)^\perp$ of a
vector field $V \colon \mathbb{S}^{d-1} \to E$ along $u \in (\mathbb{R} x)^\perp$, induced by
the conormal immersion $\xi^\ast(x) = h_K(x)^{-1} x$. -/
def centroaffineConormalConn (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u : (ℝ ∙ (x : E))ᗮ) (V : Metric.sphere (0 : E) 1 → E) : (ℝ ∙ (x : E))ᗮ :=
  K.innerSupportFun (x : E) •
    ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
      (fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
        fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (V y))) (x : E) (u : E)))

/-- Definitional unfolding of `ConvexBody.centroaffineConormalConn`. -/
theorem centroaffineConormalConn_def (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (u : (ℝ ∙ (x : E))ᗮ) (V : Metric.sphere (0 : E) 1 → E) :
    K.centroaffineConormalConn x u V =
      K.innerSupportFun (x : E) •
        ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
          (fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
            fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (V y))) (x : E) (u : E))) :=
  (rfl)

/-- The **centro-affine difference tensor** $Q_x(u, v) = \nabla^\ast_u \tilde{v}(x) -
\nabla_u \tilde{v}(x) \in (\mathbb{R} x)^\perp$ for $u, v \in (\mathbb{R} x)^\perp$. -/
def centroaffineDiffTensor [FiniteDimensional ℝ E] (K : ConvexBody E)
    (x : Metric.sphere (0 : E) 1) (u v : (ℝ ∙ (x : E))ᗮ) : (ℝ ∙ (x : E))ᗮ :=
  K.centroaffineConormalConn x u
      (fun y : Metric.sphere (0 : E) 1 ↦ (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)) -
    K.centroaffineConn x u
      (fun y : Metric.sphere (0 : E) 1 ↦ (v : E) - ⟪(v : E), (y : E)⟫ • (y : E))

/-- Definitional unfolding of `ConvexBody.centroaffineDiffTensor`. -/
theorem centroaffineDiffTensor_def [FiniteDimensional ℝ E] (K : ConvexBody E)
    (x : Metric.sphere (0 : E) 1) (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineDiffTensor x u v =
      K.centroaffineConormalConn x u
          (fun y : Metric.sphere (0 : E) 1 ↦ (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)) -
        K.centroaffineConn x u
          (fun y : Metric.sphere (0 : E) 1 ↦ (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)) :=
  (rfl)

end ConnectionDefs

section Connections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev sphereTanExt {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ)
    (y : Metric.sphere (0 : E) 1) : E :=
  (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)

private lemma orthogonalProjectionOnto_coe_subtype {W : Submodule ℝ E} (v : W) :
    W.orthogonalProjectionOnto (v : E) = v :=
  Subtype.ext (W.starProjection_eq_self_iff.mpr v.2)

private lemma hasFDerivAt_inv_smul_id {h : E → ℝ} (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    {z : E} (hz : z ≠ 0) (hhz : h z ≠ 0) :
    HasFDerivAt (fun w : E ↦ (h w)⁻¹ • w)
      (-((h z) ^ 2)⁻¹ • (innerSL ℝ (gradient h z)).smulRight z +
        (h z)⁻¹ • ContinuousLinearMap.id ℝ E) z := by
  have hinv : HasFDerivAt (fun w : E ↦ (h w)⁻¹) (-((h z) ^ 2)⁻¹ • innerSL ℝ (gradient h z)) z :=
    ((hasDerivAt_inv hhz).comp_hasFDerivAt z (hasFDerivAt_eq_innerSL_gradient hh hz)).congr_fderiv
      (by ext v; simp)
  exact (hinv.smul (hasFDerivAt_id z)).congr_fderiv (by
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq, smul_smul]; abel)

private lemma fderiv_inv_smul_id_apply {h : E → ℝ} (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    {z : E} (hz : z ≠ 0) (hhz : h z ≠ 0) (v : E) :
    fderiv ℝ (fun w : E ↦ (h w)⁻¹ • w) z v =
      (-((h z) ^ 2)⁻¹ * ⟪gradient h z, v⟫) • z + (h z)⁻¹ • v := by
  rw [(hasFDerivAt_inv_smul_id hh hz hhz).fderiv]
  simp [smul_smul]

private lemma inner_gradient_fderiv_inv_smul_id {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ w (c : ℝ), 0 ≤ c → h (c • w) = c * h w)
    {z : E} (hz : z ≠ 0) (hhz : h z ≠ 0) (v : E) :
    ⟪gradient h z, fderiv ℝ (fun w : E ↦ (h w)⁻¹ • w) z v⟫ = 0 := by
  rw [fderiv_inv_smul_id_apply hh hz hhz v, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_gradient_self_eq hh hh_hom hz]
  field_simp [hhz]; ring

private lemma starProjection_fderiv_inv_smul_id {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {x : Metric.sphere (0 : E) 1}
    (hhx : h (x : E) ≠ 0) (v : (ℝ ∙ (x : E))ᗮ) :
    (ℝ ∙ (x : E))ᗮ.starProjection
        (fderiv ℝ (fun w : E ↦ (h w)⁻¹ • w) (x : E) (v : E)) =
      (h (x : E))⁻¹ • (v : E) := by
  rw [fderiv_inv_smul_id_apply hh (sphere_val_ne_zero x) hhx (v : E), map_add, map_smul, map_smul,
    (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
    smul_zero, zero_add, (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr v.2]

private lemma eq_of_inner_gradient_eq_of_starProjection_eq {h : E → ℝ}
    (hh : ContDiffOn ℝ 2 h ({0}ᶜ : Set E))
    (hh_hom : ∀ w (c : ℝ), 0 ≤ c → h (c • w) = c * h w)
    {x : Metric.sphere (0 : E) 1} (hhx : h (x : E) ≠ 0) {w₁ w₂ : E}
    (hgrad : ⟪gradient h (x : E), w₁⟫ = ⟪gradient h (x : E), w₂⟫)
    (hproj : (ℝ ∙ (x : E))ᗮ.starProjection w₁ = (ℝ ∙ (x : E))ᗮ.starProjection w₂) :
    w₁ = w₂ := by
  have hmem : w₁ - w₂ ∈ (ℝ ∙ (x : E))ᗮᗮ := by
    rw [← (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff, map_sub, hproj, sub_self]
  rw [Submodule.orthogonal_orthogonal] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hin : ⟪gradient h (x : E), w₁ - w₂⟫ = 0 := by rw [inner_sub_right, hgrad, sub_self]
  rw [← hc, real_inner_smul_right, inner_gradient_self_eq hh hh_hom (sphere_val_ne_zero x),
    mul_eq_zero] at hin
  rcases hin with rfl | h0
  · rw [zero_smul] at hc; exact sub_eq_zero.mp hc.symm
  · exact absurd h0 hhx

/-- **Primal Gauss–Weingarten equation**: differentiating the pushforward $A[h_K]_y V(y)$ along
$u \in (\mathbb{R} x)^\perp$ splits into $A[h_K]_x(\nabla_u V(x)) - g_x(u, V(x)) D h_K(x)$. -/
theorem centroaffineConn_gaussWeingarten {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) {V : Metric.sphere (0 : E) 1 → E}
    (hV : ∀ y : Metric.sphere (0 : E) 1, V y ∈ (ℝ ∙ (y : E))ᗮ)
    {x : Metric.sphere (0 : E) 1} (u : (ℝ ∙ (x : E))ᗮ)
    (hV_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      (tangentialHessian K.innerSupportFun (y : E) ⟨V y, hV y⟩ : E))) (x : E)) :
    fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
        (tangentialHessian K.innerSupportFun (y : E) ⟨V y, hV y⟩ : E))) (x : E) (u : E) =
      (tangentialHessian K.innerSupportFun (x : E) (K.centroaffineConn x u V) : E) -
        K.centroaffineMetric x u ⟨V x, hV x⟩ • gradient K.innerSupportFun (x : E) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom := fun z (c : ℝ) (hc : 0 ≤ c) ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hhx : K.innerSupportFun (x : E) ≠ 0 := innerSupportFun_ne_zero_of_zero_mem_interior h0 x
  let Ψ : Metric.sphere (0 : E) 1 → E := fun y ↦
    (tangentialHessian K.innerSupportFun (y : E) ⟨V y, hV y⟩ : E)
  have hΨ_ext : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      (tangentialHessian K.innerSupportFun (y : E)
        ((ℝ ∙ (y : E))ᗮ.orthogonalProjectionOnto (V y)) : E)) =
      Metric.sphereZeroHomogExt Ψ := by
    congr 1; ext y; dsimp only [Ψ]; rw [orthogonalProjectionOnto_coe_subtype ⟨V y, hV y⟩]
  have horth_all : ∀ z : E, ⟪Metric.sphereZeroHomogExt Ψ z, z⟫ = 0 := fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [Metric.sphereZeroHomogExt_of_ne_zero hz]
      set y : Metric.sphere (0 : E) 1 := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne'])⟩
      have hy_orth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (tangentialHessian K.innerSupportFun (y : E) ⟨V y, hV y⟩).2
      have hz_eq : z = ‖z‖ • (y : E) := by
        dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      rw [hz_eq, real_inner_smul_right, hy_orth, mul_zero]
  have hfd_inner := fderiv_inner_apply hV_diff differentiableAt_fun_id (u : E)
  rw [show (fun z : E ↦ ⟪Metric.sphereZeroHomogExt Ψ z, z⟫) = fun _ ↦ (0 : ℝ) from
      funext horth_all,
    fderiv_const_apply, zero_apply, fderiv_fun_id,
    ContinuousLinearMap.id_apply, Metric.sphereZeroHomogExt_coe_sphere] at hfd_inner
  have hΨx_u : ⟪Ψ x, (u : E)⟫ =
      K.innerSupportFun (x : E) * K.centroaffineMetric x u ⟨V x, hV x⟩ := by
    dsimp only [Ψ]
    rw [real_inner_comm, ← Submodule.coe_inner,
      (tangentialHessian_isSymmetric hh_diff hx_ne u ⟨V x, hV x⟩).symm,
      centroaffineMetric_def, ← mul_assoc, mul_inv_cancel₀ hhx, one_mul]
  let W : E := fderiv ℝ (Metric.sphereZeroHomogExt Ψ) (x : E) (u : E) +
    K.centroaffineMetric x u ⟨V x, hV x⟩ • gradient K.innerSupportFun (x : E)
  have hW_mem : W ∈ (ℝ ∙ (x : E))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    dsimp only [W]
    rw [inner_add_left, real_inner_smul_left, inner_gradient_self_eq hh_diff hh_hom hx_ne,
      mul_comm (K.centroaffineMetric x u ⟨V x, hV x⟩)]
    linarith
  have hconn_eq : (tangentialHessian K.innerSupportFun (x : E) (K.centroaffineConn x u V) : E) =
      W := by
    rw [centroaffineConn_def, hΨ_ext, orthogonalProjectionOnto_coe_subtype ⟨V x, hV x⟩,
      hK.tangentialHessian_apply_tangentialHessianInv]
    exact (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr hW_mem
  rw [hconn_eq]; dsimp only [W]; abel

/-- **Conormal Gauss–Weingarten equation**: differentiating the conormal pushforward
$d\xi^\ast_y(V(y))$ along $u \in (\mathbb{R} x)^\perp$ splits into
$d\xi^\ast_x(\nabla^\ast_u V(x)) - g_x(u, V(x)) \xi^\ast(x)$. -/
theorem centroaffineConormalConn_gaussWeingarten {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) {V : Metric.sphere (0 : E) 1 → E}
    (hV : ∀ y : Metric.sphere (0 : E) 1, V y ∈ (ℝ ∙ (y : E))ᗮ)
    {x : Metric.sphere (0 : E) 1} (u : (ℝ ∙ (x : E))ᗮ)
    (hV_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (V y))) (x : E)) :
    fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
        fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (V y))) (x : E) (u : E) =
      fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (x : E)
          (K.centroaffineConormalConn x u V : E) -
        K.centroaffineMetric x u ⟨V x, hV x⟩ • ((K.innerSupportFun (x : E))⁻¹ • (x : E)) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom := fun z (c : ℝ) (hc : 0 ≤ c) ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hhx : K.innerSupportFun (x : E) ≠ 0 := innerSupportFun_ne_zero_of_zero_mem_interior h0 x
  let Φ : Metric.sphere (0 : E) 1 → E := fun y ↦
    fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (V y)
  have horth_all : ∀ z : E, ⟪gradient K.innerSupportFun z, Metric.sphereZeroHomogExt Φ z⟫ = 0 := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      rw [Metric.sphereZeroHomogExt_of_ne_zero hz]
      set y : Metric.sphere (0 : E) 1 := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne'])⟩
      have hy_ne : (y : E) ≠ 0 := sphere_val_ne_zero y
      have hhy : K.innerSupportFun (y : E) ≠ 0 :=
        innerSupportFun_ne_zero_of_zero_mem_interior h0 y
      have hz_eq : z = ‖z‖ • (y : E) := by
        dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
      rw [hz_eq, gradient_smul_of_pos hh_diff hh_hom hy_ne hz_pos]
      exact inner_gradient_fderiv_inv_smul_id hh_diff hh_hom hy_ne hhy (V y)
  have hfd_inner := fderiv_inner_apply
    (gradient_differentiableAt_of_contDiffOn hh_diff hx_ne) hV_diff (u : E)
  rw [show (fun z : E ↦ ⟪gradient K.innerSupportFun z, Metric.sphereZeroHomogExt Φ z⟫) =
      fun _ ↦ (0 : ℝ) from funext horth_all,
    fderiv_const_apply, zero_apply,
    Metric.sphereZeroHomogExt_coe_sphere] at hfd_inner
  have hhess_Φx : ⟪fderiv ℝ (gradient K.innerSupportFun) (x : E) (u : E), Φ x⟫ =
      K.centroaffineMetric x u ⟨V x, hV x⟩ := by
    dsimp only [Φ]
    rw [fderiv_inv_smul_id_apply hh_diff hx_ne hhx (V x),
      inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_fderiv_gradient_symm hh_diff hx_ne (u : E) (x : E),
      fderiv_gradient_self hh_diff hh_hom hx_ne, inner_zero_right, mul_zero, zero_add]
    change (K.innerSupportFun (x : E))⁻¹ *
      ⟪fderiv ℝ (gradient K.innerSupportFun) (x : E) (u : E),
        ((⟨V x, hV x⟩ : (ℝ ∙ (x : E))ᗮ) : E)⟫ = _
    rw [← inner_tangentialHessian_eq, centroaffineMetric_def]
  apply eq_of_inner_gradient_eq_of_starProjection_eq hh_diff hh_hom hhx
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      inner_gradient_self_eq hh_diff hh_hom hx_ne, inv_mul_cancel₀ hhx, mul_one,
      inner_gradient_fderiv_inv_smul_id hh_diff hh_hom hx_ne hhx, zero_sub]
    linarith
  · rw [map_sub, map_smul, map_smul,
      (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
      smul_zero, smul_zero, sub_zero,
      starProjection_fderiv_inv_smul_id hh_diff hhx (K.centroaffineConormalConn x u V),
      centroaffineConormalConn_def, SetLike.val_smul, smul_smul, mul_comm,
      mul_inv_cancel₀ hhx, one_smul]
    rfl

/-- **Metric conjugacy of $\nabla$ and $\nabla^\ast$**: for any two differentiable tangential
vector fields $V, W$ on $\mathbb{S}^{d-1}$,
$d(g(V, W))_x(u) = g_x(\nabla_u V(x), W(x)) + g_x(V(x), \nabla^\ast_u W(x))$. -/
theorem centroaffineConn_conjugate {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) {V W : Metric.sphere (0 : E) 1 → E}
    (hV : ∀ y : Metric.sphere (0 : E) 1, V y ∈ (ℝ ∙ (y : E))ᗮ)
    (hW : ∀ y : Metric.sphere (0 : E) 1, W y ∈ (ℝ ∙ (y : E))ᗮ)
    {x : Metric.sphere (0 : E) 1} (u : (ℝ ∙ (x : E))ᗮ)
    (hV_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      (tangentialHessian K.innerSupportFun (y : E) ⟨V y, hV y⟩ : E))) (x : E))
    (hW_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (W y))) (x : E)) :
    fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
        K.centroaffineMetric y ⟨V y, hV y⟩ ⟨W y, hW y⟩)) (x : E) (u : E) =
      K.centroaffineMetric x (K.centroaffineConn x u V) ⟨W x, hW x⟩ +
        K.centroaffineMetric x ⟨V x, hV x⟩ (K.centroaffineConormalConn x u W) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom := fun z (c : ℝ) (hc : 0 ≤ c) ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hhx : K.innerSupportFun (x : E) ≠ 0 := innerSupportFun_ne_zero_of_zero_mem_interior h0 x
  let Ψ : Metric.sphere (0 : E) 1 → E := fun y ↦
    (tangentialHessian K.innerSupportFun (y : E) ⟨V y, hV y⟩ : E)
  let Φ : Metric.sphere (0 : E) 1 → E := fun y ↦
    fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (W y)
  have hpair (y : Metric.sphere (0 : E) 1) (a b : (ℝ ∙ (y : E))ᗮ) :
      ⟪(tangentialHessian K.innerSupportFun (y : E) a : E),
        fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (b : E)⟫ =
      K.centroaffineMetric y a b := by
    have hhy : K.innerSupportFun (y : E) ≠ 0 :=
      ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 y).ne'
    rw [fderiv_inv_smul_id_apply hh_diff (sphere_val_ne_zero y) hhy (b : E), inner_add_right,
      real_inner_smul_right, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (tangentialHessian K.innerSupportFun (y : E) a).2,
      mul_zero, zero_add, mul_comm, ← Submodule.coe_inner, centroaffineMetric_def, mul_comm]
  have hext_eq : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      K.centroaffineMetric y ⟨V y, hV y⟩ ⟨W y, hW y⟩) =
      fun z : E ↦ ⟪Metric.sphereZeroHomogExt Ψ z, Metric.sphereZeroHomogExt Φ z⟫ := by
    ext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp only [Metric.sphereZeroHomogExt_of_ne_zero hz, Ψ, Φ]
      exact (hpair _ _ _).symm
  rw [hext_eq, fderiv_inner_apply hV_diff hW_diff (u : E), Metric.sphereZeroHomogExt_coe_sphere,
    Metric.sphereZeroHomogExt_coe_sphere, centroaffineConn_gaussWeingarten hK h0 hV u hV_diff,
    centroaffineConormalConn_gaussWeingarten hK h0 hW u hW_diff]
  rw [inner_sub_left, real_inner_smul_left,
    inner_gradient_fderiv_inv_smul_id hh_diff hh_hom hx_ne hhx (W x), mul_zero, sub_zero,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (tangentialHessian K.innerSupportFun (x : E) ⟨V x, hV x⟩).2,
    mul_zero, mul_zero, sub_zero, hpair x _ ⟨W x, hW x⟩, hpair x ⟨V x, hV x⟩ _]

omit [FiniteDimensional ℝ E] in
private lemma fderiv_norm_apply_eq_zero_of_orth {x : Metric.sphere (0 : E) 1}
    {u : (ℝ ∙ (x : E))ᗮ} :
    fderiv ℝ (fun z : E ↦ ‖z‖) (x : E) (u : E) = 0 := by
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hpos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx_ne
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt (x : E)
    (hasStrictFDerivAt_norm_sq (x : E)).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ (x : E) at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  rw [hcomp.fderiv]
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2]

private lemma coe_centroaffineConormalConn_eq {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) {V : Metric.sphere (0 : E) 1 → E}
    (hV : ∀ y : Metric.sphere (0 : E) 1, V y ∈ (ℝ ∙ (y : E))ᗮ)
    {x : Metric.sphere (0 : E) 1} (u : (ℝ ∙ (x : E))ᗮ)
    (hV_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt V) (x : E)) :
    (K.centroaffineConormalConn x u V : E) =
      (ℝ ∙ (x : E))ᗮ.starProjection (fderiv ℝ (Metric.sphereZeroHomogExt V) (x : E) (u : E)) -
        ((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫) • V x -
        ((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), V x⟫) • (u : E) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hnx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hhx : K.innerSupportFun (x : E) ≠ 0 :=
    ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
  let Vext : E → E := Metric.sphereZeroHomogExt V
  let φ₁ : E → ℝ := fun z ↦
    -‖z‖ * ((K.innerSupportFun z) ^ 2)⁻¹ * ⟪gradient K.innerSupportFun z, Vext z⟫
  let φ₂ : E → ℝ := fun z ↦ ‖z‖ * (K.innerSupportFun z)⁻¹
  let G : E → E := fun z ↦ φ₁ z • z + φ₂ z • Vext z
  have hev : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (V y)) =ᶠ[𝓝 (x : E)] G := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let y : Metric.sphere (0 : E) 1 := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne'])⟩
    have hy_ne : (y : E) ≠ 0 := sphere_val_ne_zero y
    have hhy : K.innerSupportFun (y : E) ≠ 0 :=
      ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 y).ne'
    have hz_eq : z = ‖z‖ • (y : E) := by
      dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz]
    change fderiv ℝ (fun w : E ↦ (K.innerSupportFun w)⁻¹ • w) (y : E) (V y) = G z
    rw [fderiv_inv_smul_id_apply hh_diff hy_ne hhy (V y)]
    have hVy : V y = Vext z := by
      dsimp only [Vext]; rw [Metric.sphereZeroHomogExt_of_ne_zero hz]
    have hgy : gradient K.innerSupportFun (y : E) = gradient K.innerSupportFun z := by
      rw [hz_eq, gradient_smul_of_pos hh_diff hh_hom hy_ne hz_pos]
    have hhy_z : K.innerSupportFun (y : E) = ‖z‖⁻¹ * K.innerSupportFun z := by
      have := hh_hom (y : E) ‖z‖ hz_pos.le; rw [← hz_eq] at this
      rw [this, inv_mul_cancel_left₀ hz_pos.ne']
    dsimp only [G, φ₁, φ₂]
    rw [hVy, hgy, hhy_z, show (y : E) = ‖z‖⁻¹ • z from rfl, smul_smul]
    congr 1
    · congr 1; field_simp [hz_pos.ne', hhx]
    · congr 1; field_simp [hz_pos.ne', hhx]
  have hnorm_diff : DifferentiableAt ℝ (fun z : E ↦ ‖z‖) (x : E) :=
    (contDiffAt_norm (n := 1) ℝ hx_ne).differentiableAt one_ne_zero
  have hh_at : DifferentiableAt ℝ K.innerSupportFun (x : E) :=
    differentiableAt_of_contDiffOn (by omega : 1 ≤ 2) hh_diff hx_ne
  have hg_at : DifferentiableAt ℝ (gradient K.innerSupportFun) (x : E) :=
    gradient_differentiableAt_of_contDiffOn hh_diff hx_ne
  have hφ₁_diff : DifferentiableAt ℝ φ₁ (x : E) :=
    ((hnorm_diff.neg.mul ((hh_at.pow 2).inv (pow_ne_zero 2 hhx))).mul
      (hg_at.inner ℝ hV_diff))
  have hφ₂_diff : DifferentiableAt ℝ φ₂ (x : E) := hnorm_diff.mul (hh_at.inv hhx)
  have hφ₂_deriv : fderiv ℝ φ₂ (x : E) (u : E) =
      -((K.innerSupportFun (x : E)) ^ 2)⁻¹ * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫ := by
    have hd := hnorm_diff.hasFDerivAt.mul
      ((hasDerivAt_inv hhx).comp_hasFDerivAt (x : E) hh_at.hasFDerivAt)
    change fderiv ℝ ((fun z ↦ ‖z‖) * ((fun y ↦ y⁻¹) ∘ K.innerSupportFun)) (x : E) (u : E) = _
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, fderiv_norm_apply_eq_zero_of_orth,
      hnx, one_smul, smul_eq_mul, Function.comp_apply,
      (hasFDerivAt_eq_innerSL_gradient hh_diff hx_ne).fderiv, innerSL_apply_apply]
    ring
  have hG_deriv : fderiv ℝ G (x : E) (u : E) =
      (fderiv ℝ φ₁ (x : E) (u : E)) • (x : E) + φ₁ (x : E) • (u : E) +
        (fderiv ℝ φ₂ (x : E) (u : E)) • Vext (x : E) +
        φ₂ (x : E) • fderiv ℝ Vext (x : E) (u : E) := by
    have hd := (hφ₁_diff.hasFDerivAt.smul (hasFDerivAt_id (x : E))).add
      (hφ₂_diff.hasFDerivAt.smul hV_diff.hasFDerivAt)
    change fderiv ℝ (φ₁ • id + φ₂ • Vext) (x : E) (u : E) = _
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq]
    dsimp only [Vext]
    abel
  have hVx_eq : Vext (x : E) = V x := Metric.sphereZeroHomogExt_coe_sphere V x
  rw [centroaffineConormalConn_def, SetLike.val_smul, hev.fderiv_eq, hG_deriv, hVx_eq]
  change K.innerSupportFun (x : E) • (ℝ ∙ (x : E))ᗮ.starProjection _ = _
  simp only [map_add, map_smul,
    (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
    smul_zero, zero_add, (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr u.2,
    (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr (hV x)]
  dsimp only [φ₁, φ₂]
  rw [hnx, hVx_eq, hφ₂_deriv, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have hc1 : K.innerSupportFun (x : E) *
      (-1 * ((K.innerSupportFun (x : E)) ^ 2)⁻¹ * ⟪gradient K.innerSupportFun (x : E), V x⟫) =
      -((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), V x⟫) := by
    field_simp [hhx]
  have hc2 : K.innerSupportFun (x : E) *
      (-((K.innerSupportFun (x : E)) ^ 2)⁻¹ * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫) =
      -((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫) := by
    field_simp [hhx]
  have hc3 : K.innerSupportFun (x : E) * (1 * (K.innerSupportFun (x : E))⁻¹) = 1 := by
    field_simp [hhx]
  rw [hc1, hc2, hc3, one_smul]
  dsimp only [Vext]
  simp only [neg_smul]
  abel

private lemma centroaffineConn_eq_of_contDiffOn {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    {V : Metric.sphere (0 : E) 1 → E}
    (hV : ∀ y : Metric.sphere (0 : E) 1, V y ∈ (ℝ ∙ (y : E))ᗮ)
    {x : Metric.sphere (0 : E) 1} (u : (ℝ ∙ (x : E))ᗮ)
    (hV_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt V) (x : E)) :
    K.centroaffineConn x u V =
      (ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
          (fderiv ℝ (Metric.sphereZeroHomogExt V) (x : E) (u : E)) +
        tangentialHessianInv K x
          ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
            (fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (u : E) (V x) +
              K.centroaffineMetric x u ⟨V x, hV x⟩ • gradient K.innerSupportFun (x : E))) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hnx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  let Vext : E → E := Metric.sphereZeroHomogExt V
  let G : E → E := fun z ↦ ‖z‖ • fderiv ℝ (gradient K.innerSupportFun) z (Vext z)
  have hev : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      (tangentialHessian K.innerSupportFun (y : E)
        ((ℝ ∙ (y : E))ᗮ.orthogonalProjectionOnto (V y)) : E)) =ᶠ[𝓝 (x : E)] G := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hz' : z ≠ 0 := hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz'
    let y : Metric.sphere (0 : E) 1 := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne'])⟩
    have hy_ne : (y : E) ≠ 0 := sphere_val_ne_zero y
    have hz_eq : z = ‖z‖ • (y : E) := by
      dsimp only [y]; rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz']
    change (tangentialHessian K.innerSupportFun (y : E)
      ((ℝ ∙ (y : E))ᗮ.orthogonalProjectionOnto (V y)) : E) = G z
    rw [orthogonalProjectionOnto_coe_subtype ⟨V y, hV y⟩,
      coe_tangentialHessian_eq hh_diff hh_hom hy_ne ⟨V y, hV y⟩]
    dsimp only [G, Vext]
    have hV_z : Metric.sphereZeroHomogExt V z = V y := Metric.sphereZeroHomogExt_of_ne_zero hz'
    rw [hV_z, hz_eq, fderiv_gradient_smul_of_pos hh_diff hh_hom hy_ne hz_pos,
      norm_smul, Real.norm_of_nonneg hz_pos.le, norm_eq_of_mem_sphere y, mul_one,
      smul_apply, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
  have hnorm_diff : DifferentiableAt ℝ (fun z : E ↦ ‖z‖) (x : E) :=
    (contDiffAt_norm (n := 1) ℝ hx_ne).differentiableAt one_ne_zero
  have hhess_diff : DifferentiableAt ℝ (fun z : E ↦ fderiv ℝ (gradient K.innerSupportFun) z)
      (x : E) := fderiv_gradient_differentiableAt_of_contDiffOn hK3 hx_ne
  have hG_deriv : fderiv ℝ G (x : E) (u : E) =
      fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (u : E) (V x) +
        fderiv ℝ (gradient K.innerSupportFun) (x : E) (fderiv ℝ Vext (x : E) (u : E)) := by
    have hd := (hnorm_diff.hasFDerivAt.smul hhess_diff.hasFDerivAt).clm_apply hV_diff.hasFDerivAt
    change fderiv ℝ (fun y : E ↦
      (((fun z : E ↦ ‖z‖) • fun z : E ↦ fderiv ℝ (gradient K.innerSupportFun) z) y)
        (Metric.sphereZeroHomogExt V y)) (x : E) (u : E) = _
    rw [hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply,
      fderiv_norm_apply_eq_zero_of_orth, zero_smul, add_zero, hnx, one_smul, Vext,
      Metric.sphereZeroHomogExt_coe_sphere]
    change (‖(x : E)‖ • fderiv ℝ (gradient K.innerSupportFun) (x : E))
        (fderiv ℝ Vext (x : E) (u : E)) + _ = _
    rw [smul_apply, hnx, one_smul, add_comm]
  have hdecomp : fderiv ℝ Vext (x : E) (u : E) =
      (((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto (fderiv ℝ Vext (x : E) (u : E)) : (ℝ ∙ (x : E))ᗮ) :
        E) +
        ⟪(x : E), fderiv ℝ Vext (x : E) (u : E)⟫ • (x : E) := by
    have hsub : fderiv ℝ Vext (x : E) (u : E) -
        ⟪(x : E), fderiv ℝ Vext (x : E) (u : E)⟫ • (x : E) ∈ (ℝ ∙ (x : E))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hnx, one_pow, mul_one, sub_self]
    have h1 := (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr hsub
    rw [map_sub, map_smul,
      (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff.mpr
        (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
      smul_zero, sub_zero] at h1
    change fderiv ℝ Vext (x : E) (u : E) = (ℝ ∙ (x : E))ᗮ.starProjection _ + _
    rw [h1]; abel
  have hhess_V : fderiv ℝ (gradient K.innerSupportFun) (x : E) (fderiv ℝ Vext (x : E) (u : E)) =
      (tangentialHessian K.innerSupportFun (x : E)
        ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto (fderiv ℝ Vext (x : E) (u : E))) : E) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, fderiv_gradient_self hh_diff hh_hom hx_ne, smul_zero, add_zero,
      coe_tangentialHessian_eq hh_diff hh_hom hx_ne]
  rw [centroaffineConn_def, hev.fderiv_eq, hG_deriv, hhess_V,
    orthogonalProjectionOnto_coe_subtype ⟨V x, hV x⟩, add_assoc, map_add, map_add, map_add,
    orthogonalProjectionOnto_coe_subtype (tangentialHessian K.innerSupportFun (x : E) _),
    map_add, hK.tangentialHessianInv_apply_tangentialHessian,
    add_left_comm, ← map_add (tangentialHessianInv K x),
    ← map_add (ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto]

omit [FiniteDimensional ℝ E] in
private lemma sphereTanExt_mem {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ)
    (y : Metric.sphere (0 : E) 1) : sphereTanExt v y ∈ (ℝ ∙ (y : E))ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  dsimp only [sphereTanExt]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y,
    one_pow, mul_one, sub_self]

omit [FiniteDimensional ℝ E] in
private lemma sphereTanExt_self {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ) :
    sphereTanExt v x = (v : E) := by
  dsimp only [sphereTanExt]
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2, zero_smul, sub_zero]

private lemma differentiableAt_sphereZeroHomogExt_sphereTanExt
    {x : Metric.sphere (0 : E) 1} (v : (ℝ ∙ (x : E))ᗮ) :
    DifferentiableAt ℝ (Metric.sphereZeroHomogExt (sphereTanExt v)) (x : E) := by
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hev : Metric.sphereZeroHomogExt (sphereTanExt v) =ᶠ[𝓝 (x : E)]
      fun z : E ↦ (v : E) - ((‖z‖ ^ 2)⁻¹ * ⟪(v : E), z⟫) • z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hz' : z ≠ 0 := hz
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz']
    dsimp only [sphereTanExt]
    rw [real_inner_smul_right, smul_smul]
    congr 2; field_simp [norm_ne_zero_iff.mpr hz']
  rw [hev.differentiableAt_iff]
  have hnsq : DifferentiableAt ℝ (fun z : E ↦ ‖z‖ ^ 2) (x : E) :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero (x : E)
  exact (differentiableAt_const (v : E)).sub
    (((hnsq.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne))).mul
      ((InnerProductSpace.toDual ℝ E (v : E)).differentiableAt)).smul differentiableAt_id)

private lemma starProjection_fderiv_sphereTanExt_eq_zero
    {x : Metric.sphere (0 : E) 1} (u v : (ℝ ∙ (x : E))ᗮ) :
    (ℝ ∙ (x : E))ᗮ.starProjection
      (fderiv ℝ (Metric.sphereZeroHomogExt (sphereTanExt v)) (x : E) (u : E)) = 0 := by
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hev : Metric.sphereZeroHomogExt (sphereTanExt v) =ᶠ[𝓝 (x : E)]
      fun z : E ↦ (v : E) - ((‖z‖ ^ 2)⁻¹ * ⟪(v : E), z⟫) • z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hz' : z ≠ 0 := hz
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz']
    dsimp only [sphereTanExt]
    rw [real_inner_smul_right, smul_smul]
    congr 2; field_simp [norm_ne_zero_iff.mpr hz']
  have hnsq : DifferentiableAt ℝ (fun z : E ↦ ‖z‖ ^ 2) (x : E) :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero (x : E)
  have hlin : DifferentiableAt ℝ (fun z : E ↦ ⟪(v : E), z⟫) (x : E) :=
    (InnerProductSpace.toDual ℝ E (v : E)).differentiableAt
  have hd := (hasFDerivAt_const (v : E) (x : E)).sub
    (((hnsq.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne))).hasFDerivAt.mul
      hlin.hasFDerivAt).smul (hasFDerivAt_id (x : E)))
  rw [hev.fderiv_eq]
  change (ℝ ∙ (x : E))ᗮ.starProjection
    (fderiv ℝ ((fun _ ↦ (v : E)) - ((fun z ↦ ‖z‖ ^ 2)⁻¹ * fun z ↦ ⟪(v : E), z⟫) • id)
      (x : E) (u : E)) = 0
  rw [hd.fderiv]
  simp only [zero_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    id_eq, Pi.mul_apply, Pi.inv_apply,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2, mul_zero, zero_smul, zero_sub,
    zero_add, neg_apply, map_neg, map_smul,
    (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
    smul_zero, neg_zero]

/-- **Torsion-freeness of the conormal connection $\nabla^\ast$**: for any two differentiable
tangential vector fields $U, V$ on $\mathbb{S}^{d-1}$,
$\nabla^\ast_{U(x)} V(x) - \nabla^\ast_{V(x)} U(x) = [U, V](x)$. -/
theorem centroaffineConormalConn_torsionFree {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) {U V : Metric.sphere (0 : E) 1 → E}
    (hU : ∀ y : Metric.sphere (0 : E) 1, U y ∈ (ℝ ∙ (y : E))ᗮ)
    (hV : ∀ y : Metric.sphere (0 : E) 1, V y ∈ (ℝ ∙ (y : E))ᗮ)
    {x : Metric.sphere (0 : E) 1}
    (hU_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt U) (x : E))
    (hV_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt V) (x : E)) :
    K.centroaffineConormalConn x ⟨U x, hU x⟩ V - K.centroaffineConormalConn x ⟨V x, hV x⟩ U =
      (ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
        (fderiv ℝ (Metric.sphereZeroHomogExt V) (x : E) (U x) -
          fderiv ℝ (Metric.sphereZeroHomogExt U) (x : E) (V x)) := by
  ext1
  rw [Submodule.coe_sub, coe_centroaffineConormalConn_eq hK h0 hV ⟨U x, hU x⟩ hV_diff,
    coe_centroaffineConormalConn_eq hK h0 hU ⟨V x, hV x⟩ hU_diff, map_sub]
  change (ℝ ∙ (x : E))ᗮ.starProjection _ - _ - _ -
      ((ℝ ∙ (x : E))ᗮ.starProjection _ - _ - _) =
    (ℝ ∙ (x : E))ᗮ.starProjection _ - (ℝ ∙ (x : E))ᗮ.starProjection _
  abel

/-- **Extension independence of the difference tensor**: for any differentiable tangential vector
field $V$ on $\mathbb{S}^{d-1}$ with $V(x) = v$,
$Q_x(u, v) = \nabla^\ast_u V(x) - \nabla_u V(x)$. -/
theorem centroaffineDiffTensor_eq_sub_conn {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) {V : Metric.sphere (0 : E) 1 → E}
    (hV : ∀ y : Metric.sphere (0 : E) 1, V y ∈ (ℝ ∙ (y : E))ᗮ)
    {x : Metric.sphere (0 : E) 1} (u v : (ℝ ∙ (x : E))ᗮ) (hVx : V x = (v : E))
    (hV_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt V) (x : E)) :
    K.centroaffineDiffTensor x u v =
      K.centroaffineConormalConn x u V - K.centroaffineConn x u V := by
  ext1
  rw [centroaffineDiffTensor_def, Submodule.coe_sub, Submodule.coe_sub,
    coe_centroaffineConormalConn_eq hK h0 (sphereTanExt_mem v) u
      (differentiableAt_sphereZeroHomogExt_sphereTanExt v),
    coe_centroaffineConormalConn_eq hK h0 hV u hV_diff,
    congrArg Subtype.val (centroaffineConn_eq_of_contDiffOn hK hK3 (sphereTanExt_mem v) u
      (differentiableAt_sphereZeroHomogExt_sphereTanExt v)),
    congrArg Subtype.val (centroaffineConn_eq_of_contDiffOn hK hK3 hV u hV_diff)]
  have hv_ext : (⟨sphereTanExt v x, sphereTanExt_mem v x⟩ : (ℝ ∙ (x : E))ᗮ) = v :=
    Subtype.ext (sphereTanExt_self v)
  have hVx_sub : (⟨V x, hV x⟩ : (ℝ ∙ (x : E))ᗮ) = v := Subtype.ext hVx
  rw [hv_ext, hVx_sub, sphereTanExt_self, hVx]
  simp only [Submodule.coe_add,
    show ∀ w : E, (((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto w : (ℝ ∙ (x : E))ᗮ) : E) =
      (ℝ ∙ (x : E))ᗮ.starProjection w from fun _ ↦ rfl]
  abel

/-- Explicit cubic-form formula for $g_x(Q_x(u, v), w)$ on a $C^3_+$ convex body with
$0 \in \mathrm{int}(K)$. -/
theorem inner_centroaffineDiffTensor_eq {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (u v w : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (K.centroaffineDiffTensor x u v) w =
      -(K.innerSupportFun (x : E))⁻¹ *
        (⟪fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (u : E) (v : E),
            (w : E)⟫ +
          K.centroaffineMetric x u v * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫ +
          K.centroaffineMetric x v w * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫ +
          K.centroaffineMetric x w u * ⟪gradient K.innerSupportFun (x : E), (v : E)⟫) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hhx : K.innerSupportFun (x : E) ≠ 0 :=
    ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
  have hv_ext : (⟨sphereTanExt v x, sphereTanExt_mem v x⟩ : (ℝ ∙ (x : E))ᗮ) = v :=
    Subtype.ext (sphereTanExt_self v)
  have hdiff_eq : (K.centroaffineDiffTensor x u v : E) =
      (-(K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫) • (v : E) -
        ((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (v : E)⟫) • (u : E) -
        (tangentialHessianInv K x
          ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
            (fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (u : E) (v : E) +
              K.centroaffineMetric x u v • gradient K.innerSupportFun (x : E))) : E) := by
    rw [centroaffineDiffTensor_def, Submodule.coe_sub,
      coe_centroaffineConormalConn_eq hK h0 (sphereTanExt_mem v) u
        (differentiableAt_sphereZeroHomogExt_sphereTanExt v),
      congrArg Subtype.val (centroaffineConn_eq_of_contDiffOn hK hK3 (sphereTanExt_mem v) u
        (differentiableAt_sphereZeroHomogExt_sphereTanExt v)),
      hv_ext, sphereTanExt_self]
    simp only [Submodule.coe_add, starProjection_fderiv_sphereTanExt_eq_zero u v, zero_sub,
      zero_add, neg_mul, neg_smul,
      show ∀ z : E, (((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto z : (ℝ ∙ (x : E))ᗮ) : E) =
        (ℝ ∙ (x : E))ᗮ.starProjection z from fun _ ↦ rfl]
  rw [centroaffineMetric_def, inner_tangentialHessian_eq, hdiff_eq]
  simp only [map_sub, map_smul, inner_sub_left, real_inner_smul_left]
  have h1 : ⟪fderiv ℝ (gradient K.innerSupportFun) (x : E) (v : E), (w : E)⟫ =
      K.innerSupportFun (x : E) * K.centroaffineMetric x v w := by
    rw [← inner_tangentialHessian_eq, centroaffineMetric_def, ← mul_assoc, mul_inv_cancel₀ hhx,
      one_mul]
  have h2 : ⟪fderiv ℝ (gradient K.innerSupportFun) (x : E) (u : E), (w : E)⟫ =
      K.innerSupportFun (x : E) * K.centroaffineMetric x w u := by
    rw [← inner_tangentialHessian_eq, tangentialHessian_isSymmetric hh_diff hx_ne u w,
      real_inner_comm, centroaffineMetric_def, ← mul_assoc, mul_inv_cancel₀ hhx, one_mul]
  have h3 : ⟪fderiv ℝ (gradient K.innerSupportFun) (x : E)
      (tangentialHessianInv K x ((ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
        (fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (u : E) (v : E) +
          K.centroaffineMetric x u v • gradient K.innerSupportFun (x : E))) : E),
      (w : E)⟫ =
      ⟪fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (u : E) (v : E) +
        K.centroaffineMetric x u v • gradient K.innerSupportFun (x : E), (w : E)⟫ := by
    rw [← inner_tangentialHessian_eq, hK.tangentialHessian_apply_tangentialHessianInv]
    change ⟪(ℝ ∙ (x : E))ᗮ.starProjection _, (w : E)⟫ = _
    rw [Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr w.2]
  rw [h1, h2, h3, inner_add_left, real_inner_smul_left]
  field_simp [hhx]; ring

private lemma inner_third_fderiv_symm {h : E → ℝ}
    (hh3 : ContDiffOn ℝ 3 h ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) (u v w : E) :
    ⟪fderiv ℝ (fun z ↦ fderiv ℝ (gradient h) z) x u v, w⟫ =
      ⟪fderiv ℝ (fun z ↦ fderiv ℝ (gradient h) z) x v u, w⟫ := by
  have hd3 : ContDiffAt ℝ 3 h x := hh3.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  let e := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv
  have hfd2 : ContDiffAt ℝ 2 (fderiv ℝ h) x := hd3.fderiv_right (by norm_num)
  have hsym := (hfd2.isSymmSndFDerivAt (by simp)).eq u v
  have hev : (fun z ↦ fderiv ℝ (gradient h) z) =ᶠ[𝓝 x]
      fun z ↦ e.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ h) z) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with z hz
    have hzd3 : ContDiffAt ℝ 3 h z := hh3.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)
    exact (e.symm.toContinuousLinearMap.hasFDerivAt.comp z
      ((hzd3.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hthird (a b : E) :
      fderiv ℝ (fun z ↦ fderiv ℝ (gradient h) z) x a b =
        e.symm (fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x a b) := by
    have hc : HasFDerivAt (fun z ↦ e.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ h) z))
        ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E e.symm.toContinuousLinearMap).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x)) x :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E e.symm.toContinuousLinearMap).hasFDerivAt.comp
        x ((hfd2.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    rw [hev.fderiv_eq, hc.fderiv]
    rfl
  rw [hthird u v, hthird v u, congrArg e.symm hsym]

/-- **Left symmetry of the centro-affine cubic form**:
$g_x(Q_x(w_1, u), w_2) = g_x(Q_x(u, w_1), w_2)$ for $C^3_+$ bodies with $0 \in \mathrm{int}(K)$. -/
theorem centroaffineMetric_centroaffineDiffTensor_symm_left {K : ConvexBody E}
    (hK : K.IsC2Plus) (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (w₁ u w₂ : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (K.centroaffineDiffTensor x w₁ u) w₂ =
      K.centroaffineMetric x (K.centroaffineDiffTensor x u w₁) w₂ := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  rw [inner_centroaffineDiffTensor_eq hK hK3 h0 x w₁ u w₂,
    inner_centroaffineDiffTensor_eq hK hK3 h0 x u w₁ w₂,
    inner_third_fderiv_symm hK3 (sphere_val_ne_zero x) (w₁ : E) (u : E) (w₂ : E),
    centroaffineMetric_symm hh_diff x w₁ u, centroaffineMetric_symm hh_diff x u w₂,
    centroaffineMetric_symm hh_diff x w₂ w₁]
  ring

/-- **Right symmetry of the centro-affine cubic form**:
$g_x(Q_x(w_1, u), w_2) = g_x(Q_x(w_1, w_2), u)$ for $C^3_+$ bodies with $0 \in \mathrm{int}(K)$. -/
theorem centroaffineMetric_centroaffineDiffTensor_symm_right {K : ConvexBody E}
    (hK : K.IsC2Plus) (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (w₁ u w₂ : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineMetric x (K.centroaffineDiffTensor x w₁ u) w₂ =
      K.centroaffineMetric x (K.centroaffineDiffTensor x w₁ w₂) u := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have h3_vw : ⟪fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (w₁ : E) (u : E),
      (w₂ : E)⟫ =
      ⟪fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (w₁ : E) (w₂ : E),
        (u : E)⟫ := by
    have hdiff_at : DifferentiableAt ℝ (fun z : E ↦ fderiv ℝ (gradient K.innerSupportFun) z)
        (x : E) := fderiv_gradient_differentiableAt_of_contDiffOn hK3 hx_ne
    have hev : (fun z : E ↦ ⟪fderiv ℝ (gradient K.innerSupportFun) z (u : E), (w₂ : E)⟫) =ᶠ[
        𝓝 (x : E)]
        fun z : E ↦ ⟪(u : E), fderiv ℝ (gradient K.innerSupportFun) z (w₂ : E)⟫ := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
      exact inner_fderiv_gradient_symm hh_diff hz (u : E) (w₂ : E)
    have hfd := congrArg (fun L : E →L[ℝ] ℝ ↦ L (w₁ : E)) hev.fderiv_eq
    rw [fderiv_inner_apply (hdiff_at.clm_apply (differentiableAt_const (u : E)))
        (differentiableAt_const (w₂ : E)) (w₁ : E),
      fderiv_inner_apply (differentiableAt_const (u : E))
        (hdiff_at.clm_apply (differentiableAt_const (w₂ : E))) (w₁ : E),
      fderiv_clm_apply hdiff_at (differentiableAt_const (u : E)),
      fderiv_clm_apply hdiff_at (differentiableAt_const (w₂ : E))] at hfd
    simp only [fderiv_const_apply, zero_apply, inner_zero_left,
      inner_zero_right, add_zero, zero_add, add_apply, ContinuousLinearMap.comp_apply,
      map_zero, ContinuousLinearMap.flip_apply] at hfd
    simpa only [real_inner_comm] using hfd
  rw [inner_centroaffineDiffTensor_eq hK hK3 h0 x w₁ u w₂,
    inner_centroaffineDiffTensor_eq hK hK3 h0 x w₁ w₂ u, h3_vw,
    centroaffineMetric_symm hh_diff x u w₂, centroaffineMetric_symm hh_diff x w₂ w₁,
    centroaffineMetric_symm hh_diff x w₁ u]
  ring

/-- Symmetry of the difference tensor $Q_x(u, v) = Q_x(v, u)$ for $C^3_+$ bodies with
$0 \in \mathrm{int}(K)$. -/
theorem centroaffineDiffTensor_symm {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineDiffTensor x u v = K.centroaffineDiffTensor x v u := by
  apply sub_eq_zero.mp
  apply hK.eq_zero_of_forall_centroaffineMetric_eq_zero h0
  intro w
  rw [K.centroaffineMetric_sub_left,
    centroaffineMetric_centroaffineDiffTensor_symm_left hK hK3 h0 x u v w, sub_self]

/-- **Torsion-freeness of the primal connection $\nabla$**: for any two differentiable tangential
vector fields $U, V$ on $\mathbb{S}^{d-1}$ on a $C^3_+$ body with $0 \in \mathrm{int}(K)$,
$\nabla_{U(x)} V(x) - \nabla_{V(x)} U(x) = [U, V](x)$. -/
theorem centroaffineConn_torsionFree {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) {U V : Metric.sphere (0 : E) 1 → E}
    (hU : ∀ y : Metric.sphere (0 : E) 1, U y ∈ (ℝ ∙ (y : E))ᗮ)
    (hV : ∀ y : Metric.sphere (0 : E) 1, V y ∈ (ℝ ∙ (y : E))ᗮ)
    {x : Metric.sphere (0 : E) 1}
    (hU_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt U) (x : E))
    (hV_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt V) (x : E)) :
    K.centroaffineConn x ⟨U x, hU x⟩ V - K.centroaffineConn x ⟨V x, hV x⟩ U =
      (ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
        (fderiv ℝ (Metric.sphereZeroHomogExt V) (x : E) (U x) -
          fderiv ℝ (Metric.sphereZeroHomogExt U) (x : E) (V x)) := by
  let u : (ℝ ∙ (x : E))ᗮ := ⟨U x, hU x⟩
  let v : (ℝ ∙ (x : E))ᗮ := ⟨V x, hV x⟩
  have hQ1 := centroaffineDiffTensor_eq_sub_conn hK hK3 h0 hV u v rfl hV_diff
  have hQ2 := centroaffineDiffTensor_eq_sub_conn hK hK3 h0 hU v u rfl hU_diff
  have hsym := centroaffineDiffTensor_symm hK hK3 h0 x u v
  rw [← centroaffineConormalConn_torsionFree hK h0 hU hV hU_diff hV_diff]
  change K.centroaffineConn x u V - K.centroaffineConn x v U =
    K.centroaffineConormalConn x u V - K.centroaffineConormalConn x v U
  rw [hQ1, hQ2] at hsym
  apply sub_eq_zero.mp
  have hsub : (K.centroaffineConormalConn x u V - K.centroaffineConn x u V) -
      (K.centroaffineConormalConn x v U - K.centroaffineConn x v U) = 0 := sub_eq_zero.mpr hsym
  calc K.centroaffineConn x u V - K.centroaffineConn x v U -
        (K.centroaffineConormalConn x u V - K.centroaffineConormalConn x v U)
      = -((K.centroaffineConormalConn x u V - K.centroaffineConn x u V) -
          (K.centroaffineConormalConn x v U - K.centroaffineConn x v U)) := by abel
    _ = -0 := congrArg Neg.neg hsub
    _ = 0 := neg_zero

end Connections

end ConvexBody

end

