module

public import PaperLib.Geometry.Convex.CentroaffineSupport.SupportCentroaffine

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Centro-Affine Support Geometry: Hessians, Primal and Conormal Laplacians

This module develops the second-order centro-affine differential operators of smooth strictly
convex bodies ($C^2_+$ / $C^3_+$) containing the origin in their interior on a finite-dimensional
real inner product space $(E, \langle \cdot, \cdot \rangle)$:

- **Primal and conormal centro-affine Hessians**: `ConvexBody.centroaffineHessian`
  ($\mathrm{Hess}_g f(x)(u, v) = D_u\langle \bar{\nabla} f, \tilde{v} \rangle(x) -
  \langle \bar{\nabla} f(x), \nabla_u \tilde{v}(x) \rangle$) and
  `ConvexBody.centroaffineConormalHessian`
  ($\mathrm{Hess}^\ast_g f(x)(u, v) = D_u\langle \bar{\nabla} f, \tilde{v} \rangle(x) -
  \langle \bar{\nabla} f(x), \nabla^\ast_u \tilde{v}(x) \rangle$) on $u, v \in (\mathbb{R} x)^\perp$
  via the canonical tangential extension $\tilde{v}(y) = v - \langle v, y \rangle y$.
- **Conormal and primal centro-affine Laplacians**: `ConvexBody.centroaffineConormalLaplacian`
  ($\Delta^\ast_g f(x) = \mathrm{tr}_{g_x} \mathrm{Hess}_g f(x)$) and
  `ConvexBody.centroaffinePrimalLaplacian`
  ($\Delta_g f(x) = \mathrm{tr}_{g_x} \mathrm{Hess}^\ast_g f(x)$).
- **Conormal Hessian support-product identity**:
  `ConvexBody.centroaffineConormalHessian_add_metric_mul`,
  proving $\mathrm{Hess}^\ast_g f(x)(u, v) + g_x(u, v) f(x) = h_K(x)^{-1} \langle A[h_K \tilde{f}]_x
  u, v \rangle$.
- **Trace of the difference tensor and Laplacian comparison**:
  `ConvexBody.trace_centroaffineDiffTensor`, proving
  $\mathrm{tr}(u \mapsto Q_x(u, w)) = -\langle \bar{\nabla} \log(h_K^{\dim E + 1} /
  \mathcal{K}_K)(x), w \rangle$ via Jacobi's derivative formula for the determinant of the
  tangential Hessian, and `ConvexBody.centroaffinePrimalLaplacian_sub_conormalLaplacian`, proving
  $\Delta_g f(x) - \Delta^\ast_g f(x) = \langle \bar{\nabla} \log(h_K^{\dim E + 1} /
  \mathcal{K}_K)(x), \nabla^g f(x) \rangle$.

## Main declarations

- `ConvexBody.centroaffineHessian`, `ConvexBody.centroaffineConormalHessian`,
  `ConvexBody.centroaffineConormalLaplacian`, `ConvexBody.centroaffinePrimalLaplacian`,
  `ConvexBody.centroaffineDiffTensorLeft`.
- `ConvexBody.centroaffineConormalHessian_add_metric_mul`.
- `ConvexBody.trace_centroaffineDiffTensor`,
  `ConvexBody.centroaffinePrimalLaplacian_sub_conormalLaplacian`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti Topology
open scoped BigOperators ContDiff Gradient Manifold Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Private calculus, trace, and tangential-extension helpers -/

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

private lemma fderiv_norm_apply_eq_zero_of_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : Metric.sphere (0 : E) 1} {u : (ℝ ∙ (x : E))ᗮ} :
    fderiv ℝ (fun z : E ↦ ‖z‖) (x : E) (u : E) = 0 := by
  have hpos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr (sphere_val_ne_zero x)
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt (x : E)
    (hasStrictFDerivAt_norm_sq (x : E)).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ (x : E) at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  rw [hcomp.fderiv]
  simp [Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2]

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

private lemma starProjection_fderiv_sphereTanExt_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : Metric.sphere (0 : E) 1} (u v : (ℝ ∙ (x : E))ᗮ) :
    (ℝ ∙ (x : E))ᗮ.starProjection
      (fderiv ℝ (Metric.sphereZeroHomogExt (sphereTanExt v)) (x : E) (u : E)) = 0 := by
  rw [(hasFDerivAt_sphereZeroHomogExt_sphereTanExt v).fderiv]
  simp only [zero_apply, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2, mul_zero, zero_smul,
    zero_sub, zero_add, map_neg, map_smul,
    (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
    smul_zero, neg_zero]

private lemma trace_eq_sum_orthonormalBasis {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (T : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W T = ∑ i : ι, ⟪T (b i), b i⟫ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis]
  change (b.repr (T (b i))) i = ⟪T (b i), b i⟫
  rw [b.repr_apply_apply, real_inner_comm]

private lemma sum_inner_orthonormalBasis {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (u v : W) :
    ∑ i : ι, ⟪u, b i⟫ * ⟪v, b i⟫ = ⟪u, v⟫ := by
  have h : ∑ i : ι, ⟪⟪b i, u⟫ • b i, v⟫ = ⟪u, v⟫ := by rw [← sum_inner, b.sum_repr']
  simp only [real_inner_smul_left] at h
  simpa only [real_inner_comm] using h

private lemma finrank_orthogonal_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : Metric.sphere (0 : E) 1) :
    Module.finrank ℝ (ℝ ∙ (x : E))ᗮ = Module.finrank ℝ E - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : E))
  rw [finrank_span_singleton (sphere_val_ne_zero x)] at hsum; omega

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

private lemma gradient_sphereZeroHomogExt_smul_of_pos_of_diff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Metric.sphere (0 : E) 1 → ℝ} {x : Metric.sphere (0 : E) 1} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℝ (Metric.sphereZeroHomogExt f) (x : E)) :
    gradient (Metric.sphereZeroHomogExt f) (r • (x : E)) = r⁻¹ • Metric.sphereGrad f x := by
  have hpos : 0 < Module.finrank ℝ E :=
    Module.finrank_pos_iff.mpr ⟨⟨(x : E), 0, sphere_val_ne_zero x⟩⟩
  let d := Module.finrank ℝ E - 1
  let _ : Fact (Module.finrank ℝ E = d + 1) := ⟨(Nat.sub_add_cancel hpos).symm⟩
  exact Metric.gradient_sphereZeroHomogExt_smul_of_pos (n := d) hr
    (Metric.mdifferentiableAt_sphere_iff_differentiableAt_sphereZeroHomogExt.mpr hf)

/-! ### Section 1: Primal and conormal centro-affine Hessians and Laplacians -/

section HessiansAndLaplacians

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **primal centro-affine Hessian**
$\mathrm{Hess}_g f(x)(u, v) = D_u\langle \bar{\nabla} f, \tilde{v} \rangle(x) -
\langle \bar{\nabla} f(x), \nabla_u \tilde{v}(x) \rangle$ on $u, v \in (\mathbb{R} x)^\perp$,
defined via the canonical tangential extension $\tilde{v}(y) = v - \langle v, y \rangle y$. -/
def centroaffineHessian (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) (u v : (ℝ ∙ (x : E))ᗮ) : ℝ :=
  fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      ⟪Metric.sphereGrad f y, (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)⟫)) (x : E) (u : E) -
    ⟪Metric.sphereGrad f x,
      (K.centroaffineConn x u
        (fun y : Metric.sphere (0 : E) 1 ↦ (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)) : E)⟫

/-- Definitional unfolding of `ConvexBody.centroaffineHessian`. -/
theorem centroaffineHessian_def (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineHessian f x u v =
      fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
          ⟪Metric.sphereGrad f y, (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)⟫)) (x : E) (u : E) -
        ⟪Metric.sphereGrad f x,
          (K.centroaffineConn x u
            (fun y : Metric.sphere (0 : E) 1 ↦ (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)) : E)⟫ :=
  (rfl)

/-- The **conormal centro-affine Hessian**
$\mathrm{Hess}^\ast_g f(x)(u, v) = D_u\langle \bar{\nabla} f, \tilde{v} \rangle(x) -
\langle \bar{\nabla} f(x), \nabla^\ast_u \tilde{v}(x) \rangle$ on $u, v \in (\mathbb{R} x)^\perp$,
defined via the canonical tangential extension $\tilde{v}(y) = v - \langle v, y \rangle y$. -/
def centroaffineConormalHessian (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) (u v : (ℝ ∙ (x : E))ᗮ) : ℝ :=
  fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      ⟪Metric.sphereGrad f y, (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)⟫)) (x : E) (u : E) -
    ⟪Metric.sphereGrad f x,
      (K.centroaffineConormalConn x u
        (fun y : Metric.sphere (0 : E) 1 ↦ (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)) : E)⟫

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `ConvexBody.centroaffineConormalHessian`. -/
theorem centroaffineConormalHessian_def (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineConormalHessian f x u v =
      fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
          ⟪Metric.sphereGrad f y, (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)⟫)) (x : E) (u : E) -
        ⟪Metric.sphereGrad f x,
          (K.centroaffineConormalConn x u
            (fun y : Metric.sphere (0 : E) 1 ↦ (v : E) - ⟪(v : E), (y : E)⟫ • (y : E)) : E)⟫ :=
  (rfl)

private def metricTrace (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (B : (ℝ ∙ (x : E))ᗮ → (ℝ ∙ (x : E))ᗮ → ℝ) : ℝ :=
  let b := stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ
  K.innerSupportFun (x : E) *
    ∑ i, ∑ j, B (b i) (b j) * ⟪tangentialHessianInv K x (b j), b i⟫

private lemma metricTrace_sub (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (B₁ B₂ : (ℝ ∙ (x : E))ᗮ → (ℝ ∙ (x : E))ᗮ → ℝ) :
    metricTrace K x (fun u v ↦ B₁ u v - B₂ u v) = metricTrace K x B₁ - metricTrace K x B₂ := by
  simp only [metricTrace, sub_mul, Finset.sum_sub_distrib, mul_sub]

private lemma metricTrace_const_mul (K : ConvexBody E) (x : Metric.sphere (0 : E) 1) (c : ℝ)
    (B : (ℝ ∙ (x : E))ᗮ → (ℝ ∙ (x : E))ᗮ → ℝ) :
    metricTrace K x (fun u v ↦ c * B u v) = c * metricTrace K x B := by
  simp only [metricTrace, mul_assoc, ← Finset.mul_sum]; ring

private lemma metricTrace_centroaffineMetric_linearMap {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (T : (ℝ ∙ (x : E))ᗮ →ₗ[ℝ] (ℝ ∙ (x : E))ᗮ) :
    metricTrace K x (fun u v ↦ K.centroaffineMetric x (T u) v) =
      LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ T := by
  have hhx : K.innerSupportFun (x : E) ≠ 0 :=
    ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
  let b := stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ
  rw [trace_eq_sum_orthonormalBasis b T]; dsimp only [metricTrace]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum_j :
      ∑ j, K.centroaffineMetric x (T (b i)) (b j) * ⟪tangentialHessianInv K x (b j), b i⟫ =
        (K.innerSupportFun (x : E))⁻¹ *
          ∑ j, ⟪tangentialHessian K.innerSupportFun (x : E) (T (b i)), b j⟫ *
            ⟪tangentialHessianInv K x (b i), b j⟫ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [centroaffineMetric_def, hK.tangentialHessianInv_isSymmetric x,
      real_inner_comm (b j) ((tangentialHessianInv K x) (b i))]; ring
  rw [hsum_j, ← mul_assoc, mul_inv_cancel₀ hhx, one_mul,
    sum_inner_orthonormalBasis b, ← hK.tangentialHessianInv_isSymmetric x,
    hK.tangentialHessianInv_apply_tangentialHessian]

private lemma metricTrace_centroaffineMetric_self {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1) :
    metricTrace K x (K.centroaffineMetric x) = (Module.finrank ℝ E : ℝ) - 1 := by
  have h := metricTrace_centroaffineMetric_linearMap hK h0 x LinearMap.id
  rw [LinearMap.trace_id, finrank_orthogonal_sphere x] at h
  have hpos : 1 ≤ Module.finrank ℝ E :=
    Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr ⟨⟨(x : E), 0, sphere_val_ne_zero x⟩⟩)
  change K.metricTrace x (K.centroaffineMetric x) = _ at h
  rw [h, Nat.cast_sub hpos, Nat.cast_one]

/-- The **conormal centro-affine Laplacian** $\Delta^\ast_g f(x) = \mathrm{tr}_{g_x}
\mathrm{Hess}_g f(x)$ of $f \colon \mathbb{S}^{d-1} \to \mathbb{R}$ at $x \in \mathbb{S}^{d-1}$. -/
def centroaffineConormalLaplacian (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) : ℝ :=
  metricTrace K x (K.centroaffineHessian f x)

/-- Definitional unfolding of `ConvexBody.centroaffineConormalLaplacian`. -/
theorem centroaffineConormalLaplacian_def (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) :
    K.centroaffineConormalLaplacian f x =
      let b := stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ
      K.innerSupportFun (x : E) *
        ∑ i, ∑ j, K.centroaffineHessian f x (b i) (b j) * ⟪tangentialHessianInv K x (b j), b i⟫ :=
  (rfl)

/-- The **primal centro-affine Laplacian**
$\Delta_g f(x) = \mathrm{tr}_{g_x} \mathrm{Hess}^\ast_g f(x)$ of
$f \colon \mathbb{S}^{d-1} \to \mathbb{R}$ at $x \in \mathbb{S}^{d-1}$. -/
def centroaffinePrimalLaplacian (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) : ℝ :=
  metricTrace K x (K.centroaffineConormalHessian f x)

/-- Definitional unfolding of `ConvexBody.centroaffinePrimalLaplacian`. -/
theorem centroaffinePrimalLaplacian_def (K : ConvexBody E) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) :
    K.centroaffinePrimalLaplacian f x =
      let b := stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ
      K.innerSupportFun (x : E) *
        ∑ i, ∑ j, K.centroaffineConormalHessian f x (b i) (b j) *
          ⟪tangentialHessianInv K x (b j), b i⟫ :=
  (rfl)

/-- The left-argument linear endomorphism $u \mapsto Q_x(u, w)$ on $(\mathbb{R} x)^\perp$ induced
by the centro-affine difference tensor at $w \in (\mathbb{R} x)^\perp$. -/
def centroaffineDiffTensorLeft (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (w : (ℝ ∙ (x : E))ᗮ) : (ℝ ∙ (x : E))ᗮ →ₗ[ℝ] (ℝ ∙ (x : E))ᗮ where
  toFun u := K.centroaffineDiffTensor x u w
  map_add' u₁ u₂ := by
    ext1
    simp only [centroaffineDiffTensor_def, centroaffineConormalConn_def, centroaffineConn_def,
      Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul]
    simp only [map_add, Submodule.coe_add, K.centroaffineMetric_add_left, add_smul, smul_add]
    abel
  map_smul' c u := by
    ext1
    simp only [centroaffineDiffTensor_def, centroaffineConormalConn_def, centroaffineConn_def,
      SetLike.val_smul, Submodule.coe_sub, RingHom.id_apply]
    simp only [map_smul, SetLike.val_smul, K.centroaffineMetric_smul_left, smul_sub]
    rw [mul_smul c (K.centroaffineMetric x u _), ← smul_add, map_smul, map_smul,
      SetLike.val_smul, smul_comm (K.innerSupportFun (x : E)) c]

/-- Definitional unfolding of `ConvexBody.centroaffineDiffTensorLeft`. -/
theorem centroaffineDiffTensorLeft_def (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (w : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineDiffTensorLeft x w =
      { toFun := fun u ↦ K.centroaffineDiffTensor x u w
        map_add' := fun u₁ u₂ ↦ by
          change K.centroaffineDiffTensorLeft x w (u₁ + u₂) =
            K.centroaffineDiffTensorLeft x w u₁ + K.centroaffineDiffTensorLeft x w u₂
          exact map_add _ u₁ u₂
        map_smul' := fun c u ↦ by
          change K.centroaffineDiffTensorLeft x w (c • u) =
            (RingHom.id ℝ) c • K.centroaffineDiffTensorLeft x w u
          exact map_smul _ c u } :=
  (rfl)

@[simp, grind =]
theorem centroaffineDiffTensorLeft_apply (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (w u : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineDiffTensorLeft x w u = K.centroaffineDiffTensor x u w := (rfl)

end HessiansAndLaplacians

/-! ### Section 2: Conormal Hessian support-product identity -/

section ConormalHessianProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma coe_centroaffineConormalConn_sphereTanExt {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (u v : (ℝ ∙ (x : E))ᗮ) :
    (K.centroaffineConormalConn x u (sphereTanExt v) : E) =
      -((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫) •
          (v : E) -
        ((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (v : E)⟫) •
          (u : E) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hnx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hhx : K.innerSupportFun (x : E) ≠ 0 :=
    ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
  let φ₁ : E → ℝ := fun z ↦
    -‖z‖ * ((K.innerSupportFun z) ^ 2)⁻¹ *
      ⟪gradient K.innerSupportFun z, Metric.sphereZeroHomogExt (sphereTanExt v) z⟫
  let φ₂ : E → ℝ := fun z ↦ ‖z‖ * (K.innerSupportFun z)⁻¹
  let G : E → E := fun z ↦ φ₁ z • z + φ₂ z • Metric.sphereZeroHomogExt (sphereTanExt v) z
  have hev_G : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      fderiv ℝ (fun z : E ↦ (K.innerSupportFun z)⁻¹ • z) (y : E) (sphereTanExt v y)) =ᶠ[
      𝓝 (x : E)] G := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hz' : z ≠ 0 := hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz'
    let y : Metric.sphere (0 : E) 1 := radialUnit hz'
    have hy_ne : (y : E) ≠ 0 := sphere_val_ne_zero y
    have hhy : K.innerSupportFun (y : E) ≠ 0 :=
      ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 y).ne'
    have hz_eq : z = ‖z‖ • (y : E) := (norm_smul_radialUnit hz').symm
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz']
    have hinv_d : HasFDerivAt (fun w : E ↦ (K.innerSupportFun w)⁻¹ • w)
        (-((K.innerSupportFun (y : E)) ^ 2)⁻¹ •
            (innerSL ℝ (gradient K.innerSupportFun (y : E))).smulRight (y : E) +
          (K.innerSupportFun (y : E))⁻¹ • ContinuousLinearMap.id ℝ E) (y : E) := by
      have hi : HasFDerivAt (fun w : E ↦ (K.innerSupportFun w)⁻¹)
          (-((K.innerSupportFun (y : E)) ^ 2)⁻¹ •
            innerSL ℝ (gradient K.innerSupportFun (y : E))) (y : E) :=
        ((hasDerivAt_inv hhy).comp_hasFDerivAt (y : E)
          (hasFDerivAt_eq_innerSL_gradient hh_diff hy_ne)).congr_fderiv (by
            ext w; simp [neg_smul])
      exact (hi.smul (hasFDerivAt_id (y : E))).congr_fderiv (by
        ext w; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, smul_smul]; abel)
    change fderiv ℝ (fun w : E ↦ (K.innerSupportFun w)⁻¹ • w) (y : E) (sphereTanExt v y) = G z
    rw [hinv_d.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_smul]
    have hVy : sphereTanExt v y = Metric.sphereZeroHomogExt (sphereTanExt v) z :=
      (Metric.sphereZeroHomogExt_of_ne_zero hz').symm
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
  have hnorm_at : DifferentiableAt ℝ (fun z : E ↦ ‖z‖) (x : E) :=
    (contDiffAt_norm (n := 1) ℝ hx_ne).differentiableAt one_ne_zero
  have hh_at : DifferentiableAt ℝ K.innerSupportFun (x : E) :=
    differentiableAt_of_contDiffOn (by omega : 1 ≤ 2) hh_diff hx_ne
  have hg_at : DifferentiableAt ℝ (gradient K.innerSupportFun) (x : E) :=
    gradient_differentiableAt_of_contDiffOn hh_diff hx_ne
  have htan_diff := differentiableAt_sphereZeroHomogExt_sphereTanExt v
  have hφ₁_diff : DifferentiableAt ℝ φ₁ (x : E) :=
    ((hnorm_at.neg.mul ((hh_at.pow 2).inv (pow_ne_zero 2 hhx))).mul
      (hg_at.inner ℝ htan_diff))
  have hφ₂_diff : DifferentiableAt ℝ φ₂ (x : E) := hnorm_at.mul (hh_at.inv hhx)
  have hφ₂_deriv : fderiv ℝ φ₂ (x : E) (u : E) =
      -((K.innerSupportFun (x : E)) ^ 2)⁻¹ * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫ := by
    have hd := hnorm_at.hasFDerivAt.mul
      ((hasDerivAt_inv hhx).comp_hasFDerivAt (x : E) hh_at.hasFDerivAt)
    change fderiv ℝ ((fun z ↦ ‖z‖) * ((fun y ↦ y⁻¹) ∘ K.innerSupportFun)) (x : E) (u : E) = _
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, fderiv_norm_apply_eq_zero_of_orth, hnx, one_smul,
      smul_eq_mul, Function.comp_apply,
      (hasFDerivAt_eq_innerSL_gradient hh_diff hx_ne).fderiv, innerSL_apply_apply]
    ring
  have hG_deriv : fderiv ℝ G (x : E) (u : E) =
      (fderiv ℝ φ₁ (x : E) (u : E)) • (x : E) + φ₁ (x : E) • (u : E) +
        (fderiv ℝ φ₂ (x : E) (u : E)) • Metric.sphereZeroHomogExt (sphereTanExt v) (x : E) +
        φ₂ (x : E) • fderiv ℝ (Metric.sphereZeroHomogExt (sphereTanExt v)) (x : E) (u : E) := by
    have hd := (hφ₁_diff.hasFDerivAt.smul (hasFDerivAt_id (x : E))).add
      (hφ₂_diff.hasFDerivAt.smul htan_diff.hasFDerivAt)
    change fderiv ℝ (φ₁ • id + φ₂ • Metric.sphereZeroHomogExt (sphereTanExt v))
      (x : E) (u : E) = _
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq]
    abel
  have htan_x : Metric.sphereZeroHomogExt (sphereTanExt v) (x : E) = (v : E) := by
    rw [Metric.sphereZeroHomogExt_coe_sphere, sphereTanExt_self]
  rw [centroaffineConormalConn_def, SetLike.val_smul, hev_G.fderiv_eq, hG_deriv, htan_x]
  change K.innerSupportFun (x : E) • (ℝ ∙ (x : E))ᗮ.starProjection _ = _
  simp only [map_add, map_smul,
    (ℝ ∙ (x : E))ᗮ.starProjection_apply_eq_zero_iff.mpr
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self (x : E))),
    smul_zero, zero_add, (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr u.2,
    (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr v.2,
    starProjection_fderiv_sphereTanExt_eq_zero u v]
  dsimp only [φ₁, φ₂]
  rw [hnx, htan_x, hφ₂_deriv, smul_add, smul_add, smul_smul, smul_smul]
  have hc1 : K.innerSupportFun (x : E) *
      (-1 * ((K.innerSupportFun (x : E)) ^ 2)⁻¹ *
        ⟪gradient K.innerSupportFun (x : E), (v : E)⟫) =
      -((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (v : E)⟫) := by
    field_simp [hhx]
  have hc2 : K.innerSupportFun (x : E) *
      (-((K.innerSupportFun (x : E)) ^ 2)⁻¹ *
        ⟪gradient K.innerSupportFun (x : E), (u : E)⟫) =
      -((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (u : E)⟫) := by
    field_simp [hhx]
  rw [hc1, hc2]; simp only [neg_smul, smul_zero]; abel

/-- **Conormal Hessian support-product identity**: for $K$ of class $C^2_+$ with
$0 \in \mathrm{int}(K)$, $f \colon \mathbb{S}^{d-1} \to \mathbb{R}$ with $C^2$ zero-homogeneous
extension, and $u, v \in (\mathbb{R} x)^\perp$,
$$\mathrm{Hess}^\ast_g f(x)(u, v) + g_x(u, v) f(x) =
  h_K(x)^{-1} \langle A[h_K \tilde{f}]_x u, v \rangle.$$ -/
theorem centroaffineConormalHessian_add_metric_mul {K : ConvexBody E} (hK : K.IsC2Plus)
    (h0 : (0 : E) ∈ interior (K : Set E)) {f : Metric.sphere (0 : E) 1 → ℝ}
    (hf : ContDiffOn ℝ 2 (Metric.sphereZeroHomogExt f) ({0}ᶜ : Set E))
    (x : Metric.sphere (0 : E) 1) (u v : (ℝ ∙ (x : E))ᗮ) :
    K.centroaffineConormalHessian f x u v + K.centroaffineMetric x u v * f x =
      (K.innerSupportFun (x : E))⁻¹ *
        ⟪tangentialHessian (fun z ↦ K.innerSupportFun z * Metric.sphereZeroHomogExt f z)
          (x : E) u, v⟫ := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hnx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hhx : K.innerSupportFun (x : E) ≠ 0 :=
    ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
  let fext : E → ℝ := Metric.sphereZeroHomogExt f
  have hf_at : DifferentiableAt ℝ fext (x : E) :=
    differentiableAt_of_contDiffOn (by omega : 1 ≤ 2) hf hx_ne
  have hgrad_f_at : DifferentiableAt ℝ (gradient fext) (x : E) :=
    gradient_differentiableAt_of_contDiffOn hf hx_ne
  have hnorm_at : DifferentiableAt ℝ (fun z : E ↦ ‖z‖) (x : E) :=
    (contDiffAt_norm (n := 1) ℝ hx_ne).differentiableAt one_ne_zero
  have hev1 : Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      ⟪Metric.sphereGrad f y, sphereTanExt v y⟫) =ᶠ[𝓝 (x : E)]
      fun z : E ↦ ⟪‖z‖ • gradient fext z, (v : E)⟫ := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hz' : z ≠ 0 := hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz'
    let y : Metric.sphere (0 : E) 1 := radialUnit hz'
    have hfy_at : DifferentiableAt ℝ fext (y : E) :=
      differentiableAt_of_contDiffOn (by omega : 1 ≤ 2) hf (sphere_val_ne_zero y)
    have hgfz : gradient fext z = ‖z‖⁻¹ • Metric.sphereGrad f y := by
      conv_lhs => rw [← norm_smul_radialUnit hz']
      exact gradient_sphereZeroHomogExt_smul_of_pos_of_diff hz_pos hfy_at
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz', hgfz]; dsimp only [sphereTanExt, y, radialUnit]
    rw [inner_sub_right, real_inner_smul_right, Metric.inner_sphereGrad_self_right, mul_zero,
      sub_zero, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
  have hterm1 : fderiv ℝ (Metric.sphereZeroHomogExt (fun y : Metric.sphere (0 : E) 1 ↦
      ⟪Metric.sphereGrad f y, sphereTanExt v y⟫)) (x : E) (u : E) =
      ⟪fderiv ℝ (gradient fext) (x : E) (u : E), (v : E)⟫ := by
    rw [hev1.fderiv_eq]
    have hd := ((hnorm_at.hasFDerivAt.smul hgrad_f_at.hasFDerivAt).inner ℝ
      (hasFDerivAt_const (v : E) (x : E)))
    have hfn_eq : (fun z : E ↦ ⟪‖z‖ • gradient fext z, (v : E)⟫) =
        fun t : E ↦ ⟪((fun z : E ↦ ‖z‖) • gradient fext) t, (v : E)⟫ := rfl
    rw [hfn_eq, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      add_apply, ContinuousLinearMap.smulRight_apply, zero_apply,
      fderiv_norm_apply_eq_zero_of_orth, zero_smul, zero_add, hnx, one_smul, inner_zero_right,
      add_zero]
  let F : E → ℝ := fun z ↦ K.innerSupportFun z * fext z
  have hF_grad : gradient F =ᶠ[𝓝 (x : E)]
      fun z : E ↦ fext z • gradient K.innerSupportFun z +
        K.innerSupportFun z • gradient fext z := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne] with z hz
    have hd := (hasFDerivAt_eq_innerSL_gradient hh_diff hz).mul
      (hasFDerivAt_eq_innerSL_gradient hf hz)
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    convert hd using 1
    ext w; simp only [InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left,
      add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hh_at : DifferentiableAt ℝ K.innerSupportFun (x : E) :=
    differentiableAt_of_contDiffOn (by omega : 1 ≤ 2) hh_diff hx_ne
  have hg_h_at : DifferentiableAt ℝ (gradient K.innerSupportFun) (x : E) :=
    gradient_differentiableAt_of_contDiffOn hh_diff hx_ne
  have hF_fderiv : fderiv ℝ (gradient F) (x : E) (u : E) =
      ⟪gradient fext (x : E), (u : E)⟫ • gradient K.innerSupportFun (x : E) +
        fext (x : E) • fderiv ℝ (gradient K.innerSupportFun) (x : E) (u : E) +
        ⟪gradient K.innerSupportFun (x : E), (u : E)⟫ • gradient fext (x : E) +
        K.innerSupportFun (x : E) • fderiv ℝ (gradient fext) (x : E) (u : E) := by
    rw [hF_grad.fderiv_eq]
    have hd := (hf_at.hasFDerivAt.smul hg_h_at.hasFDerivAt).add
      (hh_at.hasFDerivAt.smul hgrad_f_at.hasFDerivAt)
    have hfn_eq : (fun z : E ↦ fext z • gradient K.innerSupportFun z +
        K.innerSupportFun z • gradient fext z) =
        fext • gradient K.innerSupportFun + K.innerSupportFun • gradient fext := rfl
    rw [hfn_eq, hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      (hasFDerivAt_eq_innerSL_gradient hh_diff hx_ne).fderiv, innerSL_apply_apply]
    rw [(hasFDerivAt_eq_innerSL_gradient hf hx_ne).fderiv, innerSL_apply_apply]
    abel
  have hF_inner : ⟪tangentialHessian F (x : E) u, v⟫ =
      ⟪gradient fext (x : E), (u : E)⟫ * ⟪gradient K.innerSupportFun (x : E), (v : E)⟫ +
        f x * ⟪tangentialHessian K.innerSupportFun (x : E) u, v⟫ +
        ⟪gradient K.innerSupportFun (x : E), (u : E)⟫ * ⟪gradient fext (x : E), (v : E)⟫ +
        K.innerSupportFun (x : E) * ⟪fderiv ℝ (gradient fext) (x : E) (u : E), (v : E)⟫ := by
    rw [inner_tangentialHessian_eq, hF_fderiv]
    simp only [inner_add_left, real_inner_smul_left]
    rw [← inner_tangentialHessian_eq]
    dsimp only [fext]
    rw [Metric.sphereZeroHomogExt_coe_sphere]
  rw [centroaffineConormalHessian_def, hterm1,
    coe_centroaffineConormalConn_sphereTanExt hK h0 x u v,
    sphereGrad_eq_gradient_sphereZeroHomogExt_of_diff hf_at,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    centroaffineMetric_def, hF_inner]
  field_simp [hhx]; ring

end ConormalHessianProduct

/-! ### Section 3: Trace of the difference tensor and Laplacian comparison -/

section TraceAndLaplacianDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma inner_fderiv_fderiv_gradient_symm {h : E → ℝ}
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
      fderiv ℝ (fun z ↦ fderiv ℝ (gradient h) z) x b a =
        e.symm (fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x b a) := by
    have ha1 : HasFDerivAt (fun z ↦ fderiv ℝ (gradient h) z a)
        ((fderiv ℝ (fun z ↦ fderiv ℝ (gradient h) z) x).flip a) x := by
      have hd := (fderiv_gradient_differentiableAt_of_contDiffOn hh3 hx).hasFDerivAt.clm_apply
        (hasFDerivAt_const a x)
      refine hd.congr_fderiv ?_; ext z; simp
    have ha2 : HasFDerivAt (fun z ↦ e.symm (fderiv ℝ (fderiv ℝ h) z a))
        (e.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x).flip a)) x := by
      have hd1 := ((hfd2.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
        (hasFDerivAt_const a x)
      refine (e.symm.toContinuousLinearMap.hasFDerivAt.comp x hd1).congr_fderiv ?_; ext z; simp
    have hev_a : (fun z ↦ fderiv ℝ (gradient h) z a) =ᶠ[𝓝 x]
        fun z ↦ e.symm (fderiv ℝ (fderiv ℝ h) z a) := by
      filter_upwards [hev] with z hz; exact congrArg (fun T ↦ T a) hz
    exact congrArg (fun T ↦ T b) ((ha1.congr_of_eventuallyEq hev_a.symm).unique ha2)
  rw [hthird v u, hthird u v, congrArg e.symm hsym]

private def tangentialThirdDerivOp (K : ConvexBody E) (x : Metric.sphere (0 : E) 1)
    (w : (ℝ ∙ (x : E))ᗮ) : (ℝ ∙ (x : E))ᗮ →ₗ[ℝ] (ℝ ∙ (x : E))ᗮ where
  toFun u := (ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto
    (fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (w : E) (u : E))
  map_add' u₁ u₂ := by simp only [Submodule.coe_add, map_add]
  map_smul' c u := by simp only [SetLike.val_smul, map_smul, RingHom.id_apply]

private lemma trace_centroaffineDiffTensorLeft_eq {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (w : (ℝ ∙ (x : E))ᗮ) :
    LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ (K.centroaffineDiffTensorLeft x w) =
      -(LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ
          (tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w) +
        ((Module.finrank ℝ E : ℝ) + 1) *
          ((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫)) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hhx : K.innerSupportFun (x : E) ≠ 0 :=
    ((zero_mem_interior_iff_forall_sphere_pos K).mp h0 x).ne'
  let b := stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ
  rw [trace_eq_sum_orthonormalBasis b, trace_eq_sum_orthonormalBasis b]
  have hterm (i : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ)) :
      ⟪K.centroaffineDiffTensor x (b i) w, b i⟫ =
        -(⟪(tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w) (b i), b i⟫ +
          (K.innerSupportFun (x : E))⁻¹ *
            (⟪(b i : E), tangentialHessian K.innerSupportFun (x : E) w⟫ *
              ⟪gradient K.innerSupportFun (x : E), (tangentialHessianInv K x (b i) : E)⟫) +
          (K.innerSupportFun (x : E))⁻¹ *
            (⟪(w : E), (b i : E)⟫ * ⟪gradient K.innerSupportFun (x : E), (b i : E)⟫) +
          (K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫) := by
    have hinv_bi := hK.tangentialHessian_apply_tangentialHessianInv x (b i)
    have hq := inner_centroaffineDiffTensor_eq hK hK3 h0 x (b i) w (tangentialHessianInv K x (b i))
    have hq_lhs : K.centroaffineMetric x (K.centroaffineDiffTensor x (b i) w)
        (tangentialHessianInv K x (b i)) =
        (K.innerSupportFun (x : E))⁻¹ * ⟪K.centroaffineDiffTensor x (b i) w, b i⟫ := by
      rw [centroaffineMetric_def, tangentialHessian_isSymmetric hh_diff hx_ne, hinv_bi]
    rw [hq_lhs] at hq
    have h3_eq :
        ⟪fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (b i : E) (w : E),
          (tangentialHessianInv K x (b i) : E)⟫ =
        ⟪(tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w) (b i), b i⟫ := by
      rw [inner_fderiv_fderiv_gradient_symm hK3 hx_ne (b i : E) (w : E),
        LinearMap.comp_apply, hK.tangentialHessianInv_isSymmetric x, Submodule.coe_inner]
      change ⟪fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (w : E) (b i : E),
          (tangentialHessianInv K x (b i) : E)⟫ =
        ⟪(ℝ ∙ (x : E))ᗮ.starProjection _, (tangentialHessianInv K x (b i) : E)⟫
      rw [Submodule.inner_starProjection_left_eq_right,
        (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr (tangentialHessianInv K x (b i)).2]
    have hm1 : K.centroaffineMetric x (b i) w =
        (K.innerSupportFun (x : E))⁻¹ *
          ⟪(b i : E), tangentialHessian K.innerSupportFun (x : E) w⟫ := by
      rw [centroaffineMetric_def, tangentialHessian_isSymmetric hh_diff hx_ne, Submodule.coe_inner]
    have hm2 : K.centroaffineMetric x w (tangentialHessianInv K x (b i)) =
        (K.innerSupportFun (x : E))⁻¹ * ⟪(w : E), (b i : E)⟫ := by
      rw [centroaffineMetric_def, tangentialHessian_isSymmetric hh_diff hx_ne, hinv_bi,
        Submodule.coe_inner]
    have hm3 : K.centroaffineMetric x (tangentialHessianInv K x (b i)) (b i) =
        (K.innerSupportFun (x : E))⁻¹ := by
      rw [centroaffineMetric_def, hinv_bi, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one]
    rw [h3_eq, hm1, hm2, hm3] at hq
    have hq' : (K.innerSupportFun (x : E))⁻¹ * ⟪K.centroaffineDiffTensor x (b i) w, b i⟫ =
        (K.innerSupportFun (x : E))⁻¹ *
          -(⟪(tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w) (b i), b i⟫ +
            (K.innerSupportFun (x : E))⁻¹ *
              (⟪(b i : E), tangentialHessian K.innerSupportFun (x : E) w⟫ *
                ⟪gradient K.innerSupportFun (x : E), (tangentialHessianInv K x (b i) : E)⟫) +
            (K.innerSupportFun (x : E))⁻¹ *
              (⟪(w : E), (b i : E)⟫ * ⟪gradient K.innerSupportFun (x : E), (b i : E)⟫) +
            (K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫) := by
      linarith
    exact mul_left_cancel₀ (inv_ne_zero hhx) hq'
  simp_rw [centroaffineDiffTensorLeft_apply, hterm, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  let g_orth : (ℝ ∙ (x : E))ᗮ :=
    (ℝ ∙ (x : E))ᗮ.orthogonalProjectionOnto (gradient K.innerSupportFun (x : E))
  have hg_orth_inner (v : (ℝ ∙ (x : E))ᗮ) :
      ⟪gradient K.innerSupportFun (x : E), (v : E)⟫ = ⟪g_orth, v⟫ := by
    change _ = ⟪(ℝ ∙ (x : E))ᗮ.starProjection (gradient K.innerSupportFun (x : E)), (v : E)⟫
    rw [Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr v.2]
  have hsum1 : ∑ i, (K.innerSupportFun (x : E))⁻¹ *
      (⟪(b i : E), tangentialHessian K.innerSupportFun (x : E) w⟫ *
        ⟪gradient K.innerSupportFun (x : E), (tangentialHessianInv K x (b i) : E)⟫) =
      (K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫ := by
    have h1 (i : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ)) :
        ⟪(b i : E), tangentialHessian K.innerSupportFun (x : E) w⟫ *
          ⟪gradient K.innerSupportFun (x : E), (tangentialHessianInv K x (b i) : E)⟫ =
        ⟪tangentialHessian K.innerSupportFun (x : E) w, b i⟫ *
          ⟪tangentialHessianInv K x g_orth, b i⟫ := by
      rw [hg_orth_inner, ← Submodule.coe_inner, real_inner_comm (b i),
        hK.tangentialHessianInv_isSymmetric x]
    simp_rw [h1]
    rw [← Finset.mul_sum, sum_inner_orthonormalBasis b, ← hK.tangentialHessianInv_isSymmetric x,
      hK.tangentialHessianInv_apply_tangentialHessian x w, hg_orth_inner w,
      real_inner_comm g_orth w]
  have hsum2 : ∑ i, (K.innerSupportFun (x : E))⁻¹ *
      (⟪(w : E), (b i : E)⟫ * ⟪gradient K.innerSupportFun (x : E), (b i : E)⟫) =
      (K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫ := by
    rw [← Finset.mul_sum]
    simp_rw [show ∀ i, ⟪(w : E), (b i : E)⟫ *
      ⟪gradient K.innerSupportFun (x : E), (b i : E)⟫ = ⟪w, b i⟫ * ⟪g_orth, b i⟫ from
        fun i ↦ by rw [hg_orth_inner]; rfl]
    rw [sum_inner_orthonormalBasis b, hg_orth_inner w, real_inner_comm g_orth w]
  have hsum3 : ∑ _i : Fin (Module.finrank ℝ (ℝ ∙ (x : E))ᗮ),
      (K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫ =
      ((Module.finrank ℝ E : ℝ) - 1) *
        ((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_orthogonal_sphere x,
      nsmul_eq_mul]
    have hpos : 1 ≤ Module.finrank ℝ E :=
      Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr ⟨⟨(x : E), 0, sphere_val_ne_zero x⟩⟩)
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [hsum1, hsum2, hsum3]; ring

omit [FiniteDimensional ℝ E] in
private lemma differentiableAt_finset_prod {ι : Type*}
    (s : Finset ι) {f : ι → E → ℝ} {z : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    DifferentiableAt ℝ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun w ↦ ∏ i ∈ insert a s, f i w) = fun w ↦ f a w * ∏ i ∈ s, f i w := by
      funext w; rw [Finset.prod_insert ha]
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, f i x)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfn : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; rw [Finset.prod_insert ha]
    rw [hfn]
    refine ((hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha, hne])]; ring

omit [FiniteDimensional ℝ E] in
private lemma differentiableAt_matrix_det {d : ℕ}
    {A : E → Matrix (Fin d) (Fin d) ℝ} {z : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun w ↦ A w i j) z) :
    DifferentiableAt ℝ (fun w ↦ (A w).det) z := by
  have hdet : (fun w ↦ (A w).det) =
      fun w ↦ ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, A w (σ i) i := by
    funext w; rw [Matrix.det_apply]
  rw [hdet, show (fun w ↦ ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, A w (σ i) i) =
      ∑ σ : Equiv.Perm (Fin d), fun w ↦ Equiv.Perm.sign σ • ∏ i : Fin d, A w (σ i) i by
    funext w; simp]
  exact DifferentiableAt.sum fun σ _ ↦
    (differentiableAt_finset_prod Finset.univ fun i _ ↦ hA (σ i) i).const_smul _

private lemma hasDerivAt_matrix_det_at_one {d : ℕ} {C : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {C' : Matrix (Fin d) (Fin d) ℝ} (hC0 : C 0 = 1)
    (hCd : ∀ i j, HasDerivAt (fun t ↦ C t i j) (C' i j) 0) :
    HasDerivAt (fun t ↦ (C t).det) (Matrix.trace C') 0 := by
  have hdet : (fun t ↦ (C t).det) =
      fun t ↦ ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, C t (σ i) i := by
    funext t; rw [Matrix.det_apply]
  rw [hdet]
  have hd := HasDerivAt.sum
    (A := fun (σ : Equiv.Perm (Fin d)) t ↦ Equiv.Perm.sign σ • ∏ i : Fin d, C t (σ i) i)
    fun σ (_ : σ ∈ Finset.univ) ↦
      (hasDerivAt_finset_prod Finset.univ fun i (_ : i ∈ Finset.univ) ↦ hCd (σ i) i).const_smul
        (Equiv.Perm.sign σ)
  rw [show (fun t ↦ ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, C t (σ i) i) =
      ∑ σ : Equiv.Perm (Fin d), fun t ↦ Equiv.Perm.sign σ • ∏ i : Fin d, C t (σ i) i by
    funext t; simp]
  refine hd.congr_deriv ?_
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp [hC0, Matrix.trace]
  · intro σ _ hσ
    suffices h0 : ∀ i : Fin d, (∏ j ∈ Finset.univ.erase i, C 0 (σ j) j) = 0 by simp [h0]
    intro i
    have hex : ∃ j₁ : Fin d, σ j₁ ≠ j₁ := by
      by_contra h; push Not at h; exact hσ (Equiv.ext h)
    obtain ⟨j₁, hj₁⟩ := hex
    let j₂ := σ j₁
    have hj₂ : σ j₂ ≠ j₂ := fun h2 ↦ hj₁ (σ.injective h2)
    have hne12 : j₁ ≠ j₂ := hj₁.symm
    have hex_erase : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
      by_cases hj₁i : j₁ = i
      · exact ⟨j₂, Finset.mem_erase.mpr ⟨fun h ↦ hne12 (hj₁i.trans h.symm), Finset.mem_univ _⟩, hj₂⟩
      · exact ⟨j₁, Finset.mem_erase.mpr ⟨hj₁i, Finset.mem_univ _⟩, hj₁⟩
    obtain ⟨j, hj_mem, hj_ne⟩ := hex_erase
    refine Finset.prod_eq_zero hj_mem ?_
    simp [hC0, hj_ne]
  · intro h1; exact absurd (Finset.mem_univ _) h1

private lemma det_projGram_mul_tangentialHessian {K : ConvexBody E}
    (hh_diff : ContDiffOn ℝ 2 K.innerSupportFun ({0}ᶜ : Set E))
    {x : Metric.sphere (0 : E) 1} {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (ℝ ∙ (x : E))ᗮ)
    {z : E} (hz : z ≠ 0) :
    let y : E := ‖z‖⁻¹ • z
    let eFrame : Fin d → E := fun i ↦ (b i : E) - ⟪(b i : E), y⟫ • y
    (Matrix.of fun i j ↦ ⟪fderiv ℝ (gradient K.innerSupportFun) y (eFrame i), eFrame j⟫).det =
      (Matrix.of fun i j ↦ ⟪eFrame i, eFrame j⟫).det *
        LinearMap.det (tangentialHessian K.innerSupportFun y) := by
  intro y eFrame
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hy_norm : ‖y‖ = 1 := by
    dsimp only [y]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  let Wy := (ℝ ∙ y)ᗮ
  have he_mem (i : Fin d) : eFrame i ∈ Wy := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]; dsimp only [eFrame]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hy_norm,
      one_pow, mul_one, sub_self]
  have hfin_eq : Module.finrank ℝ Wy = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ y)
    rw [finrank_span_singleton hy_ne] at hsum
    have hsum_x := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : E))
    rw [finrank_span_singleton hx_ne] at hsum_x
    have hb_card : Module.finrank ℝ (ℝ ∙ (x : E))ᗮ = d := by
      rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
    linarith
  let by_orth : OrthonormalBasis (Fin d) ℝ Wy :=
    (stdOrthonormalBasis ℝ Wy).reindex (finCongr hfin_eq)
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k i ↦ ⟪(by_orth k : E), eFrame i⟫
  let A_mat : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix by_orth.toBasis by_orth.toBasis (tangentialHessian K.innerSupportFun y)
  have hdecomp (i : Fin d) : eFrame i = ∑ k : Fin d, P k i • (by_orth k : E) := by
    have hsum := congrArg Subtype.val (by_orth.sum_repr' (⟨eFrame i, he_mem i⟩ : Wy))
    simpa only [Submodule.coe_sum, SetLike.val_smul, P, Matrix.of_apply,
      Submodule.coe_inner] using hsum.symm
  have hG_eq : (Matrix.of fun i j ↦ ⟪eFrame i, eFrame j⟫) = Pᵀ * P := by
    ext i j; dsimp only [Matrix.of_apply]; conv_lhs => rw [hdecomp i, hdecomp j]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      ← Submodule.coe_inner, by_orth.inner_eq_ite]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hM_eq : (Matrix.of fun i j ↦
      ⟪fderiv ℝ (gradient K.innerSupportFun) y (eFrame i), eFrame j⟫) = Pᵀ * A_mat * P := by
    ext i j; dsimp only [Matrix.of_apply]; conv_lhs => rw [hdecomp i, hdecomp j]
    simp only [sum_inner, inner_sum, map_sum, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    have hA_entry (k l : Fin d) :
        ⟪fderiv ℝ (gradient K.innerSupportFun) y (by_orth k : E), (by_orth l : E)⟫ = A_mat k l := by
      rw [← inner_tangentialHessian_eq, tangentialHessian_isSymmetric hh_diff hy_ne,
        real_inner_comm]
      simp only [A_mat, LinearMap.toMatrix_apply, by_orth.coe_toBasis]
      symm
      change (by_orth.repr (tangentialHessian K.innerSupportFun y (by_orth l))) k = _
      rw [by_orth.repr_apply_apply, real_inner_comm]
    simp_rw [hA_entry]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hM_eq, hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix]; ring

private lemma hasDerivAt_det_projHessian {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (x : Metric.sphere (0 : E) 1) (w : (ℝ ∙ (x : E))ᗮ)
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (ℝ ∙ (x : E))ᗮ)
    {yOf : E → E} {γ : ℝ → E}
    (hyOf_x : yOf (x : E) = (x : E)) (hγ0 : γ 0 = (x : E))
    (hyγ_d : HasDerivAt (fun t ↦ yOf (γ t)) (w : E) 0)
    (he_d : ∀ i : Fin d,
      HasDerivAt (fun t ↦ (b i : E) - ⟪(b i : E), yOf (γ t)⟫ • yOf (γ t))
        (-⟪(b i : E), (w : E)⟫ • (x : E)) 0) :
    HasDerivAt (fun t ↦
      (Matrix.of fun i j ↦
        ⟪fderiv ℝ (gradient K.innerSupportFun) (yOf (γ t))
          ((b i : E) - ⟪(b i : E), yOf (γ t)⟫ • yOf (γ t)),
          (b j : E) - ⟪(b j : E), yOf (γ t)⟫ • yOf (γ t)⟫).det)
      ((Matrix.of fun i j ↦
        ⟪fderiv ℝ (gradient K.innerSupportFun) (yOf (x : E))
          ((b i : E) - ⟪(b i : E), yOf (x : E)⟫ • yOf (x : E)),
          (b j : E) - ⟪(b j : E), yOf (x : E)⟫ • yOf (x : E)⟫).det *
        LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ
          (tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w)) 0 := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ z (c : ℝ), 0 ≤ c → K.innerSupportFun (c • z) = c * K.innerSupportFun z :=
    fun z _ hc ↦ K.innerSupportFun_smul_of_nonneg z hc
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hyγ0 : yOf (γ 0) = (x : E) := by rw [hγ0, hyOf_x]
  let eFrame : Fin d → E → E := fun i z ↦ (b i : E) - ⟪(b i : E), yOf z⟫ • yOf z
  let MMat : E → Matrix (Fin d) (Fin d) ℝ := fun z ↦
    Matrix.of fun i j ↦ ⟪fderiv ℝ (gradient K.innerSupportFun) (yOf z) (eFrame i z), eFrame j z⟫
  change HasDerivAt (fun t ↦ (MMat (γ t)).det)
    ((MMat (x : E)).det *
      LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ
        (tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w)) 0
  have heFrame_x (i : Fin d) : eFrame i (x : E) = (b i : E) := by
    dsimp only [eFrame]; rw [hyOf_x, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2,
      zero_smul, sub_zero]
  have hMMat_x : MMat (x : E) =
      LinearMap.toMatrix b.toBasis b.toBasis (tangentialHessian K.innerSupportFun (x : E)) := by
    ext i j; dsimp only [MMat, Matrix.of_apply]; rw [hyOf_x, heFrame_x i, heFrame_x j,
      ← inner_tangentialHessian_eq, real_inner_comm, LinearMap.toMatrix_apply, b.coe_toBasis]
    change _ = (b.repr (tangentialHessian K.innerSupportFun (x : E) (b j))) i
    rw [b.repr_apply_apply]
    exact (tangentialHessian_isSymmetric hh_diff hx_ne (b j) (b i)).symm.trans
      (real_inner_comm _ _)
  have hdet_M_x_pos : 0 < (MMat (x : E)).det := by
    rw [hMMat_x, LinearMap.det_toMatrix]; exact hK.det_tangentialHessian_pos x
  let B_mat : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (tangentialThirdDerivOp K x w)
  have hM_entries (i j : Fin d) : HasDerivAt (fun t ↦ MMat (γ t) i j) (B_mat j i) 0 := by
    let F_i : E → E := fun z ↦
      fderiv ℝ (gradient K.innerSupportFun) z ((b i : E) - ⟪(b i : E), z⟫ • z)
    have harg_fd : HasFDerivAt (fun z : E ↦ (b i : E) - ⟪(b i : E), z⟫ • z)
        (0 - (⟪(b i : E), (x : E)⟫ • ContinuousLinearMap.id ℝ E +
          (innerSL ℝ (b i : E)).smulRight (x : E))) (x : E) :=
      (hasFDerivAt_const (b i : E) (x : E)).sub
        ((innerSL ℝ (b i : E)).hasFDerivAt.smul (hasFDerivAt_id (x : E)))
    let L_i : E →L[ℝ] E :=
      ((fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E)).flip (b i : E)) +
        (fderiv ℝ (gradient K.innerSupportFun) (x : E)).comp
          (0 - (⟪(b i : E), (x : E)⟫ • ContinuousLinearMap.id ℝ E +
            (innerSL ℝ (b i : E)).smulRight (x : E)))
    have hFi_fd : HasFDerivAt F_i L_i (x : E) := by
      have hd := (fderiv_gradient_differentiableAt_of_contDiffOn hK3 hx_ne).hasFDerivAt.clm_apply
        harg_fd
      refine hd.congr_fderiv ?_; ext v
      simp only [L_i, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2,
        zero_sub, neg_add_rev, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg,
        map_sub, map_smul, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, coe_innerSL_apply, sub_apply,
        ContinuousLinearMap.flip_apply, zero_smul, map_zero, zero_apply]
      abel
    have hFi_fd0 : HasFDerivAt F_i L_i (yOf (γ 0)) := by rw [hyγ0]; exact hFi_fd
    have hFi_γ : HasDerivAt (fun t ↦ F_i (yOf (γ t)))
        (fderiv ℝ (fun z ↦ fderiv ℝ (gradient K.innerSupportFun) z) (x : E) (w : E) (b i : E))
        0 := by
      refine (hFi_fd0.comp_hasDerivAt (0 : ℝ) hyγ_d).congr_deriv ?_
      simp [L_i, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2,
        fderiv_gradient_self hh_diff hh_hom hx_ne]
    refine (hFi_γ.inner ℝ (he_d j)).congr_deriv ?_
    dsimp only [F_i]
    rw [hγ0, hyOf_x, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b j).2, zero_smul, sub_zero,
      real_inner_smul_right,
      inner_fderiv_gradient_symm hh_diff hx_ne (b i : E) (x : E),
      fderiv_gradient_self hh_diff hh_hom hx_ne, inner_zero_right, mul_zero, zero_add, sub_zero]
    dsimp only [B_mat]
    rw [LinearMap.toMatrix_apply, b.coe_toBasis]
    change _ = (b.repr (tangentialThirdDerivOp K x w (b i))) j
    rw [b.repr_apply_apply, Submodule.coe_inner, real_inner_comm (x := (b j : E))]
    change ⟪(b j : E), _⟫ = ⟪(b j : E), (ℝ ∙ (x : E))ᗮ.starProjection _⟫
    rw [← Submodule.inner_starProjection_left_eq_right,
      (ℝ ∙ (x : E))ᗮ.starProjection_eq_self_iff.mpr (b j).2]
  let invM : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis (tangentialHessianInv K x)
  have hinv_eq : (MMat (x : E))⁻¹ = invM := by
    refine Matrix.inv_eq_right_inv ?_; dsimp only [invM]
    rw [hMMat_x, ← LinearMap.toMatrix_mul]
    have hcomp : tangentialHessian K.innerSupportFun (x : E) * tangentialHessianInv K x =
        LinearMap.id :=
      LinearMap.ext fun v ↦ hK.tangentialHessian_apply_tangentialHessianInv x v
    rw [hcomp, LinearMap.toMatrix_id]
  have hsym_inv : invMᵀ = invM := by
    ext i j
    simp only [Matrix.transpose_apply, invM, LinearMap.toMatrix_apply, b.coe_toBasis]
    change (b.repr _) j = (b.repr _) i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact (hK.tangentialHessianInv_isSymmetric x (b j) (b i)).symm.trans
      (real_inner_comm _ _)
  let C : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ invM * MMat (γ t)
  have hC0 : C 0 = 1 := by
    dsimp only [C]
    rw [hγ0, ← hinv_eq, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_M_x_pos.ne')]
  have hCd (i j : Fin d) : HasDerivAt (fun t ↦ C t i j) ((invM * B_matᵀ) i j) 0 := by
    simp only [C, Matrix.mul_apply, Matrix.transpose_apply]
    have hd := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
      (hM_entries k j).const_mul (invM i k)
    rw [show (fun t ↦ ∑ k : Fin d, invM i k * MMat (γ t) k j) =
        ∑ k : Fin d, fun t ↦ invM i k * MMat (γ t) k j by funext t; simp]
    exact hd
  have hC_det := (hasDerivAt_matrix_det_at_one hC0 hCd).const_mul (MMat (x : E)).det
  have hdet_prod : (fun t ↦ (MMat (x : E)).det * (C t).det) = fun t ↦ (MMat (γ t)).det := by
    funext t; dsimp only [C]
    rw [Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul, ← hinv_eq,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_M_x_pos.ne'), Matrix.det_one, one_mul]
  rw [hdet_prod] at hC_det
  refine hC_det.congr_deriv ?_; congr 1
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hsym_inv,
    Matrix.trace_mul_comm]
  dsimp only [invM, B_mat]
  rw [← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  rfl

private lemma hasDerivAt_log_support_pow_div_gaussCurvature {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (w : (ℝ ∙ (x : E))ᗮ) :
    ⟪Metric.sphereGrad (fun y : Metric.sphere (0 : E) 1 ↦
        Real.log ((K.innerSupportFun (y : E)) ^ (Module.finrank ℝ E + 1) /
          K.gaussCurvature y)) x, (w : E)⟫ =
      LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ
          (tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w) +
        ((Module.finrank ℝ E : ℝ) + 1) *
          ((K.innerSupportFun (x : E))⁻¹ * ⟪gradient K.innerSupportFun (x : E), (w : E)⟫) := by
  have hh_diff := (isC2Plus_iff.mp hK).1
  have hx_ne : (x : E) ≠ 0 := sphere_val_ne_zero x
  have hnx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  have hhx_pos : 0 < K.innerSupportFun (x : E) :=
    (zero_mem_interior_iff_forall_sphere_pos K).mp h0 x
  generalize hd : Module.finrank ℝ (ℝ ∙ (x : E))ᗮ = d
  let b₀ : OrthonormalBasis (Fin d) ℝ (ℝ ∙ (x : E))ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ (x : E))ᗮ).reindex (finCongr hd)
  generalize hb : b₀ = b
  let yOf : E → E := fun z ↦ ‖z‖⁻¹ • z
  let eFrame : Fin d → E → E := fun i z ↦ (b i : E) - ⟪(b i : E), yOf z⟫ • yOf z
  let GMat : E → Matrix (Fin d) (Fin d) ℝ := fun z ↦ Matrix.of fun i j ↦ ⟪eFrame i z, eFrame j z⟫
  let MMat : E → Matrix (Fin d) (Fin d) ℝ := fun z ↦
    Matrix.of fun i j ↦ ⟪fderiv ℝ (gradient K.innerSupportFun) (yOf z) (eFrame i z), eFrame j z⟫
  have hyOf_diff {z : E} (hz : z ≠ 0) : DifferentiableAt ℝ yOf z :=
    (((contDiffAt_norm (n := 1) ℝ hz).differentiableAt one_ne_zero).inv
      (norm_ne_zero_iff.mpr hz)).smul differentiableAt_id
  have heFrame_diff (i : Fin d) {z : E} (hz : z ≠ 0) : DifferentiableAt ℝ (eFrame i) z :=
    (differentiableAt_const _).sub
      ((((InnerProductSpace.toDual ℝ E (b i : E)).differentiableAt.comp z (hyOf_diff hz)).smul
        (hyOf_diff hz)))
  have hG_entry_diff {z : E} (hz : z ≠ 0) (i j : Fin d) :
      DifferentiableAt ℝ (fun u ↦ GMat u i j) z :=
    (heFrame_diff i hz).inner ℝ (heFrame_diff j hz)
  have hM_entry_diff {z : E} (hz : z ≠ 0) (i j : Fin d) :
      DifferentiableAt ℝ (fun u ↦ MMat u i j) z := by
    have hy_ne : yOf z ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hz)) hz
    exact ((fderiv_gradient_differentiableAt_of_contDiffOn hK3 hy_ne).comp z
      (hyOf_diff hz)).clm_apply (heFrame_diff i hz) |>.inner ℝ (heFrame_diff j hz)
  have hdet_rel {z : E} (hz : z ≠ 0) :
      (MMat z).det = (GMat z).det *
        LinearMap.det (tangentialHessian K.innerSupportFun (yOf z)) :=
    det_projGram_mul_tangentialHessian hh_diff b hz
  have hyOf_x : yOf (x : E) = (x : E) := by dsimp only [yOf]; rw [hnx, inv_one, one_smul]
  have heFrame_x (i : Fin d) : eFrame i (x : E) = (b i : E) := by
    dsimp only [eFrame]; rw [hyOf_x, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2,
      zero_smul, sub_zero]
  have hGMat_x : GMat (x : E) = 1 := by
    ext i j; dsimp only [GMat, Matrix.of_apply]; rw [heFrame_x i, heFrame_x j,
      ← Submodule.coe_inner, b.inner_eq_ite, Matrix.one_apply]
  have hMMat_x : MMat (x : E) =
      LinearMap.toMatrix b.toBasis b.toBasis (tangentialHessian K.innerSupportFun (x : E)) := by
    ext i j; dsimp only [MMat, Matrix.of_apply]; rw [hyOf_x, heFrame_x i, heFrame_x j,
      ← inner_tangentialHessian_eq, real_inner_comm, LinearMap.toMatrix_apply, b.coe_toBasis]
    change _ = (b.repr (tangentialHessian K.innerSupportFun (x : E) (b j))) i
    rw [b.repr_apply_apply]
    exact (tangentialHessian_isSymmetric hh_diff hx_ne (b j) (b i)).symm.trans
      (real_inner_comm _ _)
  let Φ : Metric.sphere (0 : E) 1 → ℝ := fun y ↦
    Real.log ((K.innerSupportFun (y : E)) ^ (Module.finrank ℝ E + 1) / K.gaussCurvature y)
  let Ψ : E → ℝ := fun z ↦
    Real.log ((K.innerSupportFun (yOf z)) ^ (Module.finrank ℝ E + 1) *
      ((MMat z).det / (GMat z).det))
  have hdet_M_x_pos : 0 < (MMat (x : E)).det := by
    rw [hMMat_x, LinearMap.det_toMatrix]; exact hK.det_tangentialHessian_pos x
  have hdet_G_x : (GMat (x : E)).det = 1 := by rw [hGMat_x, Matrix.det_one]
  have hev_Φ : Metric.sphereZeroHomogExt Φ =ᶠ[𝓝 (x : E)] Ψ := by
    have hG_nhds : ∀ᶠ z in 𝓝 (x : E), 0 < (GMat z).det :=
      (differentiableAt_matrix_det (hG_entry_diff hx_ne)).continuousAt.eventually
        (lt_mem_nhds (by change 0 < (GMat (x : E)).det; rw [hdet_G_x]; exact zero_lt_one))
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx_ne, hG_nhds] with z hz hGz
    rw [Metric.sphereZeroHomogExt_of_ne_zero hz]; dsimp only [Φ, Ψ]
    rw [gaussCurvature_def, div_inv_eq_mul, hdet_rel hz]
    congr 2
    dsimp only [yOf]; field_simp [hGz.ne']
  have hΨ_diff : DifferentiableAt ℝ Ψ (x : E) := by
    have hh_y_diff : DifferentiableAt ℝ (fun z ↦ K.innerSupportFun (yOf z)) (x : E) :=
      (differentiableAt_of_contDiffOn (by omega : 1 ≤ 2) hh_diff
        (by rw [hyOf_x]; exact hx_ne)).comp (x : E) (hyOf_diff hx_ne)
    have hM_det_diff : DifferentiableAt ℝ (fun z ↦ (MMat z).det) (x : E) :=
      differentiableAt_matrix_det (hM_entry_diff hx_ne)
    have hG_det_diff : DifferentiableAt ℝ (fun z ↦ (GMat z).det) (x : E) :=
      differentiableAt_matrix_det (hG_entry_diff hx_ne)
    have hpos_val : (K.innerSupportFun (yOf (x : E))) ^ (Module.finrank ℝ E + 1) *
        ((MMat (x : E)).det / (GMat (x : E)).det) ≠ 0 := by
      rw [hyOf_x, hdet_G_x, div_one]; exact mul_ne_zero (pow_ne_zero _ hhx_pos.ne') hdet_M_x_pos.ne'
    have hG_det_x_ne : (GMat (x : E)).det ≠ 0 := by rw [hdet_G_x]; exact one_ne_zero
    exact ((hh_y_diff.pow _).mul (hM_det_diff.mul (hG_det_diff.inv hG_det_x_ne))).log hpos_val
  have hΦ_diff : DifferentiableAt ℝ (Metric.sphereZeroHomogExt Φ) (x : E) :=
    hev_Φ.differentiableAt_iff.mpr hΨ_diff
  let γ : ℝ → E := fun t ↦ (x : E) + t • (w : E)
  have hγ0 : γ 0 = (x : E) := by simp [γ]
  have hyγ0 : yOf (γ 0) = (x : E) := by rw [hγ0, hyOf_x]
  have hγ_d : HasDerivAt γ (w : E) 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (w : E)).const_add (x : E)
  have hyγ_d : HasDerivAt (fun t ↦ yOf (γ t)) (w : E) 0 := by
    have hyOf_fd : HasFDerivAt yOf (fderiv ℝ yOf (x : E)) (γ 0) := by
      rw [hγ0]; exact (hyOf_diff hx_ne).hasFDerivAt
    refine (hyOf_fd.comp_hasDerivAt (0 : ℝ) hγ_d).congr_deriv ?_
    have hn_inv : HasFDerivAt (fun z : E ↦ ‖z‖⁻¹) (-innerSL ℝ (x : E)) (x : E) := by
      have hnorm_x : HasFDerivAt (fun z : E ↦ ‖z‖) (innerSL ℝ (x : E)) (x : E) := by
        have hcomp := (Real.hasDerivAt_sqrt
          (pow_pos (norm_pos_iff.mpr hx_ne) 2).ne').comp_hasFDerivAt (x : E)
          (hasStrictFDerivAt_norm_sq (x : E)).hasFDerivAt
        change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ (x : E) at hcomp
        rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
            funext fun y ↦ Real.sqrt_sq (norm_nonneg y),
          Real.sqrt_sq (norm_pos_iff.mpr hx_ne).le] at hcomp
        refine hcomp.congr_fderiv ?_; ext v; simp [hnx]
      have hinv_x := (hasDerivAt_inv (by rw [hnx]; exact one_ne_zero)).comp_hasFDerivAt
        (x : E) hnorm_x
      refine hinv_x.congr_fderiv (by ext v; simp [hnx])
    have hy_fd := hn_inv.smul (hasFDerivAt_id (x : E))
    change HasFDerivAt yOf _ (x : E) at hy_fd
    rw [hy_fd.fderiv]; simp [hnx, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2]
  have he_d (i : Fin d) :
      HasDerivAt (fun t ↦ eFrame i (γ t)) (-⟪(b i : E), (w : E)⟫ • (x : E)) 0 := by
    have h_inner_d : HasDerivAt (fun t ↦ ⟪(b i : E), yOf (γ t)⟫) ⟪(b i : E), (w : E)⟫ 0 := by
      refine ((innerSL ℝ (b i : E)).hasFDerivAt.comp_hasDerivAt 0 hyγ_d).congr_deriv ?_
      simp [innerSL_apply_apply]
    have h_sub := (hasDerivAt_const (0 : ℝ) (b i : E)).sub (h_inner_d.smul hyγ_d)
    refine h_sub.congr_deriv ?_
    rw [hγ0, hyOf_x, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2]; simp
  have hdetG_d : HasDerivAt (fun t ↦ (GMat (γ t)).det) 0 0 := by
    have hG_entries (i j : Fin d) : HasDerivAt (fun t ↦ GMat (γ t) i j) 0 0 := by
      refine ((he_d i).inner ℝ (he_d j)).congr_deriv ?_
      rw [hγ0, heFrame_x i, heFrame_x j, real_inner_smul_right, real_inner_smul_left,
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b i).2,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b j).2]; ring
    simpa [Matrix.trace] using
      hasDerivAt_matrix_det_at_one (C' := (0 : Matrix (Fin d) (Fin d) ℝ))
        (by rw [hγ0, hGMat_x]) hG_entries
  have hdetM_d : HasDerivAt (fun t ↦ (MMat (γ t)).det)
      ((MMat (x : E)).det *
        LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ
          (tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w)) 0 :=
    hasDerivAt_det_projHessian hK hK3 x w b hyOf_x hγ0 hyγ_d he_d
  have hh_y_d : HasDerivAt (fun t ↦ K.innerSupportFun (yOf (γ t)))
      ⟪gradient K.innerSupportFun (x : E), (w : E)⟫ 0 := by
    have hh_fd : HasFDerivAt K.innerSupportFun (innerSL ℝ (gradient K.innerSupportFun (x : E)))
        (yOf (γ 0)) := by
      rw [hyγ0]; exact hasFDerivAt_eq_innerSL_gradient hh_diff hx_ne
    have hcomp := hh_fd.comp_hasDerivAt 0 hyγ_d
    change HasDerivAt (fun t ↦ K.innerSupportFun (yOf (γ t))) _ 0 at hcomp
    simpa using hcomp
  have hpow_d : HasDerivAt (fun t ↦ (K.innerSupportFun (yOf (γ t))) ^ (Module.finrank ℝ E + 1))
      (((Module.finrank ℝ E : ℝ) + 1) * (K.innerSupportFun (x : E)) ^ (Module.finrank ℝ E) *
        ⟪gradient K.innerSupportFun (x : E), (w : E)⟫) 0 := by
    have hd := hh_y_d.pow (Module.finrank ℝ E + 1); rw [hyγ0] at hd
    refine hd.congr_deriv ?_; push_cast; ring
  have hquot_d : HasDerivAt (fun t ↦ (MMat (γ t)).det / (GMat (γ t)).det)
      ((MMat (x : E)).det * LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ
        (tangentialHessianInv K x ∘ₗ tangentialThirdDerivOp K x w)) 0 := by
    have hd := hdetM_d.div hdetG_d (by rw [hγ0, hdet_G_x]; exact one_ne_zero)
    rw [hγ0, hdet_G_x] at hd; refine hd.congr_deriv ?_; ring
  have hprod_d := hpow_d.mul hquot_d
  rw [hyγ0, hγ0, hdet_G_x, div_one] at hprod_d
  have hlog_d := hprod_d.log (by
    rw [Pi.mul_apply, hyγ0, hγ0, hdet_G_x, div_one]
    exact mul_ne_zero (pow_ne_zero _ hhx_pos.ne') hdet_M_x_pos.ne')
  have hΨ_fd : HasFDerivAt Ψ (fderiv ℝ Ψ (x : E)) (γ 0) := by
    rw [hγ0]; exact hΨ_diff.hasFDerivAt
  have hΨ_γ_d := hΨ_fd.comp_hasDerivAt 0 hγ_d
  rw [sphereGrad_eq_gradient_sphereZeroHomogExt_of_diff hΦ_diff,
    ← InnerProductSpace.toDual_apply_apply, toDual_gradient, hev_Φ.fderiv_eq,
    hΨ_γ_d.unique hlog_d, pow_succ', Pi.mul_apply, hyγ0, hγ0, hdet_G_x, div_one]
  field_simp [hhx_pos.ne', hdet_M_x_pos.ne']; ring

/-- **Trace of the centro-affine difference tensor**: for a $C^2_+$ convex body $K$ with
$h_K \in C^3(E \setminus \{0\})$ and $0 \in \mathrm{int}(K)$, and any $w \in (\mathbb{R} x)^\perp$,
$$\mathrm{tr}\bigl(u \mapsto Q_x(u, w)\bigr) =
  -\left\langle \bar{\nabla} \log\frac{h_K^{\dim E + 1}}{\mathcal{K}_K}(x),\, w \right\rangle.$$ -/
theorem trace_centroaffineDiffTensor {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (x : Metric.sphere (0 : E) 1)
    (w : (ℝ ∙ (x : E))ᗮ) :
    LinearMap.trace ℝ (ℝ ∙ (x : E))ᗮ (K.centroaffineDiffTensorLeft x w) =
      -⟪Metric.sphereGrad (fun y : Metric.sphere (0 : E) 1 ↦
          Real.log ((K.innerSupportFun (y : E)) ^ (Module.finrank ℝ E + 1) /
            K.gaussCurvature y)) x, (w : E)⟫ := by
  rw [trace_centroaffineDiffTensorLeft_eq hK hK3 h0 x w,
    hasDerivAt_log_support_pow_div_gaussCurvature hK hK3 h0 x w]

/-- **Difference between primal and conormal centro-affine Laplacians**: for a $C^2_+$ convex body
$K$ with $h_K \in C^3(E \setminus \{0\})$ and $0 \in \mathrm{int}(K)$, and any
$f \colon \mathbb{S}^{d-1} \to \mathbb{R}$,
$$\Delta_g f(x) - \Delta^\ast_g f(x) =
  \left\langle \bar{\nabla} \log\frac{h_K^{\dim E + 1}}{\mathcal{K}_K}(x),\,
    \nabla^g f(x) \right\rangle.$$ -/
theorem centroaffinePrimalLaplacian_sub_conormalLaplacian {K : ConvexBody E} (hK : K.IsC2Plus)
    (hK3 : ContDiffOn ℝ 3 K.innerSupportFun ({0}ᶜ : Set E))
    (h0 : (0 : E) ∈ interior (K : Set E)) (f : Metric.sphere (0 : E) 1 → ℝ)
    (x : Metric.sphere (0 : E) 1) :
    K.centroaffinePrimalLaplacian f x - K.centroaffineConormalLaplacian f x =
      ⟪Metric.sphereGrad (fun y : Metric.sphere (0 : E) 1 ↦
          Real.log ((K.innerSupportFun (y : E)) ^ (Module.finrank ℝ E + 1) /
            K.gaussCurvature y)) x, (K.centroaffineGrad f x : E)⟫ := by
  have hdiff (u v : (ℝ ∙ (x : E))ᗮ) :
      K.centroaffineConormalHessian f x u v - K.centroaffineHessian f x u v =
        -(K.centroaffineMetric x
          (K.centroaffineDiffTensorLeft x (K.centroaffineGrad f x) u) v) := by
    rw [centroaffineConormalHessian_def, centroaffineHessian_def,
      sub_sub_sub_cancel_left, ← inner_sub_right, ← Submodule.coe_sub,
      ← neg_sub, ← centroaffineDiffTensor_def, Submodule.coe_neg, inner_neg_right,
      ← centroaffineMetric_centroaffineGrad_left hK h0 f x,
      centroaffineMetric_symm (isC2Plus_iff.mp hK).1 x,
      centroaffineMetric_centroaffineDiffTensor_symm_right hK hK3 h0 x,
      ← centroaffineDiffTensorLeft_apply]
  rw [centroaffinePrimalLaplacian_def, centroaffineConormalLaplacian_def]
  change metricTrace K x (K.centroaffineConormalHessian f x) -
    metricTrace K x (K.centroaffineHessian f x) = _
  rw [← metricTrace_sub]; simp_rw [hdiff]
  rw [show (fun u v ↦ -(K.centroaffineMetric x
      (K.centroaffineDiffTensorLeft x (K.centroaffineGrad f x) u) v)) =
      fun u v ↦ (-1 : ℝ) * K.centroaffineMetric x
        (K.centroaffineDiffTensorLeft x (K.centroaffineGrad f x) u) v from
    funext fun _ ↦ funext fun _ ↦ (neg_one_mul _).symm,
    metricTrace_const_mul, metricTrace_centroaffineMetric_linearMap hK h0 x,
    trace_centroaffineDiffTensor hK hK3 h0 x (K.centroaffineGrad f x)]
  ring

end TraceAndLaplacianDiff

end ConvexBody

end
