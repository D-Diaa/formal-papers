/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Scaling
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Metric-Associated Endomorphisms and Constant Positive Rescaling

This module develops three complementary tools in Riemannian geometry under standard Lean axioms:

1. **Metric-associated endomorphism of a bilinear form** (`RiemannianGeometry.bilinFormOp`):
   on a finite-dimensional real inner product space `W`, every bilinear form
   `b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ` corresponds uniquely via the Riesz isomorphism
   `InnerProductSpace.toDual ℝ W` to a linear endomorphism `T : W →ₗ[ℝ] W` satisfying
   `⟪T v, w⟫ = b v w`. Its operator trace agrees with the metric trace `TauCeti.bilinFormTrace b`,
   and the trace of `T²` expands in any orthonormal basis `e` as
   `∑ j, b (T (e j)) (e j) = ∑ i, ∑ j, b (e i) (e j) * b (e j) (e i)`.
2. **Constant positive metric rescaling** (`RiemannianGeometry.constRescaleMetric`):
   for a `C^n` Riemannian metric `g` on a manifold `M` and `c > 0`, the rescaled metric
   `c • g` leaves the Levi-Civita connection and scalar Hessian invariant, while scaling the
   gradient, squared gradient norm, metric-associated endomorphism, bilinear-form metric trace,
   Laplace–Beltrami operator, and scalar curvature by `c⁻¹` (and hence by `R⁻¹ ^ 2` when
   `c = R ^ 2` with `R > 0`).
3. **Parameter rescaling** (`RiemannianGeometry.paramRescale`):
   scaling the second factor of a product domain `X × V` by `R⁻¹` together with unconditional
   one-dimensional first- and second-derivative scaling identities.

## Main declarations

* `RiemannianGeometry.bilinFormOp`: linear endomorphism representing a bilinear form via the
  Riesz isomorphism.
* `RiemannianGeometry.trace_bilinFormOp_eq_bilinFormTrace`: equality between `LinearMap.trace`
  of `bilinFormOp b` and `TauCeti.bilinFormTrace b`.
* `RiemannianGeometry.trace_bilinFormOp_sq_eq_sum_apply` and
  `RiemannianGeometry.trace_bilinFormOp_sq_eq_sum_mul`: orthonormal-basis expansions for
  `tr((bilinFormOp b)²)`.
* `RiemannianGeometry.constRescaleMetric`: constant positive rescaling `c • g` of a `C^n`
  Riemannian metric.
* `RiemannianGeometry.mgradient_constRescale`, `RiemannianGeometry.norm_sq_mgradient_constRescale`,
  `RiemannianGeometry.bilinFormOp_constRescale`, `RiemannianGeometry.bilinFormTrace_constRescale`,
  `RiemannianGeometry.leviCivitaConnection_constRescale`,
  `RiemannianGeometry.hessian_constRescale`, `RiemannianGeometry.hessian_constRescale_smul`,
  `RiemannianGeometry.laplaceBeltrami_constRescale`,
  `RiemannianGeometry.scalarCurvature_constRescale`,
  `RiemannianGeometry.scalarCurvature_constRescale_sq`: scaling laws under `constRescaleMetric`.
* `RiemannianGeometry.paramRescale`, `RiemannianGeometry.deriv_paramRescale_oneDim`,
  `RiemannianGeometry.deriv_deriv_paramRescale_oneDim`: parameter rescaling and 1D derivatives.
* `RiemannianGeometry.constRescale_euclideanSpace_fin2_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with `f(y) = ‖y‖²`, `b = innerₗ`, and `c = 4`.
-/

public section

noncomputable section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace RiemannianGeometry

/-! ### 1. Bilinear-form metric operator -/

section BilinFormOp

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The linear endomorphism associated to a bilinear form `b` on a finite-dimensional real inner
product space `W` via the Riesz isomorphism, characterized by `⟪bilinFormOp b v, w⟫ = b v w`. -/
def bilinFormOp (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : W →ₗ[ℝ] W :=
  ((InnerProductSpace.toDual ℝ W).symm.toLinearEquiv.toLinearMap.comp
    LinearMap.toContinuousLinearMap.toLinearMap).comp b

/-- Definitional formula for `bilinFormOp`. -/
theorem bilinFormOp_def (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    bilinFormOp b =
      ((InnerProductSpace.toDual ℝ W).symm.toLinearEquiv.toLinearMap.comp
        LinearMap.toContinuousLinearMap.toLinearMap).comp b := by
  rfl

/-- Characterization of `bilinFormOp b` in the left slot of the inner product. -/
@[simp, grind =]
theorem inner_bilinFormOp (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v w : W) :
    inner ℝ (bilinFormOp b v) w = b v w := by
  change inner ℝ ((InnerProductSpace.toDual ℝ W).symm (b v).toContinuousLinearMap) w = b v w
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Characterization of `bilinFormOp b` in the right slot of the inner product. -/
theorem inner_bilinFormOp_right (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v w : W) :
    inner ℝ v (bilinFormOp b w) = b w v := by
  rw [real_inner_comm, inner_bilinFormOp]

/-- Uniqueness characterization of `bilinFormOp b` among linear endomorphisms of `W`. -/
theorem eq_bilinFormOp_iff {b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} {T : W →ₗ[ℝ] W} :
    T = bilinFormOp b ↔ ∀ v w, inner ℝ (T v) w = b v w := by
  constructor
  · rintro rfl v w
    exact inner_bilinFormOp b v w
  · intro h
    ext v
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [h v w, inner_bilinFormOp]

/-- `bilinFormOp` is additive in the bilinear form. -/
@[simp]
theorem bilinFormOp_add (b₁ b₂ : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    bilinFormOp (b₁ + b₂) = bilinFormOp b₁ + bilinFormOp b₂ := by
  symm
  rw [eq_bilinFormOp_iff]
  intro v w
  simp [inner_add_left]

/-- `bilinFormOp` is homogeneous in the bilinear form. -/
@[simp]
theorem bilinFormOp_smul (r : ℝ) (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    bilinFormOp (r • b) = r • bilinFormOp b := by
  symm
  rw [eq_bilinFormOp_iff]
  intro v w
  simp [real_inner_smul_left]

/-- `bilinFormOp` sends the zero bilinear form to the zero endomorphism. -/
@[simp]
theorem bilinFormOp_zero : bilinFormOp (0 : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by
  symm
  rw [eq_bilinFormOp_iff]
  intro v w
  simp

/-- The endomorphism associated to the inner product bilinear form is the identity. -/
@[simp]
theorem bilinFormOp_innerₗ : bilinFormOp (innerₗ W) = LinearMap.id := by
  symm
  rw [eq_bilinFormOp_iff]
  intro v w
  simp

/-- A symmetric bilinear form induces a self-adjoint endomorphism. -/
theorem bilinFormOp_selfAdjoint_of_symm {b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hb : ∀ v w, b v w = b w v) (v w : W) :
    inner ℝ (bilinFormOp b v) w = inner ℝ v (bilinFormOp b w) := by
  rw [inner_bilinFormOp, inner_bilinFormOp_right, hb]

/-- The operator trace of `bilinFormOp b` coincides with the metric trace
`TauCeti.bilinFormTrace b`. -/
theorem trace_bilinFormOp_eq_bilinFormTrace (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    LinearMap.trace ℝ W (bilinFormOp b) = TauCeti.bilinFormTrace b := by
  let e := stdOrthonormalBasis ℝ W
  rw [LinearMap.trace_eq_sum_inner _ e, TauCeti.bilinFormTrace_eq_sum b e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact inner_bilinFormOp_right b (e i) (e i)

/-- Expansion of `tr((bilinFormOp b)²)` as a single sum in any orthonormal basis `e`. -/
theorem trace_bilinFormOp_sq_eq_sum_apply {ι : Type*} [Fintype ι]
    (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (e : OrthonormalBasis ι ℝ W) :
    LinearMap.trace ℝ W (bilinFormOp b * bilinFormOp b) =
      ∑ j, b (bilinFormOp b (e j)) (e j) := by
  rw [LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change inner ℝ (e j) (bilinFormOp b (bilinFormOp b (e j))) = b (bilinFormOp b (e j)) (e j)
  exact inner_bilinFormOp_right b (e j) (bilinFormOp b (e j))

/-- Expansion of `tr((bilinFormOp b)²)` as a double sum in any orthonormal basis `e`. -/
theorem trace_bilinFormOp_sq_eq_sum_mul {ι : Type*} [Fintype ι]
    (b : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (e : OrthonormalBasis ι ℝ W) :
    LinearMap.trace ℝ W (bilinFormOp b * bilinFormOp b) =
      ∑ i, ∑ j, b (e i) (e j) * b (e j) (e i) := by
  rw [trace_bilinFormOp_sq_eq_sum_apply b e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrepr : bilinFormOp b (e i) = ∑ j, b (e i) (e j) • e j := by
    conv_lhs => rw [← e.sum_repr' (bilinFormOp b (e i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_bilinFormOp_right]
  rw [hrepr, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

end BilinFormOp

/-! ### 2. Constant positive metric rescaling -/

section ConstRescaleMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Constant positive rescaling `c • g` of a `C^n` Riemannian metric `g` on `M`. -/
def constRescaleMetric [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (hc : 0 < c) :
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)

/-- Definitional formula for `constRescaleMetric`. -/
theorem constRescaleMetric_def [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (hc : 0 < c) :
    constRescaleMetric g c hc = g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc) := by
  rfl

/-- Fibrewise inner product of `constRescaleMetric g c hc`. -/
@[simp, grind =]
theorem constRescaleMetric_inner [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (hc : 0 < c) (x : M) (v w : TangentSpace I x) :
    (constRescaleMetric g c hc).inner x v w = c * g.inner x v w := by
  rw [constRescaleMetric_def, ContMDiffRiemannianMetric.rescale_inner]

variable [FiniteDimensional ℝ E]

/-- Under constant rescaling `c • g`, the Riemannian gradient scales by `c⁻¹`. -/
theorem mgradient_constRescale [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (f : M → ℝ) (x : M) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
      mgradient I f x) =
    c⁻¹ • (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      mgradient I f x) := by
  rw [constRescaleMetric_def]
  exact g.mgradient_rescale_const hc f x

/-- Under constant rescaling `c • g`, the squared gradient norm scales by `c⁻¹`. -/
theorem norm_sq_mgradient_constRescale [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (f : M → ℝ) (x : M) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
      ‖mgradient I f x‖ ^ 2) =
    c⁻¹ * (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      ‖mgradient I f x‖ ^ 2) := by
  have hgrad := mgradient_constRescale g hc f x
  have hnorm_res :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
        ‖mgradient I f x‖ ^ 2) =
      (constRescaleMetric g c hc).inner x
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
            ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
          mgradient I f x)
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
            ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
          mgradient I f x) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩
    rw [← real_inner_self_eq_norm_sq, ContMDiffRiemannianMetric.inner_riemannianBundle]
  have hnorm_g :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        ‖mgradient I f x‖ ^ 2) =
      g.inner x
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          mgradient I f x)
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          mgradient I f x) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    rw [← real_inner_self_eq_norm_sq, ContMDiffRiemannianMetric.inner_riemannianBundle]
  rw [hnorm_res, hnorm_g, hgrad, constRescaleMetric_inner]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [hc.ne']

/-- Under constant rescaling `c • g`, the metric-associated endomorphism `bilinFormOp b` scales
by `c⁻¹`. -/
theorem bilinFormOp_constRescale [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {x : M}
    (b : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
      bilinFormOp b) =
    c⁻¹ • (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      bilinFormOp b) := by
  have hg (v w : TangentSpace I x) :
      g.inner x
        ((let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          bilinFormOp b) v) w = b v w := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    rw [← ContMDiffRiemannianMetric.inner_riemannianBundle, inner_bilinFormOp]
  symm
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
    ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩
  rw [eq_bilinFormOp_iff]
  intro v w
  rw [ContMDiffRiemannianMetric.inner_riemannianBundle, constRescaleMetric_inner,
    LinearMap.smul_apply, map_smul, smul_apply, hg v w, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Under constant rescaling `c • g`, the metric trace `TauCeti.bilinFormTrace b` scales by
`c⁻¹`. -/
theorem bilinFormTrace_constRescale [IsManifold I 1 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) {x : M}
    (b : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
      TauCeti.bilinFormTrace b) =
    c⁻¹ * (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      TauCeti.bilinFormTrace b) := by
  have hres :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
        TauCeti.bilinFormTrace b) =
      LinearMap.trace ℝ (TangentSpace I x)
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
            ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
          bilinFormOp b) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩
    exact (trace_bilinFormOp_eq_bilinFormTrace b).symm
  have hg :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        TauCeti.bilinFormTrace b) =
      LinearMap.trace ℝ (TangentSpace I x)
        (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
          bilinFormOp b) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    exact (trace_bilinFormOp_eq_bilinFormTrace b).symm
  rw [hres, hg, bilinFormOp_constRescale g hc b, map_smul, smul_eq_mul]

/-- Under constant rescaling `c • g`, the Levi-Civita connection is unchanged on differentiable
vector fields. -/
theorem leviCivitaConnection_constRescale [IsManifold I 2 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      CovariantDerivative.leviCivitaConnection I M Y x) =
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      CovariantDerivative.leviCivitaConnection I M Y x) := by
  rw [constRescaleMetric_def]
  exact g.leviCivitaConnection_rescale_const_apply hn hc hY

/-- Under constant rescaling `c • g`, the scalar Hessian of any `C²` function at `x` is
unchanged. -/
theorem hessian_constRescale [IsManifold I 2 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v w : TangentSpace I x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      hessian I f x v w) =
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      hessian I f x v w) := by
  let V : (y : M) → TangentSpace I y := FiberBundle.extend E v
  let W : (y : M) → TangentSpace I y := FiberBundle.extend E w
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I E w
  have hres :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
        hessian I f x (V x) (W x)) =
      mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (V x) -
        mvfderiv I f x
          ((let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
              ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
            let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
              IsContMDiffRiemannianBundle.of_le hn;
            CovariantDerivative.leviCivitaConnection I M W) x (V x)) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    exact hessian_apply_eq_mvfderiv_sub x hf V W hW
  have hg :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
        hessian I f x (V x) (W x)) =
      mvfderiv I (fun y ↦ mvfderiv I f y (W y)) x (V x) -
        mvfderiv I f x
          ((let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
            let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
              IsContMDiffRiemannianBundle.of_le hn;
            CovariantDerivative.leviCivitaConnection I M W) x (V x)) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    exact hessian_apply_eq_mvfderiv_sub x hf V W hW
  have hV_self : V x = v := FiberBundle.extend_apply_self E v
  have hW_self : W x = w := FiberBundle.extend_apply_self E w
  rw [hV_self, hW_self] at hres hg
  rw [hres, hg, leviCivitaConnection_constRescale g hn hc hW]

/-- Under `R² • g` (`R > 0`), evaluating the Hessian on `(R⁻¹ • v, R⁻¹ • w)` scales the `g`-Hessian
by `R⁻¹ ^ 2`. -/
theorem hessian_constRescale_smul [IsManifold I 2 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v w : TangentSpace I x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(constRescaleMetric g (R ^ 2) (sq_pos_of_pos hR)).toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      hessian I f x (R⁻¹ • v) (R⁻¹ • w)) =
    R⁻¹ ^ 2 *
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
        hessian I f x v w) := by
  rw [hessian_constRescale g hn (sq_pos_of_pos hR) hf]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  rw [hessian_smul_left, hessian_smul_right]
  ring

/-- Under constant rescaling `c • g`, the Laplace–Beltrami operator of any function `C²` at `x`
scales by `c⁻¹`. -/
theorem laplaceBeltrami_constRescale [IsManifold I 2 M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(constRescaleMetric g c hc).toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      laplaceBeltrami I f x) =
    c⁻¹ * (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.of_le hn;
      laplaceBeltrami I f x) := by
  let b : (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x)) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    exact stdOrthonormalBasis ℝ (TangentSpace I x)
  obtain ⟨b', hb'⟩ := g.exists_orthonormalBasis_rescale (f := fun _ ↦ c) contMDiff_const
    (fun _ ↦ hc) b
  rw [constRescaleMetric_def]
  have hres :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
        laplaceBeltrami I f x) =
      ∑ i, (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
        hessian I f x (b' i) (b' i)) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
      ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    exact laplaceBeltrami_eq_sum_hessian I f x b'
  have hg :
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
        laplaceBeltrami I f x) =
      ∑ i, (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
          IsContMDiffRiemannianBundle.of_le hn;
        hessian I f x (b i) (b i)) := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le hn
    exact laplaceBeltrami_eq_sum_hessian I f x b
  rw [hres, hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh := hessian_constRescale g hn hc hf (b' i) (b' i)
  rw [constRescaleMetric_def] at hh
  rw [hh, hb' i]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  rw [hessian_smul_left, hessian_smul_right, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le]

/-- Under constant rescaling `c • g`, the scalar curvature of a smooth metric scales by `c⁻¹`. -/
theorem scalarCurvature_constRescale [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (x : M) :
    (constRescaleMetric g c hc).scalarCurvature x = c⁻¹ * g.scalarCurvature x := by
  rw [constRescaleMetric_def]
  exact g.scalarCurvature_rescale_const hc x

/-- Under `R² • g` (`R > 0`), the scalar curvature of a smooth metric scales by `R⁻¹ ^ 2`. -/
theorem scalarCurvature_constRescale_sq [T2Space M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {R : ℝ} (hR : 0 < R) (x : M) :
    (constRescaleMetric g (R ^ 2) (sq_pos_of_pos hR)).scalarCurvature x =
      R⁻¹ ^ 2 * g.scalarCurvature x := by
  rw [scalarCurvature_constRescale g (sq_pos_of_pos hR) x, inv_pow]

end ConstRescaleMetric

/-! ### 3. Parameter rescaling -/

section ParamRescale

/-- Rescaling of the second factor of a product domain `X × V` by `R⁻¹`. -/
def paramRescale {X Y V : Type*} [SMul ℝ V] (R : ℝ) (f : X × V → Y) (p : X × V) : Y :=
  f (p.1, R⁻¹ • p.2)

/-- Evaluation formula for `paramRescale`. -/
@[simp, grind =]
theorem paramRescale_apply {X Y V : Type*} [SMul ℝ V] (R : ℝ) (f : X × V → Y) (p : X × V) :
    paramRescale R f p = f (p.1, R⁻¹ • p.2) := by
  rfl

/-- Unapplied definitional equality for `paramRescale`. -/
theorem paramRescale_def {X Y V : Type*} [SMul ℝ V] (R : ℝ) (f : X × V → Y) :
    paramRescale R f = fun p ↦ f (p.1, R⁻¹ • p.2) := by
  rfl

/-- Unconditional first-derivative scaling law for one-dimensional parameter rescaling
`t ↦ γ (R⁻¹ * t)`. -/
theorem deriv_paramRescale_oneDim (R : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    deriv (fun s : ℝ ↦ γ (R⁻¹ * s)) t = R⁻¹ * deriv γ (R⁻¹ * t) := by
  simpa only [smul_eq_mul] using deriv_comp_mul_left (f := γ) (c := R⁻¹) (x := t)

/-- Unconditional second-derivative scaling law for one-dimensional parameter rescaling
`t ↦ γ (R⁻¹ * t)`. -/
theorem deriv_deriv_paramRescale_oneDim (R : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ γ (R⁻¹ * s))) t = R⁻¹ ^ 2 * deriv (deriv γ) (R⁻¹ * t) := by
  simpa only [smul_eq_mul] using TauCeti.deriv_deriv_comp_mul_left R⁻¹ γ t

end ParamRescale

/-! ### 4. Non-vacuity witness -/

section Witness

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `f(y) = ‖y‖²`,
`b = innerₗ E₂`, and `c = 4`, explicitly checking `bilinFormOp`, `mgradient_constRescale`,
`laplaceBeltrami_constRescale`, and `scalarCurvature_constRescale`. -/
theorem constRescale_euclideanSpace_fin2_witness :
    let g₀ : ContMDiffRiemannianMetric I₂ ∞ E₂ (fun x : E₂ ↦ TangentSpace I₂ x) :=
      (riemannianMetricVectorSpace E₂).ofLE (by simp)
    let f : E₂ → ℝ := fun y ↦ ‖y‖ ^ 2
    let x₁ : E₂ := EuclideanSpace.single 0 1
    let hc : (0 : ℝ) < 4 := by norm_num
    bilinFormOp (innerₗ E₂) = LinearMap.id ∧
    (let _ : RiemannianBundle (fun x : E₂ ↦ TangentSpace I₂ x) :=
        ⟨(constRescaleMetric g₀ 4 hc).toRiemannianMetric⟩;
      mgradient I₂ f x₁) =
      (4 : ℝ)⁻¹ •
        (let _ : RiemannianBundle (fun x : E₂ ↦ TangentSpace I₂ x) := ⟨g₀.toRiemannianMetric⟩;
          mgradient I₂ f x₁) ∧
    (let _ : RiemannianBundle (fun x : E₂ ↦ TangentSpace I₂ x) :=
        ⟨(constRescaleMetric g₀ 4 hc).toRiemannianMetric⟩;
      let _ : IsContMDiffRiemannianBundle I₂ 1 E₂ (fun x : E₂ ↦ TangentSpace I₂ x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      laplaceBeltrami I₂ f x₁) = 1 ∧
    (constRescaleMetric g₀ 4 hc).scalarCurvature x₁ = 0 := by
  intro g₀ f x₁ hc
  have hf_smooth : ContMDiff I₂ 𝓘(ℝ) ∞ f := (contDiff_norm_sq ℝ).contMDiff
  have hf2 : ContMDiffAt I₂ 𝓘(ℝ) 2 f x₁ := (hf_smooth.of_le (by simp)).contMDiffAt
  have hlap_g₀ :
      (let _ : RiemannianBundle (fun x : E₂ ↦ TangentSpace I₂ x) := ⟨g₀.toRiemannianMetric⟩;
        let _ : IsContMDiffRiemannianBundle I₂ 1 E₂ (fun x : E₂ ↦ TangentSpace I₂ x) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
        laplaceBeltrami I₂ f x₁) = 4 := by
    let _ : RiemannianBundle (fun x : E₂ ↦ TangentSpace I₂ x) := ⟨g₀.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I₂ 1 E₂ (fun x : E₂ ↦ TangentSpace I₂ x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hgrad : DifferentiableAt ℝ (gradient f) x₁ := by
      have hgf : gradient f = fun y : E₂ ↦ (2 : ℝ) • y := by
        funext y
        have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ E₂ ((2 : ℝ) • y)) y := by
          have h1 := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
          have hf_eq : (fun t : E₂ ↦ ⟪id t, id t⟫_ℝ) = f := by
            funext z
            exact real_inner_self_eq_norm_sq z
          rw [hf_eq] at h1
          convert h1 using 1
          ext v
          simp [InnerProductSpace.toDual_apply_apply, real_inner_comm, two_mul]
        exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
      rw [hgf]
      exact (differentiable_id.const_smul (2 : ℝ)).differentiableAt
    have hmeq :
        RiemannianBundle.g (E := fun x : E₂ ↦ TangentSpace I₂ x) =
          (riemannianMetricVectorSpace E₂).toRiemannianMetric :=
      ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _
    rw [laplaceBeltrami_eq_laplacian_of_eq hmeq hgrad,
      ← laplaceBeltrami_eq_laplacian (contDiff_norm_sq ℝ (E := E₂) (n := 2)) x₁,
      laplaceBeltrami_norm_sq x₁]
    simp
    norm_num
  have hscal_g₀ : g₀.scalarCurvature x₁ = 0 := by
    rw [g₀.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      (hg := (ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm)]
    exact scalarCurvature_leviCivitaConnection_model_space x₁
  refine ⟨bilinFormOp_innerₗ, mgradient_constRescale g₀ hc f x₁, ?_, ?_⟩
  · rw [laplaceBeltrami_constRescale g₀ (by simp) hc hf2, hlap_g₀]
    norm_num
  · rw [scalarCurvature_constRescale g₀ hc x₁, hscal_g₀, mul_zero]

end Witness

end RiemannianGeometry
