module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spherical Laplacian Inequalities and Weighted Radial Envelope Bounds

Radial differential calculus on Euclidean spaces, spherical Laplacian comparison inequalities at
sphere extrema for elliptic equations with drift `-Δ u + ⟪B, ∇ u⟫ = 0`, a one-dimensional
viscosity criterion for concavity and convexity on compact intervals, and weighted radial envelope
(generalized Hadamard three-spheres) bounds under a radial drift majorant `‖B x‖ ≤ φ ‖x‖`.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter InnerProductSpace Laplacian Metric Set Topology RealInnerProductSpace

/-! ### Section 1: Radial Derivatives and One-Dimensional Slices -/

section RadialDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First radial directional derivative of `u : E → ℝ` at `x` along `‖x‖⁻¹ • x`. -/
def radialDeriv (u : E → ℝ) (x : E) : ℝ := fderiv ℝ u x (‖x‖⁻¹ • x)

/-- Second radial directional derivative of `u : E → ℝ` at `x` along `‖x‖⁻¹ • x`. -/
def radialSecondDeriv (u : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ (fderiv ℝ u) x (‖x‖⁻¹ • x) (‖x‖⁻¹ • x)

/-- Defining formula for `radialDeriv`. -/
theorem radialDeriv_def (u : E → ℝ) (x : E) :
    radialDeriv u x = fderiv ℝ u x (‖x‖⁻¹ • x) := by rw [radialDeriv]

/-- Defining formula for `radialSecondDeriv`. -/
theorem radialSecondDeriv_def (u : E → ℝ) (x : E) :
    radialSecondDeriv u x = fderiv ℝ (fderiv ℝ u) x (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) := by
  rw [radialSecondDeriv]

@[simp] theorem radialDeriv_const (c : ℝ) (x : E) : radialDeriv (fun _ : E ↦ c) x = 0 := by
  simp [radialDeriv]

@[simp] theorem radialDeriv_neg (u : E → ℝ) (x : E) : radialDeriv (-u) x = -radialDeriv u x := by
  simp [radialDeriv, fderiv_neg]

@[simp] theorem radialSecondDeriv_const (c : ℝ) (x : E) :
    radialSecondDeriv (fun _ : E ↦ c) x = 0 := by simp [radialSecondDeriv]

@[simp] theorem radialSecondDeriv_neg (u : E → ℝ) (x : E) :
    radialSecondDeriv (-u) x = -radialSecondDeriv u x := by
  have h : fderiv ℝ (-u) = -(fderiv ℝ u) := by ext y v; simp [fderiv_neg]
  simp [radialSecondDeriv, h, fderiv_neg]

/-- Along `t ↦ t • (‖x‖⁻¹ • x)` through `x ≠ 0`, the derivative at `t = ‖x‖` is `radialDeriv u x`.
-/
theorem hasDerivAt_radialSlice {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ u (t • (‖x‖⁻¹ • x))) (radialDeriv u x) ‖x‖ := by
  have hpt : ‖x‖ • (‖x‖⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hu' : HasFDerivAt u (fderiv ℝ u x) (‖x‖ • (‖x‖⁻¹ • x)) := by rw [hpt]; exact hu.hasFDerivAt
  rw [radialDeriv_def]
  exact hu'.comp_hasDerivAt ‖x‖ (by simpa using (hasDerivAt_id ‖x‖).smul_const (‖x‖⁻¹ • x))

/-- Along `t ↦ t • (‖x‖⁻¹ • x)` through `x ≠ 0`, if `u` is `C²` at `x`, the second slice
derivative at `t = ‖x‖` equals `radialSecondDeriv u x`. -/
theorem hasDerivAt_radialSlice_deriv {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (s • (‖x‖⁻¹ • x))) t)
      (radialSecondDeriv u x) ‖x‖ := by
  set e : E := ‖x‖⁻¹ • x
  have hpt : ‖x‖ • e = x := by simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hγ_at : Tendsto (fun t : ℝ ↦ t • e) (𝓝 ‖x‖) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ ↦ t • e) := continuous_id.smul continuous_const
    simpa [hpt] using (hc.continuousAt (x := ‖x‖)).tendsto
  have hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hderiv_ev : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ u (s • e)) t) =ᶠ[𝓝 ‖x‖]
      fun t : ℝ ↦ fderiv ℝ u (t • e) e := by
    filter_upwards [hγ_at.eventually hu_ev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const e)).deriv
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have hdf' : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) (‖x‖ • e) := by
    rw [hpt]; exact hdf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (t • e)) (fderiv ℝ (fderiv ℝ u) x e) ‖x‖ :=
    hdf'.comp_hasDerivAt ‖x‖ (by simpa using (hasDerivAt_id ‖x‖).smul_const e)
  have happ : HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (t • e) e) (fderiv ℝ (fderiv ℝ u) x e e) ‖x‖ :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt ‖x‖ hcomp
  rw [radialSecondDeriv_def]
  exact happ.congr_of_eventuallyEq hderiv_ev

end RadialDerivatives

/-! ### Section 2: Spherical Extrema and Spherical Laplacian Inequalities -/

section SphericalExtrema

private lemma norm_unit_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) : ‖‖x₀‖⁻¹ • x₀‖ = 1 := by
  have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnx ▸ hr)),
    inv_mul_cancel₀ (hnx ▸ hr.ne')]

private lemma greatCircle_mem_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₀ v : E} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r)
    (hv_orth : ⟪v, x₀⟫_ℝ = 0) (hv_norm : ‖v‖ = 1) (t : ℝ) :
    (r * Real.cos t) • (‖x₀‖⁻¹ • x₀) + (r * Real.sin t) • v ∈ sphere 0 r := by
  set e₀ : E := ‖x₀‖⁻¹ • x₀
  have hne₀ : ‖e₀‖ = 1 := norm_unit_radial hr hx₀
  have horth : ⟪e₀, v⟫_ℝ = 0 := by rw [real_inner_comm, inner_smul_right, hv_orth, mul_zero]
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖(r * Real.cos t) • e₀ + (r * Real.sin t) • v‖ ^ 2 = r ^ 2 := by
    rw [norm_add_sq_real, norm_smul (r * Real.cos t) e₀, norm_smul (r * Real.sin t) v, hne₀,
      hv_norm, mul_one, mul_one, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
      mul_zero, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq t]
  nlinarith [norm_nonneg ((r * Real.cos t) • e₀ + (r * Real.sin t) • v)]

private lemma hasDerivAt_greatCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (e₀ v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (r * Real.cos s) • e₀ + (r * Real.sin s) • v)
      ((-r * Real.sin t) • e₀ + (r * Real.cos t) • v) t :=
  ((by simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos t).const_mul r :
      HasDerivAt (fun s : ℝ ↦ r * Real.cos s) (-r * Real.sin t) t).smul_const e₀).add
    (((Real.hasDerivAt_sin t).const_mul r).smul_const v)

private lemma hasDerivAt_greatCircle_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (e₀ v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (-r * Real.sin s) • e₀ + (r * Real.cos s) • v)
      ((-r * Real.cos t) • e₀ + (-r * Real.sin t) • v) t :=
  (((Real.hasDerivAt_sin t).const_mul (-r)).smul_const e₀).add
    ((by simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos t).const_mul r :
      HasDerivAt (fun s : ℝ ↦ r * Real.cos s) (-r * Real.sin t) t).smul_const v)

section InnerProductSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ} {r : ℝ} {x₀ : E}

/-- At a sphere minimizer `x₀ ∈ sphere 0 r` (`r > 0`), `fderiv ℝ u x₀` vanishes on `x₀ᗮ`. -/
theorem fderiv_eq_zero_of_isMinOn_sphere (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r)
    (hu : DifferentiableAt ℝ u x₀) (hmin : IsMinOn u (sphere 0 r) x₀)
    {v : E} (hv : ⟪v, x₀⟫_ℝ = 0) : fderiv ℝ u x₀ v = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  set w : E := ‖v‖⁻¹ • v; have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hnw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)),
      inv_mul_cancel₀ hnv]
  have hw_orth : ⟪w, x₀⟫_ℝ = 0 := by rw [inner_smul_left, hv, mul_zero]
  set e₀ : E := ‖x₀‖⁻¹ • x₀; have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  have hγ0 : (r * Real.cos 0) • e₀ + (r * Real.sin 0) • w = x₀ := by
    simp [e₀, hnx, smul_smul, mul_inv_cancel₀ hr.ne']
  set g : ℝ → ℝ := fun t ↦ u ((r * Real.cos t) • e₀ + (r * Real.sin t) • w)
  have hg_min : IsLocalMin g 0 := Filter.Eventually.of_forall fun t ↦ by
    change u ((r * Real.cos 0) • e₀ + (r * Real.sin 0) • w) ≤
      u ((r * Real.cos t) • e₀ + (r * Real.sin t) • w)
    rw [hγ0]; exact hmin (greatCircle_mem_sphere hr hx₀ hw_orth hnw t)
  have hg_deriv : HasDerivAt g (fderiv ℝ u x₀ (r • w)) 0 := by
    have hγ := hasDerivAt_greatCircle r e₀ w 0
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, zero_smul, mul_one, zero_add] at hγ
    have hu' : HasFDerivAt u (fderiv ℝ u x₀) ((r * Real.cos 0) • e₀ + (r * Real.sin 0) • w) := by
      rw [hγ0]; exact hu.hasFDerivAt
    exact hu'.comp_hasDerivAt 0 hγ
  have hzero : fderiv ℝ u x₀ (r • w) = 0 := hg_deriv.deriv ▸ hg_min.deriv_eq_zero
  rw [map_smul, smul_eq_mul] at hzero
  have hfw : fderiv ℝ u x₀ w = 0 := (mul_eq_zero.mp hzero).resolve_left hr.ne'
  rw [show v = ‖v‖ • w by simp [w, smul_smul, mul_inv_cancel₀ hnv], map_smul, hfw, smul_zero]

/-- At a sphere maximizer `x₀ ∈ sphere 0 r` (`r > 0`), `fderiv ℝ u x₀` vanishes on `x₀ᗮ`. -/
theorem fderiv_eq_zero_of_isMaxOn_sphere (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r)
    (hu : DifferentiableAt ℝ u x₀) (hmax : IsMaxOn u (sphere 0 r) x₀)
    {v : E} (hv : ⟪v, x₀⟫_ℝ = 0) : fderiv ℝ u x₀ v = 0 := by
  simpa [fderiv_neg] using fderiv_eq_zero_of_isMinOn_sphere hr hx₀ hu.neg hmax.neg hv

/-- At a sphere minimizer `x₀`, `gradient u x₀ = radialDeriv u x₀ • (‖x₀‖⁻¹ • x₀)`. -/
theorem gradient_eq_radialDeriv_smul_of_isMinOn_sphere [CompleteSpace E]
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : DifferentiableAt ℝ u x₀)
    (hmin : IsMinOn u (sphere 0 r) x₀) : gradient u x₀ = radialDeriv u x₀ • (‖x₀‖⁻¹ • x₀) := by
  set e₀ : E := ‖x₀‖⁻¹ • x₀; have hne₀ : ‖e₀‖ = 1 := norm_unit_radial hr hx₀
  have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  refine ext_inner_right ℝ fun y ↦ ?_
  have hgrad : ⟪gradient u x₀, y⟫_ℝ = fderiv ℝ u x₀ y := by
    rw [← toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  set w : E := y - ⟪y, e₀⟫_ℝ • e₀
  have hw_orth : ⟪w, x₀⟫_ℝ = 0 := by
    have hxe : x₀ = r • e₀ := by simp [e₀, hnx, smul_smul, mul_inv_cancel₀ hr.ne']
    have hw_e : ⟪w, e₀⟫_ℝ = 0 := by simp [w, inner_sub_left, inner_smul_left, hne₀]
    rw [hxe, inner_smul_right, hw_e, mul_zero]
  rw [hgrad, inner_smul_left]
  conv_lhs => rw [show y = ⟪y, e₀⟫_ℝ • e₀ + w by simp [w]]
  rw [map_add, map_smul, fderiv_eq_zero_of_isMinOn_sphere hr hx₀ hu hmin hw_orth,
    add_zero, smul_eq_mul, real_inner_comm y e₀]
  simp [radialDeriv, e₀, mul_comm]

/-- At a sphere maximizer `x₀`, `gradient u x₀ = radialDeriv u x₀ • (‖x₀‖⁻¹ • x₀)`. -/
theorem gradient_eq_radialDeriv_smul_of_isMaxOn_sphere [CompleteSpace E]
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : DifferentiableAt ℝ u x₀)
    (hmax : IsMaxOn u (sphere 0 r) x₀) : gradient u x₀ = radialDeriv u x₀ • (‖x₀‖⁻¹ • x₀) := by
  have h := gradient_eq_radialDeriv_smul_of_isMinOn_sphere hr hx₀ hu.neg hmax.neg
  have hneg : gradient (-u) x₀ = -gradient u x₀ := by simp [gradient, fderiv_neg]
  rw [hneg, radialDeriv_neg, neg_smul] at h; exact neg_inj.mp h

/-- Inner product of any vector `B` with `gradient u x₀` at a sphere minimizer `x₀`. -/
theorem inner_gradient_eq_of_isMinOn_sphere [CompleteSpace E]
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : DifferentiableAt ℝ u x₀)
    (hmin : IsMinOn u (sphere 0 r) x₀) (B : E) :
    ⟪B, gradient u x₀⟫_ℝ = ⟪B, ‖x₀‖⁻¹ • x₀⟫_ℝ * radialDeriv u x₀ := by
  rw [gradient_eq_radialDeriv_smul_of_isMinOn_sphere hr hx₀ hu hmin, inner_smul_right, mul_comm]

/-- Inner product of any vector `B` with `gradient u x₀` at a sphere maximizer `x₀`. -/
theorem inner_gradient_eq_of_isMaxOn_sphere [CompleteSpace E]
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : DifferentiableAt ℝ u x₀)
    (hmax : IsMaxOn u (sphere 0 r) x₀) (B : E) :
    ⟪B, gradient u x₀⟫_ℝ = ⟪B, ‖x₀‖⁻¹ • x₀⟫_ℝ * radialDeriv u x₀ := by
  rw [gradient_eq_radialDeriv_smul_of_isMaxOn_sphere hr hx₀ hu hmax, inner_smul_right, mul_comm]

private lemma tangential_hessian_ge_of_isMinOn_sphere
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : ContDiffAt ℝ 2 u x₀)
    (hmin : IsMinOn u (sphere 0 r) x₀) {v : E} (hv_orth : ⟪v, x₀⟫_ℝ = 0) (hv_norm : ‖v‖ = 1) :
    (1 / r) * radialDeriv u x₀ ≤ fderiv ℝ (fderiv ℝ u) x₀ v v := by
  set e₀ : E := ‖x₀‖⁻¹ • x₀; have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  set γ : ℝ → E := fun t ↦ (r * Real.cos t) • e₀ + (r * Real.sin t) • v
  set γ' : ℝ → E := fun t ↦ (-r * Real.sin t) • e₀ + (r * Real.cos t) • v
  have hγ0 : γ 0 = x₀ := by simp [γ, e₀, hnx, smul_smul, mul_inv_cancel₀ hr.ne']
  have hγ'0 : γ' 0 = r • v := by simp [γ']
  set g : ℝ → ℝ := fun t ↦ u (γ t)
  have hγc : ContinuousAt γ 0 := (hasDerivAt_greatCircle r e₀ v 0).continuousAt
  have hg_min : IsLocalMin g 0 := Filter.Eventually.of_forall fun t ↦ by
    change u (γ 0) ≤ u (γ t); rw [hγ0]
    exact hmin (greatCircle_mem_sphere hr hx₀ hv_orth hv_norm t)
  have h2_nonneg := TauCeti.deriv_deriv_nonneg_of_isLocalMin
    ((hγ0.symm ▸ hu.continuousAt).comp hγc) hg_min
  have hγ_tend : Tendsto γ (𝓝 0) (𝓝 x₀) := by rw [← hγ0]; exact hγc.tendsto
  have hu_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ u y :=
    (hu.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  have hderiv_ev : deriv g =ᶠ[𝓝 0] fun t ↦ fderiv ℝ u (γ t) (γ' t) := by
    filter_upwards [hγ_tend.eventually hu_ev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_greatCircle r e₀ v t)).deriv
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x₀ :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have hfd_comp : HasDerivAt (fun t ↦ fderiv ℝ u (γ t)) (fderiv ℝ (fderiv ℝ u) x₀ (r • v)) 0 := by
    have hγ_d := hasDerivAt_greatCircle r e₀ v 0
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, zero_smul, mul_one, zero_add] at hγ_d
    have hdf' : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x₀) (γ 0) := by
      rw [hγ0]; exact hdf.hasFDerivAt
    exact hdf'.comp_hasDerivAt 0 hγ_d
  have hγ'_d : HasDerivAt γ' ((-r) • e₀) 0 := by
    simpa [γ'] using hasDerivAt_greatCircle_deriv r e₀ v 0
  have hprod : HasDerivAt (fun t ↦ fderiv ℝ u (γ t) (γ' t))
      (fderiv ℝ (fderiv ℝ u) x₀ (r • v) (r • v) + fderiv ℝ u x₀ ((-r) • e₀)) 0 := by
    simpa [hγ0, hγ'0] using hfd_comp.clm_apply hγ'_d
  have h2_eq : deriv (deriv g) 0 =
      r ^ 2 * fderiv ℝ (fderiv ℝ u) x₀ v v - r * radialDeriv u x₀ := by
    rw [(hprod.congr_of_eventuallyEq hderiv_ev).deriv]
    simp only [map_smul, smul_apply, smul_eq_mul, neg_smul, map_neg, radialDeriv, e₀]; ring
  rw [h2_eq] at h2_nonneg
  have hdiv : r * radialDeriv u x₀ / r ^ 2 ≤ fderiv ℝ (fderiv ℝ u) x₀ v v := by
    rw [div_le_iff₀ (sq_pos_of_pos hr)]; linarith
  rwa [show r * radialDeriv u x₀ / r ^ 2 = (1 / r) * radialDeriv u x₀ by field_simp [hr.ne']] at
    hdiv

end InnerProductSphere

section EuclideanSphereLaplacian

variable {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {r : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}

/-- **Spherical Laplacian inequality at a sphere minimum.** -/
theorem radial_laplacian_le_laplacian_of_isMinOn_sphere
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : ContDiffAt ℝ 2 u x₀)
    (hmin : IsMinOn u (sphere 0 r) x₀) :
    radialSecondDeriv u x₀ + ((n : ℝ) - 1) / r * radialDeriv u x₀ ≤ Δ u x₀ := by
  classical
  set e₀ : EuclideanSpace ℝ (Fin n) := ‖x₀‖⁻¹ • x₀
  have hne₀ : ‖e₀‖ = 1 := norm_unit_radial hr hx₀
  have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  have hsing : Orthonormal ℝ ((↑) : ({e₀} : Set (EuclideanSpace ℝ (Fin n))) →
      EuclideanSpace ℝ (Fin n)) := by
    rw [orthonormal_iff_ite]; intro a b
    have hab : a = b := Subtype.ext (a.2.trans b.2.symm)
    simp [hab, show (b : EuclideanSpace ℝ (Fin n)) = e₀ from b.2, hne₀]
  obtain ⟨U, b, he₀U, hb⟩ := hsing.exists_orthonormalBasis_extension
  have he₀_mem : e₀ ∈ U := Finset.mem_coe.mp (he₀U (Set.mem_singleton e₀))
  set i₀ : ↥U := ⟨e₀, he₀_mem⟩; have hbi₀ : b i₀ = e₀ := by simp [hb, i₀]
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x₀ :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have hlap : Δ u x₀ = ∑ i : ↥U, fderiv ℝ (fderiv ℝ u) x₀ (b i) (b i) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]; simp
  rw [hlap, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hbi₀]
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.univ.erase i₀) ↦ by
    have horth_e : ⟪b i, e₀⟫_ℝ = 0 := hbi₀ ▸ b.orthonormal.2 (Finset.ne_of_mem_erase hi)
    have horth_x : ⟪b i, x₀⟫_ℝ = 0 := by
      have hxe : x₀ = r • e₀ := by simp [e₀, hnx, smul_smul, mul_inv_cancel₀ hr.ne']
      rw [hxe, inner_smul_right, horth_e, mul_zero]
    exact tangential_hessian_ge_of_isMinOn_sphere hr hx₀ hu hmin horth_x (b.orthonormal.1 i)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcardU : Fintype.card ↥U = n := by
    have hfin := Module.finrank_eq_card_basis b.toBasis
    rw [finrank_euclideanSpace_fin] at hfin; exact hfin.symm
  have hcard_pos : 1 ≤ Fintype.card ↥U := by
    rw [Fintype.card_coe]; exact Finset.one_le_card.mpr ⟨e₀, he₀_mem⟩
  have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcardU,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcard_erase, show ((n : ℝ) - 1) * ((1 / r) * radialDeriv u x₀) =
      ((n : ℝ) - 1) / r * radialDeriv u x₀ by ring] at hsum
  simpa [radialSecondDeriv, e₀] using add_le_add_left hsum (radialSecondDeriv u x₀)

/-- **Spherical Laplacian inequality at a sphere maximum.** -/
theorem laplacian_le_radial_laplacian_of_isMaxOn_sphere
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : ContDiffAt ℝ 2 u x₀)
    (hmax : IsMaxOn u (sphere 0 r) x₀) :
    Δ u x₀ ≤ radialSecondDeriv u x₀ + ((n : ℝ) - 1) / r * radialDeriv u x₀ := by
  have hu' : ContDiffAt ℝ 2 (-u) x₀ := hu.neg
  have h := radial_laplacian_le_laplacian_of_isMinOn_sphere hr hx₀ hu' hmax.neg
  have hlap_neg : Δ (-u) x₀ = -Δ u x₀ := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [iteratedFDeriv_neg_apply]
  rw [radialSecondDeriv_neg, radialDeriv_neg, hlap_neg] at h; linarith

/-- Radial differential inequality at a sphere minimizer for `-Δ u x₀ + ⟪B x₀, ∇ u x₀⟫ = 0`. -/
theorem radial_pde_ineq_of_isMinOn_sphere
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : ContDiffAt ℝ 2 u x₀)
    (hmin : IsMinOn u (sphere 0 r) x₀) (hpde : -Δ u x₀ + ⟪B x₀, gradient u x₀⟫_ℝ = 0) :
    radialSecondDeriv u x₀ + ((n : ℝ) - 1) / r * radialDeriv u x₀ -
      ⟪B x₀, ‖x₀‖⁻¹ • x₀⟫_ℝ * radialDeriv u x₀ ≤ 0 := by
  linarith [radial_laplacian_le_laplacian_of_isMinOn_sphere hr hx₀ hu hmin,
    inner_gradient_eq_of_isMinOn_sphere hr hx₀ (hu.differentiableAt (by decide)) hmin (B x₀)]

/-- Radial differential inequality at a sphere maximizer for `-Δ u x₀ + ⟪B x₀, ∇ u x₀⟫ = 0`. -/
theorem radial_pde_ineq_of_isMaxOn_sphere
    (hr : 0 < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : ContDiffAt ℝ 2 u x₀)
    (hmax : IsMaxOn u (sphere 0 r) x₀) (hpde : -Δ u x₀ + ⟪B x₀, gradient u x₀⟫_ℝ = 0) :
    0 ≤ radialSecondDeriv u x₀ + ((n : ℝ) - 1) / r * radialDeriv u x₀ -
      ⟪B x₀, ‖x₀‖⁻¹ • x₀⟫_ℝ * radialDeriv u x₀ := by
  linarith [laplacian_le_radial_laplacian_of_isMaxOn_sphere hr hx₀ hu hmax,
    inner_gradient_eq_of_isMaxOn_sphere hr hx₀ (hu.differentiableAt (by decide)) hmax (B x₀)]

end EuclideanSphereLaplacian

/-- If `u x₀ ≤ u (t • (‖x₀‖⁻¹ • x₀))` for `t ∈ Ioo a r`, then `radialDeriv u x₀ ≤ 0`. -/
theorem radialDeriv_nonpos_of_le_on_Ioo_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} {a r : ℝ} {x₀ : E}
    (hr : 0 < r) (har : a < r) (hx₀ : x₀ ∈ sphere 0 r) (hu : DifferentiableAt ℝ u x₀)
    (hle : ∀ t ∈ Set.Ioo a r, u x₀ ≤ u (t • (‖x₀‖⁻¹ • x₀))) : radialDeriv u x₀ ≤ 0 := by
  have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  have hpt : r • (‖x₀‖⁻¹ • x₀) = x₀ := by
    rw [← hnx, smul_smul, mul_inv_cancel₀ (hnx ▸ hr.ne'), one_smul]
  have hd : HasDerivWithinAt (fun t : ℝ ↦ u (t • (‖x₀‖⁻¹ • x₀))) (radialDeriv u x₀) (Set.Iic r) r :=
    by simpa [hnx] using (hasDerivAt_radialSlice hu (norm_pos_iff.mp (hnx ▸ hr))).hasDerivWithinAt
  have hloc : IsLocalMinOn (fun t : ℝ ↦ u (t • (‖x₀‖⁻¹ • x₀))) (Set.Iic r) r := by
    rw [IsLocalMinOn, IsMinFilter]
    have hmem : Set.Ioc a r ∈ 𝓝[≤] r := mem_nhdsWithin.mpr ⟨Set.Ioi a, isOpen_Ioi, har, fun _ h ↦ h⟩
    filter_upwards [hmem] with t ht
    rw [hpt]; rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp [hpt]
    · exact hle t ⟨ht.1, hlt⟩
  exact hloc.hasDerivWithinAt_Iic_nonpos hd

/-- If `u (t • (‖x₀‖⁻¹ • x₀)) ≤ u x₀` for `t ∈ Ioo r R`, then `radialDeriv u x₀ ≤ 0`. -/
theorem radialDeriv_nonpos_of_ge_on_Ioo_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : E → ℝ} {r R : ℝ} {x₀ : E}
    (hr : 0 < r) (hrR : r < R) (hx₀ : x₀ ∈ sphere 0 r) (hu : DifferentiableAt ℝ u x₀)
    (hge : ∀ t ∈ Set.Ioo r R, u (t • (‖x₀‖⁻¹ • x₀)) ≤ u x₀) : radialDeriv u x₀ ≤ 0 := by
  have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  have hpt : r • (‖x₀‖⁻¹ • x₀) = x₀ := by
    rw [← hnx, smul_smul, mul_inv_cancel₀ (hnx ▸ hr.ne'), one_smul]
  have hd : HasDerivWithinAt (fun t : ℝ ↦ u (t • (‖x₀‖⁻¹ • x₀))) (radialDeriv u x₀) (Set.Ici r) r :=
    by simpa [hnx] using (hasDerivAt_radialSlice hu (norm_pos_iff.mp (hnx ▸ hr))).hasDerivWithinAt
  have hloc : IsLocalMaxOn (fun t : ℝ ↦ u (t • (‖x₀‖⁻¹ • x₀))) (Set.Ici r) r := by
    rw [IsLocalMaxOn, IsMaxFilter]
    have hmem : Set.Ico r R ∈ 𝓝[≥] r :=
      mem_nhdsWithin.mpr ⟨Set.Iio R, isOpen_Iio, hrR, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    filter_upwards [hmem] with t ht
    rw [hpt]; rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [hpt]
    · exact hge t ⟨hlt, ht.2⟩
  exact hloc.hasDerivWithinAt_Ici_nonpos hd

end SphericalExtrema

/-! ### Section 3: One-Dimensional Viscosity Concavity and Convexity Criteria -/

section ViscosityConcavity

private lemma secant_le_of_forall_upper_touch {x y : ℝ} {g : ℝ → ℝ}
    (hxy : x < y) (hg : ContinuousOn g (Set.Icc x y))
    (htouch : ∀ s ∈ Set.Ioo x y, ∃ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ s ∧ φ s = g s ∧
      (∀ t ∈ Set.Icc x y, g t ≤ φ t) ∧ deriv (deriv φ) s ≤ 0)
    {s : ℝ} (hs : s ∈ Set.Icc x y) :
    ((y - s) / (y - x)) * g x + ((s - x) / (y - x)) * g y ≤ g s := by
  by_contra hlt; push Not at hlt
  set ℓ : ℝ → ℝ := fun t ↦ ((y - t) / (y - x)) * g x + ((t - x) / (y - x)) * g y
  have hxy_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
  have hℓx : ℓ x = g x := by simp [ℓ, div_self hxy_ne]
  have hℓy : ℓ y = g y := by simp [ℓ, div_self hxy_ne]
  have hs_mem : s ∈ Set.Ioo x y :=
    ⟨lt_of_le_of_ne hs.1 fun h ↦ by linarith [h ▸ hℓx],
      lt_of_le_of_ne hs.2 fun h ↦ by linarith [h ▸ hℓy]⟩
  set ε : ℝ := (ℓ s - g s) / (2 * (s - x) * (y - s))
  have hε : 0 < ε := by
    have := sub_pos.mpr hlt; have := sub_pos.mpr hs_mem.1; have := sub_pos.mpr hs_mem.2; positivity
  set F : ℝ → ℝ := fun t ↦ g t - ℓ t - ε * (t - x) * (t - y)
  have hℓ_cont : Continuous ℓ := by unfold ℓ; fun_prop
  have hq_cont : Continuous (fun t : ℝ ↦ ε * (t - x) * (t - y)) := by fun_prop
  have hF_cont : ContinuousOn F (Set.Icc x y) :=
    (hg.sub hℓ_cont.continuousOn).sub hq_cont.continuousOn
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨x, left_mem_Icc.mpr hxy.le⟩ hF_cont
  have hFs_neg : F s < 0 := by
    have hcalc : F s = -(ℓ s - g s) / 2 := by
      simp only [F, ε]
      field_simp [sub_ne_zero.mpr hs_mem.1.ne', sub_ne_zero.mpr hs_mem.2.ne']; ring
    linarith
  have hFs₀_neg : F s₀ < 0 := lt_of_le_of_lt (hs₀_min hs) hFs_neg
  have hs₀_Ioo : s₀ ∈ Set.Ioo x y :=
    ⟨lt_of_le_of_ne hs₀_mem.1 fun h ↦ by linarith [show F s₀ = 0 by simp [F, ← h, hℓx]],
      lt_of_le_of_ne hs₀_mem.2 fun h ↦ by linarith [show F s₀ = 0 by simp [F, h, hℓy]]⟩
  obtain ⟨φ, hφ_cd, hφ_eq, hφ_ge, hφ_d2⟩ := htouch s₀ hs₀_Ioo
  set ψ : ℝ → ℝ := fun t ↦ φ t - ℓ t - ε * (t - x) * (t - y)
  have hψ_cont : ContinuousAt ψ s₀ :=
    (hφ_cd.continuousAt.sub hℓ_cont.continuousAt).sub hq_cont.continuousAt
  have hψ_min : IsLocalMin ψ s₀ := by
    rw [IsLocalMin, IsMinFilter]; filter_upwards [Icc_mem_nhds hs₀_Ioo.1 hs₀_Ioo.2] with t ht
    have h1 : F s₀ ≤ F t := hs₀_min ht; have h2 := hφ_ge t ht
    simp only [ψ, F, hφ_eq] at h1 ⊢; linarith
  have hψ_d2_nonneg := TauCeti.deriv_deriv_nonneg_of_isLocalMin hψ_cont hψ_min
  set c₀ : ℝ := (y * g x - x * g y) / (y - x) + ε * x * y
  set c₁ : ℝ := (g y - g x) / (y - x) - ε * (x + y)
  have hquad : ∀ t : ℝ, ℓ t + ε * (t - x) * (t - y) = c₀ + c₁ * t + ε * t ^ 2 := fun t ↦ by
    simp only [ℓ, c₀, c₁]; field_simp [hxy_ne]; ring
  have hp_d1 : ∀ t, HasDerivAt (fun z : ℝ ↦ c₀ + c₁ * z + ε * z ^ 2) (c₁ + 2 * ε * t) t :=
    fun t ↦ by
      convert ((hasDerivAt_const t c₀).add ((hasDerivAt_id' t).const_mul c₁)).add
        ((hasDerivAt_pow 2 t).const_mul ε) using 1; ring
  have hp_d2 : HasDerivAt (fun t : ℝ ↦ c₁ + 2 * ε * t) (2 * ε) s₀ := by
    convert (hasDerivAt_const s₀ c₁).add ((hasDerivAt_id' s₀).const_mul (2 * ε)) using 1; ring
  have hψ_d1_ev : deriv ψ =ᶠ[𝓝 s₀] fun t ↦ deriv φ t - (c₁ + 2 * ε * t) := by
    filter_upwards [(hφ_cd.eventually (by decide)).mono fun t ht ↦
      ht.differentiableAt (by decide)] with t ht
    have hsub : ψ = fun z ↦ φ z - (c₀ + c₁ * z + ε * z ^ 2) := by
      ext z; simp only [ψ, ← hquad z]; ring
    rw [hsub]; exact (ht.hasDerivAt.sub (hp_d1 t)).deriv
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) s₀ := by
    have hf1 := (hφ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
    rw [show deriv φ = fun t ↦ fderiv ℝ φ t 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp s₀ hf1
  have hψ_d2_eq : deriv (deriv ψ) s₀ = deriv (deriv φ) s₀ - 2 * ε :=
    ((hφ'_diff.hasDerivAt.sub hp_d2).congr_of_eventuallyEq hψ_d1_ev).deriv
  linarith

/-- **One-dimensional viscosity concavity criterion.** If `g` is continuous on `Set.Icc a b` and
at every `s ∈ Set.Ioo a b` there is a `C²` upper touching function `φ` with `φ s = g s`, `g ≤ φ`
on `Set.Icc a b`, and `deriv (deriv φ) s ≤ 0`, then `ConcaveOn ℝ (Set.Icc a b) g`. -/
theorem concaveOn_Icc_of_forall_upper_touch {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (htouch : ∀ s ∈ Set.Ioo a b, ∃ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ s ∧ φ s = g s ∧
      (∀ t ∈ Set.Icc a b, g t ≤ φ t) ∧ deriv (deriv φ) s ≤ 0) :
    ConcaveOn ℝ (Set.Icc a b) g := by
  have hstep : ∀ {u v α β : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      0 ≤ α → 0 ≤ β → α + β = 1 → α * g u + β * g v ≤ g (α * u + β * v) := by
    intro u v α β hu hv huv hα hβ hαβ
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hdiff1 : α * u + β * v - u = β * (v - u) := by linear_combination u * hαβ
    have hdiff2 : v - (α * u + β * v) = α * (v - u) := by linear_combination -v * hαβ
    have hmem : α * u + β * v ∈ Set.Icc u v := ⟨by nlinarith [hdiff1], by nlinarith [hdiff2]⟩
    have hsec := secant_le_of_forall_upper_touch huv (hg.mono hsub)
      (fun s hs ↦ by
        obtain ⟨φ, h1, h2, h3, h4⟩ := htouch s ⟨lt_of_le_of_lt hu.1 hs.1, lt_of_lt_of_le hs.2 hv.2⟩
        exact ⟨φ, h1, h2, fun t ht ↦ h3 t (hsub ht), h4⟩) hmem
    have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
    rwa [hdiff2, hdiff1, mul_div_cancel_right₀ _ hne, mul_div_cancel_right₀ _ hne] at hsec
  refine ⟨convex_Icc a b, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hstep hx hy hxy hα hβ hαβ
  · rw [show α * x + β * x = x by linear_combination hαβ * x,
      show α * g x + β * g x = g x by linear_combination hαβ * g x]
  · simpa [add_comm] using hstep hy hx hyx hβ hα (by linarith)

/-- **One-dimensional viscosity convexity criterion.** Dual of `concaveOn_Icc_of_forall_upper_touch`
for `C²` lower touching functions with `0 ≤ deriv (deriv φ) s`. -/
theorem convexOn_Icc_of_forall_lower_touch {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (htouch : ∀ s ∈ Set.Ioo a b, ∃ φ : ℝ → ℝ, ContDiffAt ℝ 2 φ s ∧ φ s = g s ∧
      (∀ t ∈ Set.Icc a b, φ t ≤ g t) ∧ 0 ≤ deriv (deriv φ) s) :
    ConvexOn ℝ (Set.Icc a b) g := by
  have hconc : ConcaveOn ℝ (Set.Icc a b) (-g) := by
    refine concaveOn_Icc_of_forall_upper_touch hg.neg fun s hs ↦ ?_
    obtain ⟨φ, hcd, heq, hle, hd2⟩ := htouch s hs
    refine ⟨-φ, hcd.neg, by simp [heq], fun t ht ↦ neg_le_neg (hle t ht), ?_⟩
    have hd1 : deriv (-φ) = -deriv φ := by ext t; exact deriv.neg
    rw [hd1, deriv.neg]; exact neg_nonpos.mpr hd2
  simpa using hconc.neg

end ViscosityConcavity

/-! ### Section 4: Weighted Radial Envelopes and Generalized Hadamard Three-Spheres Bounds -/

section RadialEnvelopeDefs

/-- Integrating weight `t ^ (n - 1) * exp (∫ s in r_min..t, φ s)`. -/
def radialWeightPlus (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (n - 1) * Real.exp (∫ s in r_min..t, φ s)

/-- Integrating weight `t ^ (n - 1) * exp (-(∫ s in r_min..t, φ s))`. -/
def radialWeightMinus (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (n - 1) * Real.exp (-(∫ s in r_min..t, φ s))

/-- Stretched radial coordinate `∫ t in r..r_max, (radialWeightPlus n r_min φ t)⁻¹`. -/
def radialCoordMinus (n : ℕ) (r_min r_max : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in r..r_max, (radialWeightPlus n r_min φ t)⁻¹

/-- Stretched radial coordinate `∫ t in r..r_max, (radialWeightMinus n r_min φ t)⁻¹`. -/
def radialCoordPlus (n : ℕ) (r_min r_max : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in r..r_max, (radialWeightMinus n r_min φ t)⁻¹

/-- Spherical minimum envelope `sInf (u '' Metric.sphere 0 r)`. -/
def sphereMin {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) (r : ℝ) : ℝ :=
  sInf (u '' sphere (0 : E) r)

/-- Spherical maximum envelope `sSup (u '' Metric.sphere 0 r)`. -/
def sphereMax {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) (r : ℝ) : ℝ :=
  sSup (u '' sphere (0 : E) r)

/-- Defining formula for `radialWeightPlus`. -/
theorem radialWeightPlus_def (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    radialWeightPlus n r_min φ t = t ^ (n - 1) * Real.exp (∫ s in r_min..t, φ s) := by
  rw [radialWeightPlus]

/-- Defining formula for `radialWeightMinus`. -/
theorem radialWeightMinus_def (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    radialWeightMinus n r_min φ t = t ^ (n - 1) * Real.exp (-(∫ s in r_min..t, φ s)) := by
  rw [radialWeightMinus]

/-- Defining formula for `radialCoordMinus`. -/
theorem radialCoordMinus_def (n : ℕ) (r_min r_max : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    radialCoordMinus n r_min r_max φ r = ∫ t in r..r_max, (radialWeightPlus n r_min φ t)⁻¹ := by
  rw [radialCoordMinus]

/-- Defining formula for `radialCoordPlus`. -/
theorem radialCoordPlus_def (n : ℕ) (r_min r_max : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    radialCoordPlus n r_min r_max φ r = ∫ t in r..r_max, (radialWeightMinus n r_min φ t)⁻¹ := by
  rw [radialCoordPlus]

/-- Defining formula for `sphereMin`. -/
theorem sphereMin_def {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) (r : ℝ) :
    sphereMin u r = sInf (u '' sphere (0 : E) r) := by rw [sphereMin]

/-- Defining formula for `sphereMax`. -/
theorem sphereMax_def {E : Type*} [NormedAddCommGroup E] (u : E → ℝ) (r : ℝ) :
    sphereMax u r = sSup (u '' sphere (0 : E) r) := by rw [sphereMax]

@[simp] theorem radialWeightPlus_self (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) :
    radialWeightPlus n r_min φ r_min = r_min ^ (n - 1) := by simp [radialWeightPlus]

@[simp] theorem radialWeightMinus_self (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) :
    radialWeightMinus n r_min φ r_min = r_min ^ (n - 1) := by simp [radialWeightMinus]

@[simp] theorem radialCoordMinus_self (n : ℕ) (r_min r_max : ℝ) (φ : ℝ → ℝ) :
    radialCoordMinus n r_min r_max φ r_max = 0 := by simp [radialCoordMinus]

@[simp] theorem radialCoordPlus_self (n : ℕ) (r_min r_max : ℝ) (φ : ℝ → ℝ) :
    radialCoordPlus n r_min r_max φ r_max = 0 := by simp [radialCoordPlus]

/-- Positivity of `radialWeightPlus` for `t > 0`. -/
theorem radialWeightPlus_pos (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    0 < radialWeightPlus n r_min φ t := mul_pos (pow_pos ht _) (Real.exp_pos _)

/-- Positivity of `radialWeightMinus` for `t > 0`. -/
theorem radialWeightMinus_pos (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    0 < radialWeightMinus n r_min φ t := mul_pos (pow_pos ht _) (Real.exp_pos _)

/-- `radialWeightMinus` for `φ` coincides with `radialWeightPlus` for `-φ`. -/
theorem radialWeightMinus_eq_radialWeightPlus_neg (n : ℕ) (r_min : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    radialWeightMinus n r_min φ t = radialWeightPlus n r_min (-φ) t := by
  simp [radialWeightMinus, radialWeightPlus, intervalIntegral.integral_neg]

/-- `radialCoordPlus` for `φ` coincides with `radialCoordMinus` for `-φ`. -/
theorem radialCoordPlus_eq_radialCoordMinus_neg (n : ℕ) (r_min r_max : ℝ) (φ : ℝ → ℝ) (r : ℝ) :
    radialCoordPlus n r_min r_max φ r = radialCoordMinus n r_min r_max (-φ) r := by
  simp only [radialCoordPlus, radialCoordMinus, radialWeightMinus_eq_radialWeightPlus_neg]

end RadialEnvelopeDefs

section EnvelopeHelpers

private lemma intervalIntegrable_of_continuousOn_Icc {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) :
    IntervalIntegrable f MeasureTheory.volume c d :=
  (hf.mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable

private lemma sphere_nonempty_fin {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (sphere (0 : EuclideanSpace ℝ (Fin n)) r).Nonempty := by
  refine ⟨r • (EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩), ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _, mul_one]

private lemma sphere_subset_annulus {n : ℕ} {r_min r_max r : ℝ} (hr : r ∈ Set.Icc r_min r_max) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) r ⊆ {x | r_min ≤ ‖x‖ ∧ ‖x‖ ≤ r_max} :=
  fun _ hx ↦ by rw [mem_sphere_zero_iff_norm] at hx; exact ⟨hx ▸ hr.1, hx ▸ hr.2⟩

private lemma smul_unit_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {r₀ t : ℝ} (hr₀ : 0 < r₀) (ht : 0 < t) (hx₀ : x₀ ∈ sphere 0 r₀) :
    t • (‖x₀‖⁻¹ • x₀) ∈ sphere 0 t := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    norm_unit_radial hr₀ hx₀, mul_one]

private lemma sphereMin_eq_of_isMinOn {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ sphere 0 r) (hmin : IsMinOn u (sphere 0 r) x₀) :
    sphereMin u r = u x₀ :=
  IsLeast.csInf_eq ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

private lemma sphereMax_eq_of_isMaxOn {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ sphere 0 r) (hmax : IsMaxOn u (sphere 0 r) x₀) :
    sphereMax u r = u x₀ :=
  IsGreatest.csSup_eq ⟨⟨x₀, hx₀, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩

private lemma sphereMin_le_of_mem_sphere {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hu : ContinuousOn u (sphere 0 r)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere 0 r) :
    sphereMin u r ≤ u x :=
  csInf_le ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) r).image_of_continuousOn hu).bddBelow
    ⟨x, hx, rfl⟩

private lemma le_sphereMax_of_mem_sphere {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hu : ContinuousOn u (sphere 0 r)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere 0 r) :
    u x ≤ sphereMax u r :=
  le_csSup ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) r).image_of_continuousOn hu).bddAbove
    ⟨x, hx, rfl⟩

open scoped Pointwise in
private lemma sphereMax_eq_neg_sphereMin_neg {E : Type*} [NormedAddCommGroup E]
    (u : E → ℝ) (r : ℝ) : sphereMax u r = -sphereMin (-u) r := by
  rw [sphereMax_def, sphereMin_def]
  have himg : (-u) '' sphere (0 : E) r = -(u '' sphere (0 : E) r) := by
    ext y; simp [Set.mem_neg, neg_eq_iff_eq_neg]
  rw [himg, Real.sInf_neg, neg_neg]

private lemma isOpen_openAnnulus {n : ℕ} (r_min r_max : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | r_min < ‖x‖ ∧ ‖x‖ < r_max} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Continuity of `sphereMin u` on `[r_min, r_max]` when `u` is continuous on the closed annulus.
-/
theorem continuousOn_sphereMin {n : ℕ} (hn : 1 ≤ n) {r_min r_max : ℝ} (hr_min : 0 < r_min)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u {x | r_min ≤ ‖x‖ ∧ ‖x‖ ≤ r_max}) :
    ContinuousOn (sphereMin u) (Set.Icc r_min r_max) := by
  have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin n) | r_min ≤ ‖x‖ ∧ ‖x‖ ≤ r_max} :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r_max).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  rw [Metric.continuousOn_iff]; intro r₁ hr₁ ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hu) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun r₂ hr₂ hdist ↦ ?_⟩
  have hstep : ∀ a b : ℝ, a ∈ Set.Icc r_min r_max → b ∈ Set.Icc r_min r_max →
      |a - b| < δ → sphereMin u b ≤ sphereMin u a + ε / 2 := by
    intro a b ha hb hab
    have ha_pos : 0 < a := lt_of_lt_of_le hr_min ha.1
    have hb_pos : 0 < b := lt_of_lt_of_le hr_min hb.1
    obtain ⟨x, hx_sp, hx_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) a).exists_isMinOn
      (sphere_nonempty_fin hn ha_pos.le) (hu.mono (sphere_subset_annulus ha))
    set y : EuclideanSpace ℝ (Fin n) := (b / a) • x
    have hnx : ‖x‖ = a := mem_sphere_zero_iff_norm.mp hx_sp
    have hy_sp : y ∈ sphere 0 b := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hb_pos ha_pos), hnx, div_mul_cancel₀ _ ha_pos.ne']
    have hxy_dist : dist y x < δ := by
      rw [dist_eq_norm, show y - x = ((b - a) / a) • x by
        simp only [y]; rw [sub_div, div_self ha_pos.ne', sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ha_pos, hnx,
        div_mul_cancel₀ _ ha_pos.ne', abs_sub_comm]
      exact hab
    have huv : |u y - u x| < ε / 2 := by
      simpa [Real.dist_eq] using
        hδ_uc y (sphere_subset_annulus hb hy_sp) x (sphere_subset_annulus ha hx_sp) hxy_dist
    linarith [sphereMin_le_of_mem_sphere (hu.mono (sphere_subset_annulus hb)) hy_sp,
      sphereMin_eq_of_isMinOn hx_sp hx_min, (abs_lt.mp huv).2]
  rw [Real.dist_eq] at hdist ⊢; rw [abs_lt]
  exact ⟨by linarith [hstep r₂ r₁ hr₂ hr₁ hdist],
    by linarith [hstep r₁ r₂ hr₁ hr₂ (by rwa [abs_sub_comm])]⟩

/-- Continuity of `sphereMax u` on `[r_min, r_max]` when `u` is continuous on the closed annulus.
-/
theorem continuousOn_sphereMax {n : ℕ} (hn : 1 ≤ n) {r_min r_max : ℝ} (hr_min : 0 < r_min)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u {x | r_min ≤ ‖x‖ ∧ ‖x‖ ≤ r_max}) :
    ContinuousOn (sphereMax u) (Set.Icc r_min r_max) :=
  (continuousOn_sphereMin hn hr_min hu.neg).neg.congr fun r _ ↦ sphereMax_eq_neg_sphereMin_neg u r

private lemma continuousOn_radialWeightPlus (n : ℕ) {r_min r_max : ℝ} (hrm : r_min ≤ r_max)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc r_min r_max)) :
    ContinuousOn (radialWeightPlus n r_min ψ) (Set.Icc r_min r_max) :=
  (continuousOn_pow (n - 1)).mul
    (Set.uIcc_of_le hrm ▸ intervalIntegral.continuousOn_primitive_interval
      (Set.uIcc_of_le hrm ▸ hψ.integrableOn_Icc)).rexp

private lemma continuousOn_inv_radialWeightPlus (n : ℕ) {r_min r_max : ℝ}
    (hr_min : 0 < r_min) (hrm : r_min ≤ r_max) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc r_min r_max)) :
    ContinuousOn (fun t ↦ (radialWeightPlus n r_min ψ t)⁻¹) (Set.Icc r_min r_max) :=
  (continuousOn_radialWeightPlus n hrm hψ).inv₀ fun _ ht ↦
    (radialWeightPlus_pos n r_min ψ (lt_of_lt_of_le hr_min ht.1)).ne'

private lemma hasDerivAt_radialWeightPlus {n : ℕ} (hn : 1 ≤ n) {r_min r_max : ℝ}
    (hr_min : 0 < r_min) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc r_min r_max))
    {t : ℝ} (ht : t ∈ Set.Ioo r_min r_max) :
    HasDerivAt (radialWeightPlus n r_min ψ)
      ((((n : ℝ) - 1) / t + ψ t) * radialWeightPlus n r_min ψ t) t := by
  have ht_pos : 0 < t := lt_trans hr_min ht.1
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (n - 1)) (((n : ℝ) - 1) / t * t ^ (n - 1)) t := by
    convert hasDerivAt_pow (n - 1) t using 1
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [ht_pos.ne']; ring
  have hint := intervalIntegrable_of_continuousOn_Icc hψ (left_mem_Icc.mpr (ht.1.le.trans ht.2.le))
    (Set.Ioo_subset_Icc_self ht)
  have hmeas : StronglyMeasurableAtFilter ψ (𝓝 t) MeasureTheory.volume :=
    (hψ.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hint_d := intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hψ.continuousAt (Icc_mem_nhds ht.1 ht.2))
  rw [show radialWeightPlus n r_min ψ = fun x ↦ x ^ (n - 1) * Real.exp (∫ s in r_min..x, ψ s)
    from funext (radialWeightPlus_def n r_min ψ)]
  convert hpow.mul hint_d.exp using 1; dsimp only; ring

private lemma radialCoordMinus_sub (n : ℕ) {r_min r_max : ℝ} (hr_min : 0 < r_min)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc r_min r_max))
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Icc r_min r_max) (hr₂ : r₂ ∈ Set.Icc r_min r_max) :
    radialCoordMinus n r_min r_max ψ r₁ - radialCoordMinus n r_min r_max ψ r₂ =
      ∫ t in r₁..r₂, (radialWeightPlus n r_min ψ t)⁻¹ := by
  have hrm : r_min ≤ r_max := hr₁.1.trans hr₁.2
  have hcont := continuousOn_inv_radialWeightPlus n hr_min hrm hψ
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Icc hcont hr₁ hr₂)
    (intervalIntegrable_of_continuousOn_Icc hcont hr₂ (right_mem_Icc.mpr hrm))
  simp only [radialCoordMinus_def]; linarith

private lemma strictAntiOn_radialCoordMinus (n : ℕ) {r_min r_max : ℝ} (hr_min : 0 < r_min)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc r_min r_max)) :
    StrictAntiOn (radialCoordMinus n r_min r_max ψ) (Set.Icc r_min r_max) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hsub := radialCoordMinus_sub n hr_min hψ hr₁ hr₂
  have hpos := intervalIntegral.integral_pos hlt
    ((continuousOn_inv_radialWeightPlus n hr_min (hr₁.1.trans hr₁.2) hψ).mono
      (Set.Icc_subset_Icc hr₁.1 hr₂.2))
    (fun _ ht ↦ (inv_pos.mpr (radialWeightPlus_pos n r_min ψ
      (lt_of_lt_of_le hr_min (hr₁.1.trans ht.1.le)))).le)
    ⟨r₁, left_mem_Icc.mpr hlt.le,
      inv_pos.mpr (radialWeightPlus_pos n r_min ψ (lt_of_lt_of_le hr_min hr₁.1))⟩
  linarith

private lemma hasDerivWithinAt_radialCoordMinus (n : ℕ) {r_min r_max : ℝ}
    (hr_min : 0 < r_min) (hrm : r_min < r_max) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc r_min r_max)) {r : ℝ} (hr : r ∈ Set.Icc r_min r_max) :
    HasDerivWithinAt (radialCoordMinus n r_min r_max ψ)
      (-(radialWeightPlus n r_min ψ r)⁻¹) (Set.Icc r_min r_max) r := by
  have : Fact (r ∈ Set.Icc r_min r_max) := ⟨hr⟩
  have hcont := continuousOn_inv_radialWeightPlus n hr_min hrm.le hψ
  exact intervalIntegral.integral_hasDerivWithinAt_left
    (intervalIntegrable_of_continuousOn_Icc hcont hr (right_mem_Icc.mpr hrm.le))
    (hcont.stronglyMeasurableAtFilter_nhdsWithin isClosed_Icc.measurableSet r) (hcont r hr)

private lemma invFunOn_radialCoordMinus_props (n : ℕ) {r_min r_max : ℝ}
    (hr_min : 0 < r_min) (hrm : r_min < r_max) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc r_min r_max)) :
    let ρ := radialCoordMinus n r_min r_max ψ
    let invρ := Function.invFunOn ρ (Set.Icc r_min r_max)
    ρ '' Set.Icc r_min r_max = Set.Icc 0 (ρ r_min) ∧
    (∀ s ∈ Set.Icc 0 (ρ r_min), invρ s ∈ Set.Icc r_min r_max ∧ ρ (invρ s) = s) ∧
    (∀ r ∈ Set.Icc r_min r_max, invρ (ρ r) = r) ∧
    ContinuousOn invρ (Set.Icc 0 (ρ r_min)) ∧
    (∀ s ∈ Set.Ioo 0 (ρ r_min), invρ s ∈ Set.Ioo r_min r_max) := by
  intro ρ invρ
  have hanti := strictAntiOn_radialCoordMinus n hr_min hψ
  have hcont : ContinuousOn ρ (Set.Icc r_min r_max) :=
    Set.uIcc_of_le hrm.le ▸ intervalIntegral.continuousOn_primitive_interval_left
      (Set.uIcc_of_le hrm.le ▸
        (continuousOn_inv_radialWeightPlus n hr_min hrm.le hψ).integrableOn_Icc)
  have himg : ρ '' Set.Icc r_min r_max = Set.Icc 0 (ρ r_min) := by
    ext s
    refine ⟨?_, fun hs ↦ by simpa [ρ, radialCoordMinus_self] using
      intermediate_value_Icc' hrm.le hcont (by simpa [ρ, radialCoordMinus_self] using hs)⟩
    rintro ⟨r, hr, rfl⟩
    exact ⟨by simpa [ρ, radialCoordMinus_self] using
      hanti.antitoneOn hr (right_mem_Icc.mpr hrm.le) hr.2,
      hanti.antitoneOn (left_mem_Icc.mpr hrm.le) hr hr.1⟩
  have hright : ∀ s ∈ Set.Icc 0 (ρ r_min), invρ s ∈ Set.Icc r_min r_max ∧ ρ (invρ s) = s := by
    intro s hs; have hs' : s ∈ ρ '' Set.Icc r_min r_max := himg.symm ▸ hs
    exact ⟨Function.invFunOn_mem hs', Function.invFunOn_eq hs'⟩
  have hleft : ∀ r ∈ Set.Icc r_min r_max, invρ (ρ r) = r := fun r hr ↦
    hanti.injOn (hright _ (himg ▸ ⟨r, hr, rfl⟩)).1 hr (hright _ (himg ▸ ⟨r, hr, rfl⟩)).2
  have hcont_inv : ContinuousOn invρ (Set.Icc 0 (ρ r_min)) := by
    have : CompactSpace (Set.Icc r_min r_max) := isCompact_iff_compactSpace.mp isCompact_Icc
    let e : Set.Icc r_min r_max ≃ Set.Icc 0 (ρ r_min) :=
      { toFun := fun x ↦ ⟨ρ x.1, himg ▸ ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨invρ y.1, (hright y.1 y.2).1⟩
        left_inv := fun x ↦ Subtype.ext (hleft x.1 x.2)
        right_inv := fun y ↦ Subtype.ext (hright y.1 y.2).2 }
    have he_cont : Continuous e :=
      Continuous.subtype_mk (hcont.comp_continuous continuous_subtype_val fun x ↦ x.2) _
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (he_cont.homeoOfEquivCompactToT2).continuous_symm
  have hoo : ∀ s ∈ Set.Ioo 0 (ρ r_min), invρ s ∈ Set.Ioo r_min r_max := fun s hs ↦ by
    obtain ⟨hmem, heq⟩ := hright s (Set.Ioo_subset_Icc_self hs)
    refine ⟨lt_of_le_of_ne hmem.1 fun h ↦ by linarith [h ▸ heq, hs.2],
      lt_of_le_of_ne hmem.2 fun h ↦ ?_⟩
    have h0 : ρ r_max = 0 := radialCoordMinus_self n r_min r_max ψ
    linarith [h ▸ heq, hs.1]
  exact ⟨himg, hright, hleft, hcont_inv, hoo⟩

private lemma second_deriv_radialSlice_comp_inv {n : ℕ} (hn : 1 ≤ n)
    {r_min r_max : ℝ} (hr_min : 0 < r_min) (hrm : r_min < r_max)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc r_min r_max))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : ℝ} (hs : s ∈ Set.Ioo 0 (radialCoordMinus n r_min r_max ψ r_min))
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ sphere 0
      (Function.invFunOn (radialCoordMinus n r_min r_max ψ) (Set.Icc r_min r_max) s))
    (hu : ContDiffAt ℝ 2 u x₀) :
    let invρ := Function.invFunOn (radialCoordMinus n r_min r_max ψ) (Set.Icc r_min r_max)
    ContDiffAt ℝ 2 (fun t ↦ u (invρ t • (‖x₀‖⁻¹ • x₀))) s ∧
    deriv (deriv (fun t ↦ u (invρ t • (‖x₀‖⁻¹ • x₀)))) s =
      (radialWeightPlus n r_min ψ (invρ s)) ^ 2 *
        (radialSecondDeriv u x₀ + (((n : ℝ) - 1) / invρ s + ψ (invρ s)) * radialDeriv u x₀) := by
  intro invρ
  set ρ := radialCoordMinus n r_min r_max ψ; set W := radialWeightPlus n r_min ψ
  obtain ⟨_, hright, _, hcont_inv, hoo⟩ := invFunOn_radialCoordMinus_props n hr_min hrm hψ
  have hd1_all : ∀ t ∈ Set.Ioo 0 (ρ r_min), HasDerivAt invρ (-W (invρ t)) t := fun t ht ↦ by
    have hrt := hoo t ht
    have hρd := (hasDerivWithinAt_radialCoordMinus n hr_min hrm hψ
      (Set.Ioo_subset_Icc_self hrt)).hasDerivAt (Icc_mem_nhds hrt.1 hrt.2)
    have hne : -(W (invρ t))⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (radialWeightPlus_pos n r_min ψ (lt_trans hr_min hrt.1)).ne')
    have hev : ∀ᶠ z in 𝓝 t, ρ (invρ z) = z := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with z hz; exact (hright z hz).2
    simpa [inv_neg, inv_inv] using
      hρd.of_local_left_inverse (hcont_inv.continuousAt (Icc_mem_nhds ht.1 ht.2)) hne hev
  have hd2_all : ∀ t ∈ Set.Ioo 0 (ρ r_min),
      HasDerivAt (fun z ↦ -W (invρ z))
        ((((n : ℝ) - 1) / invρ t + ψ (invρ t)) * (W (invρ t)) ^ 2) t := fun t ht ↦ by
    have hcomp : HasDerivAt (fun z ↦ -W (invρ z))
        (-((((n : ℝ) - 1) / invρ t + ψ (invρ t)) * W (invρ t) * (-W (invρ t)))) t :=
      ((hasDerivAt_radialWeightPlus hn hr_min hψ (hoo t ht)).comp t (hd1_all t ht)).neg
    convert hcomp using 1; ring
  have hd2_at : HasDerivAt (deriv invρ)
      ((((n : ℝ) - 1) / invρ s + ψ (invρ s)) * (W (invρ s)) ^ 2) s :=
    (hd2_all s hs).congr_of_eventuallyEq <| by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht; exact (hd1_all t ht).deriv
  have hinv_cd : ContDiffAt ℝ 2 invρ s := by
    have hcd2_on : ContDiffOn ℝ 2 invρ (Set.Ioo 0 (ρ r_min)) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦ (hd1_all t ht).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (by decide), (?_ : ContDiffOn ℝ 1 (fun z ↦ -W (invρ z)) _).congr
          fun t ht ↦ (hd1_all t ht).deriv⟩
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦ (hd2_all t ht).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (by decide), ?_⟩
      rw [contDiffOn_zero]
      have hinv_c := hcont_inv.mono Set.Ioo_subset_Icc_self
      have hmaps : Set.MapsTo invρ (Set.Ioo 0 (ρ r_min)) (Set.Icc r_min r_max) :=
        fun t ht ↦ Set.Ioo_subset_Icc_self (hoo t ht)
      exact (((continuousOn_const.div hinv_c fun t ht ↦ (lt_trans hr_min (hoo t ht).1).ne').add
        (hψ.comp hinv_c hmaps)).mul
        (((continuousOn_radialWeightPlus n hrm.le hψ).comp hinv_c hmaps).pow 2)).congr
        fun t ht ↦ (hd2_all t ht).deriv
    exact hcd2_on.contDiffAt (Ioo_mem_nhds hs.1 hs.2)
  set r : ℝ := invρ s; have hr_pos : 0 < r := lt_trans hr_min (hoo s hs).1
  have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  have hx0_ne : x₀ ≠ 0 := norm_pos_iff.mp (hnx ▸ hr_pos)
  set f : ℝ → ℝ := fun t ↦ u (t • (‖x₀‖⁻¹ • x₀))
  have hf_cd : ContDiffAt ℝ 2 f r := by
    have hpt : r • (‖x₀‖⁻¹ • x₀) = x₀ := by simp [hnx, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    exact (hpt.symm ▸ hu).comp r (contDiff_id.smul contDiff_const).contDiffAt
  have hq_cd : ContDiffAt ℝ 2 (f ∘ invρ) s := hf_cd.comp s hinv_cd
  have hinv1 := hd1_all s hs
  have hq_d1_ev : deriv (f ∘ invρ) =ᶠ[𝓝 s] fun t ↦ deriv f (invρ t) * deriv invρ t := by
    filter_upwards [hinv1.continuousAt.tendsto.eventually
        ((hf_cd.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)),
      (hinv_cd.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)] with t hft hit
    exact (hft.hasDerivAt.comp t hit.hasDerivAt).deriv
  have hf1 : HasDerivAt f (radialDeriv u x₀) r := by
    simpa [f, hnx] using hasDerivAt_radialSlice (hu.differentiableAt (by decide)) hx0_ne
  have hf2 : HasDerivAt (deriv f) (radialSecondDeriv u x₀) r := by
    simpa [f, hnx] using hasDerivAt_radialSlice_deriv hu hx0_ne
  have hprod : HasDerivAt (fun t ↦ deriv f (invρ t) * deriv invρ t)
      (radialSecondDeriv u x₀ * (-W r) * (-W r) +
        radialDeriv u x₀ * ((((n : ℝ) - 1) / r + ψ r) * (W r) ^ 2)) s := by
    have hmul := (hf2.comp s hinv1).mul hd2_at
    change HasDerivAt (fun t ↦ deriv f (invρ t) * deriv invρ t) _ s at hmul
    convert hmul using 1; simp only [Function.comp_apply, hf1.deriv, hinv1.deriv, r]
  refine ⟨hq_cd, ?_⟩
  change deriv (deriv (f ∘ invρ)) s = _
  rw [(hprod.congr_of_eventuallyEq hq_d1_ev).deriv]; ring

private lemma concaveOn_sphereMin_of_drift_bound {n : ℕ} (hn : 1 ≤ n)
    {r_min r_max : ℝ} (hr_min : 0 < r_min) (hrm : r_min < r_max)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Set.Icc r_min r_max))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : ContinuousOn v {x | r_min ≤ ‖x‖ ∧ ‖x‖ ≤ r_max})
    (hv_cd : ContDiffOn ℝ 2 v {x | r_min < ‖x‖ ∧ ‖x‖ < r_max})
    (hstep : ∀ r ∈ Set.Ioo r_min r_max, ∀ x₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      IsMinOn v (sphere 0 r) x₀ →
      radialSecondDeriv v x₀ + (((n : ℝ) - 1) / r + ψ r) * radialDeriv v x₀ ≤ 0) :
    ConcaveOn ℝ (Set.Icc 0 (radialCoordMinus n r_min r_max ψ r_min))
      (fun s ↦ sphereMin v
        (Function.invFunOn (radialCoordMinus n r_min r_max ψ) (Set.Icc r_min r_max) s)) := by
  set ρ := radialCoordMinus n r_min r_max ψ; set invρ := Function.invFunOn ρ (Set.Icc r_min r_max)
  obtain ⟨_, hright, _, hcont_inv, hoo⟩ := invFunOn_radialCoordMinus_props n hr_min hrm hψ
  refine concaveOn_Icc_of_forall_upper_touch
    ((continuousOn_sphereMin hn hr_min hv_cont).comp hcont_inv fun s hs ↦ (hright s hs).1)
    fun s hs ↦ ?_
  set r : ℝ := invρ s; have hr_oo : r ∈ Set.Ioo r_min r_max := hoo s hs
  have hr_pos : 0 < r := lt_trans hr_min hr_oo.1
  obtain ⟨x₀, hx₀_sp, hx₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) r).exists_isMinOn
    (sphere_nonempty_fin hn hr_pos.le)
    (hv_cont.mono (sphere_subset_annulus (Set.Ioo_subset_Icc_self hr_oo)))
  have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀_sp
  have hv_at : ContDiffAt ℝ 2 v x₀ :=
    hv_cd.contDiffAt ((isOpen_openAnnulus r_min r_max).mem_nhds ⟨hnx ▸ hr_oo.1, hnx ▸ hr_oo.2⟩)
  obtain ⟨hq_cd, hq_d2⟩ := second_deriv_radialSlice_comp_inv hn hr_min hrm hψ hs hx₀_sp hv_at
  refine ⟨fun t ↦ v (invρ t • (‖x₀‖⁻¹ • x₀)), hq_cd, ?_, fun t ht ↦ ?_,
    hq_d2 ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hstep r hr_oo x₀ hx₀_sp hx₀_min)⟩
  · change v (r • (‖x₀‖⁻¹ • x₀)) = sphereMin v r
    have hpt : r • (‖x₀‖⁻¹ • x₀) = x₀ := by
      rw [← hnx, smul_smul, mul_inv_cancel₀ (hnx ▸ hr_pos.ne'), one_smul]
    rw [hpt, sphereMin_eq_of_isMinOn hx₀_sp hx₀_min]
  · have hrt := (hright t ht).1
    exact sphereMin_le_of_mem_sphere (hv_cont.mono (sphere_subset_annulus hrt))
      (smul_unit_mem_sphere hr_pos (lt_of_lt_of_le hr_min hrt.1) hx₀_sp)

private lemma tendsto_radialSlice_slope_div_coord (n : ℕ) {r_min r_max : ℝ}
    (hr_min : 0 < r_min) (hrm : r_min < r_max) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc r_min r_max))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Icc r_min r_max)
    {l : Filter ℝ} (hl : l ≤ 𝓝[Set.Icc r_min r_max \ {r₀}] r₀)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ sphere 0 r₀) (hu : DifferentiableAt ℝ u x₀) :
    Tendsto (fun r ↦ (u (r • (‖x₀‖⁻¹ • x₀)) - u x₀) /
        (radialCoordMinus n r_min r_max ψ r - radialCoordMinus n r_min r_max ψ r₀))
      l (𝓝 (-radialWeightPlus n r_min ψ r₀ * radialDeriv u x₀)) := by
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hr_min hr₀.1
  have hnx : ‖x₀‖ = r₀ := mem_sphere_zero_iff_norm.mp hx₀
  have hpt : r₀ • (‖x₀‖⁻¹ • x₀) = x₀ := by
    rw [← hnx, smul_smul, mul_inv_cancel₀ (hnx ▸ hr₀_pos.ne'), one_smul]
  have hl_ne : l ≤ 𝓝[≠] r₀ := hl.trans (nhdsWithin_mono r₀ fun _ h ↦ h.2)
  have hf_slope : Tendsto (fun r ↦ (u (r • (‖x₀‖⁻¹ • x₀)) - u x₀) / (r - r₀))
      l (𝓝 (radialDeriv u x₀)) := by
    have h0 : HasDerivAt (fun t : ℝ ↦ u (t • (‖x₀‖⁻¹ • x₀))) (radialDeriv u x₀) r₀ :=
      hnx ▸ hasDerivAt_radialSlice hu (norm_pos_iff.mp (hnx ▸ hr₀_pos))
    have h := (hasDerivAt_iff_tendsto_slope.mp h0).mono_left hl_ne
    rwa [show slope (fun t : ℝ ↦ u (t • (‖x₀‖⁻¹ • x₀))) r₀ =
      fun r ↦ (u (r • (‖x₀‖⁻¹ • x₀)) - u x₀) / (r - r₀) by ext r; simp [slope_def_field, hpt]] at h
  have hρ_slope : Tendsto
      (fun r ↦ (radialCoordMinus n r_min r_max ψ r - radialCoordMinus n r_min r_max ψ r₀) /
        (r - r₀)) l (𝓝 (-(radialWeightPlus n r_min ψ r₀)⁻¹)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_radialCoordMinus n hr_min hrm hψ hr₀)).mono_left hl
    rwa [show slope (radialCoordMinus n r_min r_max ψ) r₀ = fun r ↦
      (radialCoordMinus n r_min r_max ψ r - radialCoordMinus n r_min r_max ψ r₀) / (r - r₀)
      from funext fun r ↦ slope_def_field _ r₀ r] at h
  have hW_pos := radialWeightPlus_pos n r_min ψ hr₀_pos
  have hdiv := hf_slope.div hρ_slope (neg_ne_zero.mpr (inv_ne_zero hW_pos.ne'))
  rw [show radialDeriv u x₀ / -(radialWeightPlus n r_min ψ r₀)⁻¹ =
      -radialWeightPlus n r_min ψ r₀ * radialDeriv u x₀ by field_simp [hW_pos.ne']] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hl_ne self_mem_nhdsWithin] with r hr
  simp only [Pi.div_apply]; field_simp [sub_ne_zero.mpr hr]

private lemma secant_le_of_convexOn_lower_slice {n : ℕ} {r_min r_max : ℝ}
    (hr_min : 0 < r_min) (hrm : r_min < r_max) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc r_min r_max))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Icc 0 (radialCoordMinus n r_min r_max ψ r_min))
      (fun s ↦ M (Function.invFunOn (radialCoordMinus n r_min r_max ψ) (Set.Icc r_min r_max) s)))
    {r₀ r₁ r₂ : ℝ} (hr₀ : r_min ≤ r₀) (h01 : r₀ ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ r_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_sp : x₀ ∈ sphere 0 r₀) (hx₀_eq : M r₀ = u x₀)
    (hx₀_le : ∀ r ∈ Set.Icc r_min r_max, u (r • (‖x₀‖⁻¹ • x₀)) ≤ M r)
    (hx₀_diff : DifferentiableAt ℝ u x₀) :
    (M r₁ - M r₂) /
        (radialCoordMinus n r_min r_max ψ r₁ - radialCoordMinus n r_min r_max ψ r₂) ≤
      -radialWeightPlus n r_min ψ r₀ * radialDeriv u x₀ := by
  set ρ := radialCoordMinus n r_min r_max ψ; set invρ := Function.invFunOn ρ (Set.Icc r_min r_max)
  obtain ⟨himg, _, hleft, _, _⟩ := invFunOn_radialCoordMinus_props n hr_min hrm hψ
  have hantiρ := strictAntiOn_radialCoordMinus n hr_min hψ
  have hr₀m : r₀ ∈ Set.Icc r_min r_max := ⟨hr₀, h01.trans (h12.le.trans hr₂)⟩
  have hr₁m : r₁ ∈ Set.Icc r_min r_max := ⟨hr₀.trans h01, h12.le.trans hr₂⟩
  have hr₂m : r₂ ∈ Set.Icc r_min r_max := ⟨hr₀.trans (h01.trans h12.le), hr₂⟩
  have hs₂_lt_s₁ : ρ r₂ < ρ r₁ := hantiρ hr₁m hr₂m h12
  have hs₀m : ρ r₀ ∈ Set.Icc 0 (ρ r_min) := himg ▸ ⟨r₀, hr₀m, rfl⟩
  have hs₁m : ρ r₁ ∈ Set.Icc 0 (ρ r_min) := himg ▸ ⟨r₁, hr₁m, rfl⟩
  have hs₂m : ρ r₂ ∈ Set.Icc 0 (ρ r_min) := himg ▸ ⟨r₂, hr₂m, rfl⟩
  set h : ℝ → ℝ := fun s ↦ M (invρ s)
  have hval : ∀ r ∈ Set.Icc r_min r_max, h (ρ r) = M r := fun r hr ↦ by
    dsimp only [h, invρ, ρ]; rw [hleft r hr]
  have hl : 𝓝[>] r₀ ≤ 𝓝[Set.Icc r_min r_max \ {r₀}] r₀ := by
    rw [nhdsWithin_le_iff, mem_nhdsWithin]
    exact ⟨Set.Iio r_max, isOpen_Iio, lt_of_le_of_lt h01 (lt_of_lt_of_le h12 hr₂),
      fun _ ⟨h1, h2⟩ ↦ ⟨⟨hr₀.trans (le_of_lt h2), le_of_lt h1⟩, ne_of_gt h2⟩⟩
  have htend := (tendsto_radialSlice_slope_div_coord n hr_min hrm hψ hr₀m hl hx₀_sp hx₀_diff)
    |>.congr fun r ↦ by rw [← neg_sub (u x₀), ← neg_sub (ρ r₀), neg_div_neg_eq]
  refine ge_of_tendsto htend ?_
  have htop : Set.Ioo r₀ (if r₀ < r₁ then r₁ else r₂) ∈ 𝓝[>] r₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (if r₀ < r₁ then r₁ else r₂), isOpen_Iio, ?_, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
    split_ifs with hlt <;> [exact hlt; exact lt_of_le_of_lt h01 h12]
  filter_upwards [htop] with r hr
  have hrmem : r ∈ Set.Icc r_min r_max := ⟨hr₀.trans hr.1.le, by
    split_ifs at hr with hlt <;> [exact hr.2.le.trans (h12.le.trans hr₂); exact hr.2.le.trans hr₂]⟩
  have hρr_lt : ρ r < ρ r₀ := hantiρ hr₀m hrmem hr.1
  have hstep1 : (h (ρ r₁) - h (ρ r₂)) / (ρ r₁ - ρ r₂) ≤ (h (ρ r₀) - h (ρ r)) / (ρ r₀ - ρ r) := by
    by_cases h01_lt : r₀ < r₁
    · have hs1_lt_r : ρ r₁ < ρ r := hantiρ hrmem hr₁m (by simpa [h01_lt] using hr.2)
      exact (hconv.slope_mono_adjacent hs₂m (himg ▸ ⟨r, hrmem, rfl⟩) hs₂_lt_s₁ hs1_lt_r).trans
        (hconv.slope_mono_adjacent hs₁m hs₀m hs1_lt_r hρr_lt)
    · have h01_eq : r₀ = r₁ := le_antisymm h01 (not_lt.mp h01_lt)
      have hs2_lt_r : ρ r₂ < ρ r := hantiρ hrmem hr₂m (by simpa [h01_lt] using hr.2)
      simpa [h01_eq] using hconv.secant_mono_aux3 hs₂m hs₀m hs2_lt_r hρr_lt
  rw [hval r₁ hr₁m, hval r₂ hr₂m, hval r₀ hr₀m, hval r hrmem, hx₀_eq] at hstep1
  exact hstep1.trans (div_le_div_of_nonneg_right
    (sub_le_sub_left (hx₀_le r hrmem) (u x₀)) (sub_pos.mpr hρr_lt).le)

private lemma integral_const_mul_inv_pow {n : ℕ} (hn : 3 ≤ n) (C r₀ : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    ∫ t in r₁..r₂, C * r₀ ^ (n - 1) * (t ^ (n - 1))⁻¹ =
      (C / ((n : ℝ) - 2)) * r₀ ^ (n - 1) * (1 / r₁ ^ (n - 2) - 1 / r₂ ^ (n - 2)) := by
  let m : ℕ := n - 2
  have hm_cast : (m : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hm_succ : n - 1 = m + 1 := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set F : ℝ → ℝ := fun t ↦ -((t ^ m)⁻¹) / (m : ℝ)
  have hFd : ∀ t ∈ Set.uIcc r₁ r₂, HasDerivAt F ((t ^ (n - 1))⁻¹) t := fun t ht ↦ by
    rw [Set.uIcc_of_le h12] at ht; have ht_pos : 0 < t := lt_of_lt_of_le hr₁ ht.1
    convert ((hasDerivAt_pow m t).inv (pow_ne_zero m ht_pos.ne')).neg.div_const (m : ℝ) using 1
    have hpow_split : t ^ m = t ^ (m - 1) * t := by
      cases h : m with | zero => omega | succ k => simp [pow_succ]
    rw [hm_succ, pow_succ, hpow_split]; field_simp [ht_pos.ne', hm_ne]
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (n - 1))⁻¹) (Set.Icc r₁ r₂) :=
    (continuousOn_pow (n - 1)).inv₀ fun _ ht ↦ pow_ne_zero _ (lt_of_lt_of_le hr₁ ht.1).ne'
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
    (intervalIntegrable_of_continuousOn_Icc hcont (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12))]
  simp only [F, hm_cast, one_div]; ring

private lemma integral_phi_split_le {r_min r_max : ℝ} {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc r_min r_max))
    (hφ_nonneg : ∀ t ∈ Set.Icc r_min r_max, 0 ≤ φ t)
    {r₀ t r₂ : ℝ} (hr₀ : r_min ≤ r₀) (h0t : r₀ ≤ t) (ht2 : t ≤ r₂) (hr₂ : r₂ ≤ r_max) :
    (∫ s in r_min..t, φ s) - (∫ s in r_min..r₀, φ s) ≤ ∫ s in r₀..r₂, φ s := by
  have hr₀m : r₀ ∈ Set.Icc r_min r_max := ⟨hr₀, h0t.trans (ht2.trans hr₂)⟩
  have htm : t ∈ Set.Icc r_min r_max := ⟨hr₀.trans h0t, ht2.trans hr₂⟩
  have hr₂m : r₂ ∈ Set.Icc r_min r_max := ⟨hr₀.trans (h0t.trans ht2), hr₂⟩
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Icc hφ_cont (left_mem_Icc.mpr (hr₀.trans hr₀m.2)) hr₀m)
    (intervalIntegrable_of_continuousOn_Icc hφ_cont hr₀m htm)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Icc hφ_cont hr₀m htm)
    (intervalIntegrable_of_continuousOn_Icc hφ_cont htm hr₂m)
  have htail : 0 ≤ ∫ s in t..r₂, φ s :=
    intervalIntegral.integral_nonneg ht2 fun _ hs ↦
      hφ_nonneg _ ⟨hr₀.trans (h0t.trans hs.1), hs.2.trans hr₂⟩
  linarith

private lemma radialDeriv_nonpos_of_antitone_sphereMin {n : ℕ} {r_min r_max : ℝ}
    (hr_min : 0 < r_min) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u {x | r_min ≤ ‖x‖ ∧ ‖x‖ ≤ r_max})
    (hanti : AntitoneOn (sphereMin u) (Set.Icc r_min r_max))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioc r_min r_max) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀_sp : x₀ ∈ sphere 0 r₀) (hx₀_min : IsMinOn u (sphere 0 r₀) x₀)
    (hx₀_diff : DifferentiableAt ℝ u x₀) : radialDeriv u x₀ ≤ 0 := by
  have hr₀_pos : 0 < r₀ := lt_trans hr_min hr₀.1
  refine radialDeriv_nonpos_of_le_on_Ioo_left hr₀_pos hr₀.1 hx₀_sp hx₀_diff fun t ht ↦ ?_
  have ht_mem : t ∈ Set.Icc r_min r_max := ⟨ht.1.le, ht.2.le.trans hr₀.2⟩
  linarith [sphereMin_eq_of_isMinOn hx₀_sp hx₀_min,
    hanti ht_mem (Set.Ioc_subset_Icc_self hr₀) ht.2.le,
    sphereMin_le_of_mem_sphere (hu_cont.mono (sphere_subset_annulus ht_mem))
      (smul_unit_mem_sphere hr₀_pos (lt_trans hr_min ht.1) hx₀_sp)]

private lemma radialDeriv_nonpos_of_antitone_sphereMax {n : ℕ} {r_min r_max : ℝ}
    (hr_min : 0 < r_min) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u {x | r_min ≤ ‖x‖ ∧ ‖x‖ ≤ r_max})
    (hanti : AntitoneOn (sphereMax u) (Set.Icc r_min r_max))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ico r_min r_max) {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀_sp : y₀ ∈ sphere 0 r₀) (hy₀_max : IsMaxOn u (sphere 0 r₀) y₀)
    (hy₀_diff : DifferentiableAt ℝ u y₀) : radialDeriv u y₀ ≤ 0 := by
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hr_min hr₀.1
  refine radialDeriv_nonpos_of_ge_on_Ioo_right hr₀_pos hr₀.2 hy₀_sp hy₀_diff fun t ht ↦ ?_
  have ht_mem : t ∈ Set.Icc r_min r_max := ⟨hr₀.1.trans ht.1.le, ht.2.le⟩
  linarith [le_sphereMax_of_mem_sphere (hu_cont.mono (sphere_subset_annulus ht_mem))
      (smul_unit_mem_sphere hr₀_pos (lt_trans hr₀_pos ht.1) hy₀_sp),
    hanti (Set.Ico_subset_Icc_self hr₀) ht_mem ht.1.le,
    sphereMax_eq_of_isMaxOn hy₀_sp hy₀_max]

end EnvelopeHelpers

/-! ### Main Weighted Radial Envelope Theorems -/

section WeightedRadialEnvelope

variable {n : ℕ} {r_min r_max : ℝ} {φ : ℝ → ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ} {B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hr_min : 0 < r_min) (hrm : r_min < r_max)
  (hφ_cont : ContinuousOn φ (Set.Icc r_min r_max))
  (hu_cont : ContinuousOn u {x | r_min ≤ ‖x‖ ∧ ‖x‖ ≤ r_max})
  (hu_cd : ContDiffOn ℝ 2 u {x | r_min < ‖x‖ ∧ ‖x‖ < r_max})
  (hpde : ∀ x, r_min < ‖x‖ → ‖x‖ < r_max → -Δ u x + ⟪B x, gradient u x⟫_ℝ = 0)
  (hB : ∀ x, r_min < ‖x‖ → ‖x‖ < r_max → ‖B x‖ ≤ φ ‖x‖)

include hr_min hrm hφ_cont hu_cont hu_cd hpde hB

/-- **Concavity of the spherical minimum envelope in `radialCoordMinus`.** -/
theorem concaveOn_sphereMin_comp_radialCoordMinusInv (hn : 1 ≤ n)
    (hanti : AntitoneOn (sphereMin u) (Set.Icc r_min r_max)) :
    ConcaveOn ℝ (Set.Icc 0 (radialCoordMinus n r_min r_max φ r_min))
      (fun s ↦ sphereMin u
        (Function.invFunOn (radialCoordMinus n r_min r_max φ) (Set.Icc r_min r_max) s)) := by
  refine concaveOn_sphereMin_of_drift_bound hn hr_min hrm hφ_cont hu_cont hu_cd
    fun r hr x₀ hx₀ hmin ↦ ?_
  have hr_pos : 0 < r := lt_trans hr_min hr.1
  have hnx : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  have hu_at : ContDiffAt ℝ 2 u x₀ :=
    hu_cd.contDiffAt ((isOpen_openAnnulus r_min r_max).mem_nhds ⟨hnx ▸ hr.1, hnx ▸ hr.2⟩)
  have hrad := radialDeriv_nonpos_of_antitone_sphereMin hr_min hu_cont hanti ⟨hr.1, hr.2.le⟩
    hx₀ hmin (hu_at.differentiableAt (by decide))
  have hp := radial_pde_ineq_of_isMinOn_sphere hr_pos hx₀ hu_at hmin
    (hpde x₀ (hnx ▸ hr.1) (hnx ▸ hr.2))
  have hcs := abs_real_inner_le_norm (B x₀) (‖x₀‖⁻¹ • x₀)
  rw [norm_unit_radial hr_pos hx₀, mul_one] at hcs
  have hinner : -φ r ≤ ⟪B x₀, ‖x₀‖⁻¹ • x₀⟫_ℝ := by
    have hBr : ‖B x₀‖ ≤ φ r := hnx ▸ hB x₀ (hnx ▸ hr.1) (hnx ▸ hr.2)
    linarith [(abs_le.mp hcs).1]
  have hdrift := mul_le_mul_of_nonpos_right hinner hrad
  linarith [show radialSecondDeriv u x₀ + (((n : ℝ) - 1) / r + φ r) * radialDeriv u x₀ =
    radialSecondDeriv u x₀ + ((n : ℝ) - 1) / r * radialDeriv u x₀ + φ r * radialDeriv u x₀ by ring]

/-- **Convexity of the spherical maximum envelope in `radialCoordPlus`.** -/
theorem convexOn_sphereMax_comp_radialCoordPlusInv (hn : 1 ≤ n)
    (hanti : AntitoneOn (sphereMax u) (Set.Icc r_min r_max)) :
    ConvexOn ℝ (Set.Icc 0 (radialCoordPlus n r_min r_max φ r_min))
      (fun s ↦ sphereMax u
        (Function.invFunOn (radialCoordPlus n r_min r_max φ) (Set.Icc r_min r_max) s)) := by
  rw [show radialCoordPlus n r_min r_max φ = radialCoordMinus n r_min r_max (-φ) from
    funext (radialCoordPlus_eq_radialCoordMinus_neg n r_min r_max φ)]
  have hconc := concaveOn_sphereMin_of_drift_bound hn hr_min hrm hφ_cont.neg hu_cont.neg hu_cd.neg
    fun r hr y₀ hy₀ hmin ↦ ?_
  · have hconv : ConvexOn ℝ (Set.Icc 0 (radialCoordMinus n r_min r_max (-φ) r_min))
        (fun s ↦ -sphereMin (-u)
          (Function.invFunOn (radialCoordMinus n r_min r_max (-φ)) (Set.Icc r_min r_max) s)) :=
      hconc.neg
    simpa [sphereMax_eq_neg_sphereMin_neg] using hconv
  have hr_pos : 0 < r := lt_trans hr_min hr.1
  have hny : ‖y₀‖ = r := mem_sphere_zero_iff_norm.mp hy₀
  have hy_max : IsMaxOn u (sphere 0 r) y₀ := by simpa using hmin.neg
  have hu_at : ContDiffAt ℝ 2 u y₀ :=
    hu_cd.contDiffAt ((isOpen_openAnnulus r_min r_max).mem_nhds ⟨hny ▸ hr.1, hny ▸ hr.2⟩)
  have hrad := radialDeriv_nonpos_of_antitone_sphereMax hr_min hu_cont hanti ⟨hr.1.le, hr.2⟩
    hy₀ hy_max (hu_at.differentiableAt (by decide))
  have hp := radial_pde_ineq_of_isMaxOn_sphere hr_pos hy₀ hu_at hy_max
    (hpde y₀ (hny ▸ hr.1) (hny ▸ hr.2))
  have hcs := real_inner_le_norm (B y₀) (‖y₀‖⁻¹ • y₀)
  rw [norm_unit_radial hr_pos hy₀, mul_one] at hcs
  have hdrift := mul_le_mul_of_nonpos_right
    (hcs.trans (hny ▸ hB y₀ (hny ▸ hr.1) (hny ▸ hr.2))) hrad
  rw [radialSecondDeriv_neg, radialDeriv_neg, Pi.neg_apply]
  linarith [show -radialSecondDeriv u y₀ + (((n : ℝ) - 1) / r + -φ r) * -radialDeriv u y₀ =
    -(radialSecondDeriv u y₀ + ((n : ℝ) - 1) / r * radialDeriv u y₀ - φ r * radialDeriv u y₀)
    by ring]

/-- Signed stretched-coordinate decay bound for `sphereMin u`, valid for all
`r_min ≤ r₀ ≤ r₁ ≤ r₂ ≤ r_max`. -/
theorem sphereMin_sub_ge_radialWeightPlus_mul_neg_radialDeriv (hn : 1 ≤ n)
    (hanti : AntitoneOn (sphereMin u) (Set.Icc r_min r_max))
    {r₀ r₁ r₂ : ℝ} (hr₀ : r_min ≤ r₀) (h01 : r₀ ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ r_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_sp : x₀ ∈ sphere 0 r₀)
    (hx₀_min : IsMinOn u (sphere 0 r₀) x₀) (hx₀_diff : DifferentiableAt ℝ u x₀) :
    radialWeightPlus n r_min φ r₀ * (-radialDeriv u x₀) *
        (radialCoordMinus n r_min r_max φ r₁ - radialCoordMinus n r_min r_max φ r₂) ≤
      sphereMin u r₁ - sphereMin u r₂ := by
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · simp
  have hconc := concaveOn_sphereMin_comp_radialCoordMinusInv hr_min hrm hφ_cont hu_cont hu_cd
    hpde hB hn hanti
  have hslope := secant_le_of_convexOn_lower_slice hr_min hrm hφ_cont (u := -u)
    (M := fun r ↦ -sphereMin u r) hconc.neg hr₀ h01 h12_lt hr₂ hx₀_sp
    (by simp [sphereMin_eq_of_isMinOn hx₀_sp hx₀_min])
    (fun r hr ↦ neg_le_neg (sphereMin_le_of_mem_sphere (hu_cont.mono (sphere_subset_annulus hr))
      (smul_unit_mem_sphere (lt_of_lt_of_le hr_min hr₀) (lt_of_lt_of_le hr_min hr.1) hx₀_sp)))
    hx₀_diff.neg
  have hpos : 0 < radialCoordMinus n r_min r_max φ r₁ - radialCoordMinus n r_min r_max φ r₂ :=
    sub_pos.mpr (strictAntiOn_radialCoordMinus n hr_min hφ_cont
      ⟨hr₀.trans h01, h12_lt.le.trans hr₂⟩ ⟨hr₀.trans (h01.trans h12_lt.le), hr₂⟩ h12_lt)
  rw [radialDeriv_neg, div_le_iff₀ hpos] at hslope; linarith

/-- Stretched-coordinate decay inequality for `sphereMin u` using `|radialDeriv u x₀|`, for
`r_min < r₀ ≤ r₁ ≤ r₂ ≤ r_max`. -/
theorem sphereMin_sub_ge_radialWeightPlus_mul_abs_radialDeriv (hn : 1 ≤ n)
    (hanti : AntitoneOn (sphereMin u) (Set.Icc r_min r_max))
    {r₀ r₁ r₂ : ℝ} (hr₀ : r_min < r₀) (h01 : r₀ ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ r_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_sp : x₀ ∈ sphere 0 r₀)
    (hx₀_min : IsMinOn u (sphere 0 r₀) x₀) :
    radialWeightPlus n r_min φ r₀ * |radialDeriv u x₀| *
        (radialCoordMinus n r_min r_max φ r₁ - radialCoordMinus n r_min r_max φ r₂) ≤
      sphereMin u r₁ - sphereMin u r₂ := by
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · simp
  have hr₀_lt_max : r₀ < r_max := lt_of_le_of_lt h01 (lt_of_lt_of_le h12_lt hr₂)
  have hnx : ‖x₀‖ = r₀ := mem_sphere_zero_iff_norm.mp hx₀_sp
  have hx₀_diff : DifferentiableAt ℝ u x₀ :=
    (hu_cd.contDiffAt ((isOpen_openAnnulus r_min r_max).mem_nhds
      ⟨hnx ▸ hr₀, hnx ▸ hr₀_lt_max⟩)).differentiableAt (by decide)
  rw [abs_of_nonpos (radialDeriv_nonpos_of_antitone_sphereMin hr_min hu_cont hanti
    ⟨hr₀, hr₀_lt_max.le⟩ hx₀_sp hx₀_min hx₀_diff)]
  exact sphereMin_sub_ge_radialWeightPlus_mul_neg_radialDeriv hr_min hrm hφ_cont hu_cont hu_cd
    hpde hB hn hanti hr₀.le h01 h12 hr₂ hx₀_sp hx₀_min hx₀_diff

/-- **Quantitative decay inequality for `sphereMin u` (natural-power form).** -/
theorem sphereMin_sub_ge_exp_div_pow (hn : 3 ≤ n)
    (hφ_nonneg : ∀ t ∈ Set.Icc r_min r_max, 0 ≤ φ t)
    (hanti : AntitoneOn (sphereMin u) (Set.Icc r_min r_max))
    {r₀ r₁ r₂ : ℝ} (hr₀ : r_min < r₀) (h01 : r₀ ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ r_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_sp : x₀ ∈ sphere 0 r₀)
    (hx₀_min : IsMinOn u (sphere 0 r₀) x₀) :
    (Real.exp (-(∫ s in r₀..r₂, φ s)) / ((n : ℝ) - 2)) * |radialDeriv u x₀| * r₀ ^ (n - 1) *
        (1 / r₁ ^ (n - 2) - 1 / r₂ ^ (n - 2)) ≤
      sphereMin u r₁ - sphereMin u r₂ := by
  have h1 := sphereMin_sub_ge_radialWeightPlus_mul_abs_radialDeriv hr_min hrm hφ_cont hu_cont hu_cd
    hpde hB (by omega) hanti hr₀ h01 h12 hr₂ hx₀_sp hx₀_min
  have hr₁m : r₁ ∈ Set.Icc r_min r_max := ⟨hr₀.le.trans h01, h12.trans hr₂⟩
  have hr₂m : r₂ ∈ Set.Icc r_min r_max := ⟨hr₀.le.trans (h01.trans h12), hr₂⟩
  have hcoord : (Real.exp (-(∫ s in r₀..r₂, φ s)) / ((n : ℝ) - 2)) * r₀ ^ (n - 1) *
        (1 / r₁ ^ (n - 2) - 1 / r₂ ^ (n - 2)) ≤
      radialWeightPlus n r_min φ r₀ *
        (radialCoordMinus n r_min r_max φ r₁ - radialCoordMinus n r_min r_max φ r₂) := by
    rw [radialCoordMinus_sub n hr_min hφ_cont hr₁m hr₂m, ← intervalIntegral.integral_const_mul,
      ← integral_const_mul_inv_pow hn _ r₀ (lt_of_lt_of_le hr_min hr₁m.1) h12]
    refine intervalIntegral.integral_mono_on h12
      ((intervalIntegrable_of_continuousOn_Icc ((continuousOn_pow (n - 1)).inv₀ fun _ ht ↦
        pow_ne_zero _ (lt_of_lt_of_le hr_min (hr₁m.1.trans ht.1)).ne')
        (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)).const_mul _)
      ((intervalIntegrable_of_continuousOn_Icc
        (continuousOn_inv_radialWeightPlus n hr_min hrm.le hφ_cont) hr₁m hr₂m).const_mul _)
      fun t ht ↦ ?_
    have hexp : Real.exp (-(∫ s in r₀..r₂, φ s)) ≤
        Real.exp (∫ s in r_min..r₀, φ s) * (Real.exp (∫ s in r_min..t, φ s))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith [integral_phi_split_le hφ_cont hφ_nonneg hr₀.le (h01.trans ht.1) ht.2 hr₂])
    have hpos : 0 ≤ r₀ ^ (n - 1) * (t ^ (n - 1))⁻¹ := by
      have := lt_trans hr_min hr₀; have := lt_of_lt_of_le hr_min (hr₁m.1.trans ht.1); positivity
    rw [radialWeightPlus_def, radialWeightPlus_def, mul_inv]
    linarith [mul_le_mul_of_nonneg_right hexp hpos]
  linarith [mul_le_mul_of_nonneg_left hcoord (abs_nonneg (radialDeriv u x₀))]

/-- **Quantitative decay inequality for `sphereMin u` (integer-power form).** -/
theorem sphereMin_sub_ge_exp_div_zpow (hn : 3 ≤ n)
    (hφ_nonneg : ∀ t ∈ Set.Icc r_min r_max, 0 ≤ φ t)
    (hanti : AntitoneOn (sphereMin u) (Set.Icc r_min r_max))
    {r₀ r₁ r₂ : ℝ} (hr₀ : r_min < r₀) (h01 : r₀ ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ r_max)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀_sp : x₀ ∈ sphere 0 r₀)
    (hx₀_min : IsMinOn u (sphere 0 r₀) x₀) :
    (Real.exp (-(∫ s in r₀..r₂, φ s)) / ((n : ℝ) - 2)) * |radialDeriv u x₀| * r₀ ^ (n - 1) *
        (r₁ ^ (2 - (n : ℤ)) - r₂ ^ (2 - (n : ℤ))) ≤
      sphereMin u r₁ - sphereMin u r₂ := by
  have hz : ∀ r : ℝ, r ^ (2 - (n : ℤ)) = 1 / r ^ (n - 2) := fun r ↦ by
    rw [show (2 : ℤ) - (n : ℤ) = -((n - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  rw [hz r₁, hz r₂]
  exact sphereMin_sub_ge_exp_div_pow hr_min hrm hφ_cont hu_cont hu_cd hpde hB hn hφ_nonneg hanti
    hr₀ h01 h12 hr₂ hx₀_sp hx₀_min

/-- Signed weighted derivative comparison for sphere maximizers (`r_min ≤ r₁ < r₂ ≤ r_max`). -/
theorem radialWeightMinus_mul_neg_radialDeriv_le (hn : 1 ≤ n)
    (hanti : AntitoneOn (sphereMax u) (Set.Icc r_min r_max))
    {r₁ r₂ : ℝ} (hr₁ : r_min ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ ≤ r_max)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (hy₁_sp : y₁ ∈ sphere 0 r₁)
    (hy₁_max : IsMaxOn u (sphere 0 r₁) y₁) (hy₁_diff : DifferentiableAt ℝ u y₁)
    (hy₂_sp : y₂ ∈ sphere 0 r₂) (hy₂_max : IsMaxOn u (sphere 0 r₂) y₂)
    (hy₂_diff : DifferentiableAt ℝ u y₂) :
    radialWeightMinus n r_min φ r₂ * (-radialDeriv u y₂) ≤
      radialWeightMinus n r_min φ r₁ * (-radialDeriv u y₁) := by
  have hconv := convexOn_sphereMax_comp_radialCoordPlusInv hr_min hrm hφ_cont hu_cont hu_cd
    hpde hB hn hanti
  rw [show radialCoordPlus n r_min r_max φ = radialCoordMinus n r_min r_max (-φ) from
    funext (radialCoordPlus_eq_radialCoordMinus_neg n r_min r_max φ)] at hconv
  have hupper := secant_le_of_convexOn_lower_slice hr_min hrm hφ_cont.neg hconv hr₁ le_rfl h12 hr₂
    hy₁_sp (sphereMax_eq_of_isMaxOn hy₁_sp hy₁_max)
    (fun r hr ↦ le_sphereMax_of_mem_sphere (hu_cont.mono (sphere_subset_annulus hr))
      (smul_unit_mem_sphere (lt_of_lt_of_le hr_min hr₁) (lt_of_lt_of_le hr_min hr.1) hy₁_sp))
    hy₁_diff
  set ρ := radialCoordMinus n r_min r_max (-φ)
  set invρ := Function.invFunOn ρ (Set.Icc r_min r_max)
  obtain ⟨himg, _, hleft, _, _⟩ := invFunOn_radialCoordMinus_props n hr_min hrm hφ_cont.neg
  have hantiρ := strictAntiOn_radialCoordMinus n hr_min hφ_cont.neg
  have hr₁m : r₁ ∈ Set.Icc r_min r_max := ⟨hr₁, h12.le.trans hr₂⟩
  have hr₂m : r₂ ∈ Set.Icc r_min r_max := ⟨hr₁.trans h12.le, hr₂⟩
  have hlower : -radialWeightPlus n r_min (-φ) r₂ * radialDeriv u y₂ ≤
      (sphereMax u r₁ - sphereMax u r₂) / (ρ r₁ - ρ r₂) := by
    have hl : 𝓝[<] r₂ ≤ 𝓝[Set.Icc r_min r_max \ {r₂}] r₂ := by
      rw [nhdsWithin_le_iff, mem_nhdsWithin]
      exact ⟨Set.Ioi r_min, isOpen_Ioi, lt_of_le_of_lt hr₁ h12,
        fun _ ⟨h1, h2⟩ ↦ ⟨⟨le_of_lt h1, (le_of_lt h2).trans hr₂⟩, ne_of_lt h2⟩⟩
    refine le_of_tendsto (tendsto_radialSlice_slope_div_coord n hr_min hrm hφ_cont.neg hr₂m hl
      hy₂_sp hy₂_diff) ?_
    have hbot : Set.Ioo r₁ r₂ ∈ 𝓝[<] r₂ :=
      mem_nhdsWithin.mpr ⟨Set.Ioi r₁, isOpen_Ioi, h12, fun _ h ↦ h⟩
    filter_upwards [hbot] with r hr
    have hrmem : r ∈ Set.Icc r_min r_max := ⟨hr₁.trans hr.1.le, hr.2.le.trans hr₂⟩
    have hρr_lt : ρ r < ρ r₁ := hantiρ hr₁m hrmem hr.1
    have hρ2_lt : ρ r₂ < ρ r := hantiρ hrmem hr₂m hr.2
    have h1 := hconv.secant_mono_aux2 (himg ▸ ⟨r₂, hr₂m, rfl⟩) (himg ▸ ⟨r₁, hr₁m, rfl⟩)
      hρ2_lt hρr_lt
    rw [show invρ (ρ r) = r from hleft r hrmem, show invρ (ρ r₁) = r₁ from hleft r₁ hr₁m,
      show invρ (ρ r₂) = r₂ from hleft r₂ hr₂m] at h1
    have hle_u := le_sphereMax_of_mem_sphere (hu_cont.mono (sphere_subset_annulus hrmem))
      (smul_unit_mem_sphere (lt_of_lt_of_le hr_min hr₂m.1) (lt_of_lt_of_le hr_min hrmem.1) hy₂_sp)
    have h2 : (u (r • (‖y₂‖⁻¹ • y₂)) - u y₂) / (ρ r - ρ r₂) ≤
        (sphereMax u r - sphereMax u r₂) / (ρ r - ρ r₂) := by
      rw [sphereMax_eq_of_isMaxOn hy₂_sp hy₂_max]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hle_u (u y₂)) (sub_pos.mpr hρ2_lt).le
    exact h2.trans h1
  rw [radialWeightMinus_eq_radialWeightPlus_neg, radialWeightMinus_eq_radialWeightPlus_neg]
  linarith

/-- **Weighted derivative comparison for sphere maximizers** (`r_min ≤ r₁ < r₂ < r_max`). -/
theorem radialWeightMinus_mul_abs_radialDeriv_le (hn : 1 ≤ n)
    (hanti : AntitoneOn (sphereMax u) (Set.Icc r_min r_max))
    {r₁ r₂ : ℝ} (hr₁ : r_min ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ < r_max)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (hy₁_sp : y₁ ∈ sphere 0 r₁)
    (hy₁_max : IsMaxOn u (sphere 0 r₁) y₁) (hy₁_diff : DifferentiableAt ℝ u y₁)
    (hy₂_sp : y₂ ∈ sphere 0 r₂) (hy₂_max : IsMaxOn u (sphere 0 r₂) y₂) :
    radialWeightMinus n r_min φ r₂ * |radialDeriv u y₂| ≤
      radialWeightMinus n r_min φ r₁ * |radialDeriv u y₁| := by
  have hny₂ : ‖y₂‖ = r₂ := mem_sphere_zero_iff_norm.mp hy₂_sp
  have hy₂_diff : DifferentiableAt ℝ u y₂ :=
    (hu_cd.contDiffAt ((isOpen_openAnnulus r_min r_max).mem_nhds
      ⟨hny₂ ▸ (lt_of_le_of_lt hr₁ h12), hny₂ ▸ hr₂⟩)).differentiableAt (by decide)
  rw [abs_of_nonpos (radialDeriv_nonpos_of_antitone_sphereMax hr_min hu_cont hanti
      ⟨hr₁, lt_trans h12 hr₂⟩ hy₁_sp hy₁_max hy₁_diff),
    abs_of_nonpos (radialDeriv_nonpos_of_antitone_sphereMax hr_min hu_cont hanti
      ⟨hr₁.trans h12.le, hr₂⟩ hy₂_sp hy₂_max hy₂_diff)]
  exact radialWeightMinus_mul_neg_radialDeriv_le hr_min hrm hφ_cont hu_cont hu_cd hpde hB hn hanti
    hr₁ h12 hr₂.le hy₁_sp hy₁_max hy₁_diff hy₂_sp hy₂_max hy₂_diff

/-- **Ratio-form derivative comparison for sphere maximizers.** -/
theorem abs_radialDeriv_le_of_isMaxOn_sphere (hn : 1 ≤ n)
    (hanti : AntitoneOn (sphereMax u) (Set.Icc r_min r_max))
    {r₁ r₂ : ℝ} (hr₁ : r_min ≤ r₁) (h12 : r₁ < r₂) (hr₂ : r₂ < r_max)
    {y₁ y₂ : EuclideanSpace ℝ (Fin n)} (hy₁_sp : y₁ ∈ sphere 0 r₁)
    (hy₁_max : IsMaxOn u (sphere 0 r₁) y₁) (hy₁_diff : DifferentiableAt ℝ u y₁)
    (hy₂_sp : y₂ ∈ sphere 0 r₂) (hy₂_max : IsMaxOn u (sphere 0 r₂) y₂) :
    |radialDeriv u y₂| * (r₂ / r₁) ^ (n - 1) * Real.exp (-(∫ s in r₁..r₂, φ s)) ≤
      |radialDeriv u y₁| := by
  have hw := radialWeightMinus_mul_abs_radialDeriv_le hr_min hrm hφ_cont hu_cont hu_cd hpde hB
    hn hanti hr₁ h12 hr₂ hy₁_sp hy₁_max hy₁_diff hy₂_sp hy₂_max
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hr_min hr₁
  have hr₁m : r₁ ∈ Set.Icc r_min r_max := ⟨hr₁, h12.le.trans hr₂.le⟩
  have hr₂m : r₂ ∈ Set.Icc r_min r_max := ⟨hr₁.trans h12.le, hr₂.le⟩
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Icc hφ_cont (left_mem_Icc.mpr hrm.le) hr₁m)
    (intervalIntegrable_of_continuousOn_Icc hφ_cont hr₁m hr₂m)).symm
  have hratio : radialWeightMinus n r_min φ r₂ / radialWeightMinus n r_min φ r₁ =
      (r₂ / r₁) ^ (n - 1) * Real.exp (-(∫ s in r₁..r₂, φ s)) := by
    simp only [radialWeightMinus_def, hsplit, neg_add, Real.exp_add, div_pow]
    field_simp [(Real.exp_pos _).ne', pow_ne_zero _ hr₁_pos.ne']
  have hdiv := (div_le_iff₀ (radialWeightMinus_pos n r_min φ hr₁_pos)).mpr
    (by linarith : radialWeightMinus n r_min φ r₂ * |radialDeriv u y₂| ≤
      |radialDeriv u y₁| * radialWeightMinus n r_min φ r₁)
  calc |radialDeriv u y₂| * (r₂ / r₁) ^ (n - 1) * Real.exp (-(∫ s in r₁..r₂, φ s))
      = radialWeightMinus n r_min φ r₂ * |radialDeriv u y₂| /
          radialWeightMinus n r_min φ r₁ := by rw [mul_assoc, ← hratio]; ring
    _ ≤ |radialDeriv u y₁| := hdiv

/-- Stretched-coordinate upper bound on `sphereMax u r₁ - sphereMax u r₂`, valid for all
`r_min ≤ r₀ ≤ r₁ ≤ r₂ ≤ r_max`. -/
theorem sphereMax_sub_le_radialWeightMinus_mul_abs_radialDeriv (hn : 1 ≤ n)
    (hanti : AntitoneOn (sphereMax u) (Set.Icc r_min r_max))
    {r₀ r₁ r₂ : ℝ} (hr₀ : r_min ≤ r₀) (h01 : r₀ ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ r_max)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀_sp : y₀ ∈ sphere 0 r₀)
    (hy₀_max : IsMaxOn u (sphere 0 r₀) y₀) (hy₀_diff : DifferentiableAt ℝ u y₀) :
    sphereMax u r₁ - sphereMax u r₂ ≤
      radialWeightMinus n r_min φ r₀ * |radialDeriv u y₀| *
        (radialCoordPlus n r_min r_max φ r₁ - radialCoordPlus n r_min r_max φ r₂) := by
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · simp
  have hconv := convexOn_sphereMax_comp_radialCoordPlusInv hr_min hrm hφ_cont hu_cont hu_cd
    hpde hB hn hanti
  rw [show radialCoordPlus n r_min r_max φ = radialCoordMinus n r_min r_max (-φ) from
    funext (radialCoordPlus_eq_radialCoordMinus_neg n r_min r_max φ)] at hconv ⊢
  have hslope := secant_le_of_convexOn_lower_slice hr_min hrm hφ_cont.neg hconv hr₀ h01 h12_lt hr₂
    hy₀_sp (sphereMax_eq_of_isMaxOn hy₀_sp hy₀_max)
    (fun r hr ↦ le_sphereMax_of_mem_sphere (hu_cont.mono (sphere_subset_annulus hr))
      (smul_unit_mem_sphere (lt_of_lt_of_le hr_min hr₀) (lt_of_lt_of_le hr_min hr.1) hy₀_sp))
    hy₀_diff
  have hpos : 0 < radialCoordMinus n r_min r_max (-φ) r₁ - radialCoordMinus n r_min r_max (-φ) r₂ :=
    sub_pos.mpr (strictAntiOn_radialCoordMinus n hr_min hφ_cont.neg
      ⟨hr₀.trans h01, h12_lt.le.trans hr₂⟩ ⟨hr₀.trans (h01.trans h12_lt.le), hr₂⟩ h12_lt)
  rw [radialWeightMinus_eq_radialWeightPlus_neg,
    abs_of_nonpos (radialDeriv_nonpos_of_antitone_sphereMax hr_min hu_cont hanti
      ⟨hr₀, lt_of_le_of_lt h01 (lt_of_lt_of_le h12_lt hr₂)⟩ hy₀_sp hy₀_max hy₀_diff)]
  rw [div_le_iff₀ hpos] at hslope; linarith

/-- **Quantitative upper bound on the drop of `sphereMax u`.** -/
theorem sphereMax_sub_le_exp_div_pow (hn : 3 ≤ n)
    (hφ_nonneg : ∀ t ∈ Set.Icc r_min r_max, 0 ≤ φ t)
    (hanti : AntitoneOn (sphereMax u) (Set.Icc r_min r_max))
    {r₀ r₁ r₂ : ℝ} (hr₀ : r_min ≤ r₀) (h01 : r₀ ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ r_max)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀_sp : y₀ ∈ sphere 0 r₀)
    (hy₀_max : IsMaxOn u (sphere 0 r₀) y₀) (hy₀_diff : DifferentiableAt ℝ u y₀) :
    sphereMax u r₁ - sphereMax u r₂ ≤
      (Real.exp (∫ s in r₀..r₂, φ s) / ((n : ℝ) - 2)) * |radialDeriv u y₀| * r₀ ^ (n - 1) *
        (1 / r₁ ^ (n - 2) - 1 / r₂ ^ (n - 2)) := by
  have h1 := sphereMax_sub_le_radialWeightMinus_mul_abs_radialDeriv hr_min hrm hφ_cont hu_cont hu_cd
    hpde hB (by omega) hanti hr₀ h01 h12 hr₂ hy₀_sp hy₀_max hy₀_diff
  have hr₁m : r₁ ∈ Set.Icc r_min r_max := ⟨hr₀.trans h01, h12.trans hr₂⟩
  have hr₂m : r₂ ∈ Set.Icc r_min r_max := ⟨hr₀.trans (h01.trans h12), hr₂⟩
  have hcoord : radialWeightMinus n r_min φ r₀ *
        (radialCoordPlus n r_min r_max φ r₁ - radialCoordPlus n r_min r_max φ r₂) ≤
      (Real.exp (∫ s in r₀..r₂, φ s) / ((n : ℝ) - 2)) * r₀ ^ (n - 1) *
        (1 / r₁ ^ (n - 2) - 1 / r₂ ^ (n - 2)) := by
    rw [radialCoordPlus_eq_radialCoordMinus_neg, radialCoordPlus_eq_radialCoordMinus_neg,
      radialCoordMinus_sub n hr_min hφ_cont.neg hr₁m hr₂m, ← intervalIntegral.integral_const_mul,
      ← integral_const_mul_inv_pow hn _ r₀ (lt_of_lt_of_le hr_min hr₁m.1) h12]
    refine intervalIntegral.integral_mono_on h12
      ((intervalIntegrable_of_continuousOn_Icc
        (continuousOn_inv_radialWeightPlus n hr_min hrm.le hφ_cont.neg) hr₁m hr₂m).const_mul _)
      ((intervalIntegrable_of_continuousOn_Icc ((continuousOn_pow (n - 1)).inv₀ fun _ ht ↦
        pow_ne_zero _ (lt_of_lt_of_le hr_min (hr₁m.1.trans ht.1)).ne')
        (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)).const_mul _)
      fun t ht ↦ ?_
    have hexp : Real.exp (-(∫ s in r_min..r₀, φ s)) *
        (Real.exp (-(∫ s in r_min..t, φ s)))⁻¹ ≤ Real.exp (∫ s in r₀..r₂, φ s) := by
      rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        linarith [integral_phi_split_le hφ_cont hφ_nonneg hr₀ (h01.trans ht.1) ht.2 hr₂])
    have hpos : 0 ≤ r₀ ^ (n - 1) * (t ^ (n - 1))⁻¹ := by
      have := lt_of_lt_of_le hr_min hr₀; have := lt_of_lt_of_le hr_min (hr₁m.1.trans ht.1)
      positivity
    rw [← radialWeightMinus_eq_radialWeightPlus_neg, radialWeightMinus_def, radialWeightMinus_def,
      mul_inv]
    linarith [mul_le_mul_of_nonneg_right hexp hpos]
  linarith [mul_le_mul_of_nonneg_left hcoord (abs_nonneg (radialDeriv u y₀))]

end WeightedRadialEnvelope

end EllipticPDE
