module

public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Convex.Hessian

/-!
# Radial Perturbations, Punctured-Space Hessian Convexity, and Smooth Radial Gauges

This module develops reusable $C^2$ radial perturbation machinery for convex bodies in real inner
product spaces, centering on the Koldobsky--Yaskin small-$C^2$ radial perturbation criterion:

- **Positive cubic hinge (`Convex.posPartCube`)**: the $C^2$ convex ramp $t \mapsto \max(t, 0)^3$
  with explicit first derivative $3 \max(t, 0)^2$, second derivative $6 \max(t, 0)$, monotonicity,
  strict monotonicity on $[0, \infty)$, and $C^2$ regularity (`Convex.contDiff_posPartCube`).
- **Punctured-space Hessian convexity criterion**: in a finite-dimensional real inner product space
  $E$ with $\dim E \ge 2$, a continuous function $F \colon E \to \mathbb{R}$ differentiable on
  $E \setminus \{0\}$ with positive semidefinite Hessian $D(\nabla F)$ on $E \setminus \{0\}$ is
  convex on all of $E$ (`Convex.convexOn_univ_of_hasFDerivAt_gradient_punctured`). The dimension
  bound $\dim E \ge 2$ is sharp, witnessed on $\mathbb{R}$ by $x \mapsto -|x|$.
- **Squared radial gauge and bundled convex bodies**: `Convex.radialGaugeSq f` and its sublevel set
  `Convex.radialSublevelSet f` agree with `Convex.starSetOfSphereFun` and assemble into a bundled
  `ConvexBody E` (`Convex.radialSublevelBody`) that is a star body with $0$ in its interior and
  radial function recovering $f$ on the unit sphere.
- **Homogeneity and Koldobsky--Yaskin perturbation theorem**: positive $2$-homogeneity on
  $E \setminus \{0\}$ yields $1$-homogeneity of $\nabla F$ and $0$-homogeneity of $D(\nabla F)$.
  Any $0$-homogeneous $C^2$ radial profile $f_0 > 0$ whose squared radial gauge has uniformly
  coercive Hessian on the unit sphere remains positive and yields a convex squared radial gauge
  under small $C^2$ $0$-homogeneous perturbations $f_0 + \varepsilon g$
  (`Convex.exists_pos_convexOn_radialGaugeSq_add`), specializing to quadratic forms
  `Convex.quadraticRadialFun A` (`Convex.exists_pos_convexOn_radialGaugeSq_quadratic_add`).

## Main declarations

- `Convex.posPartCube`, `Convex.posPartCube_def`, `Convex.posPartCube_of_nonpos`,
  `Convex.posPartCube_of_nonneg`, `Convex.posPartCube_zero`, `Convex.posPartCube_nonneg`,
  `Convex.posPartCube_pos_iff`, `Convex.monotone_posPartCube`, `Convex.strictMonoOn_posPartCube`,
  `Convex.hasDerivAt_posPartCube`, `Convex.deriv_posPartCube`,
  `Convex.hasDerivAt_posPartCube_deriv`, `Convex.deriv_deriv_posPartCube`,
  `Convex.contDiff_posPartCube`.
- `Convex.convexOn_univ_of_hasFDerivAt_gradient_punctured`.
- `Convex.radialGaugeSq`, `Convex.radialGaugeSq_def`, `Convex.radialGaugeSq_zero`,
  `Convex.radialGaugeSq_of_ne_zero`, `Convex.radialGaugeSq_nonneg`,
  `Convex.radialGaugeSq_smul_pos`, `Convex.continuous_radialGaugeSq`.
- `Convex.radialSublevelSet`, `Convex.radialSublevelSet_def`, `Convex.mem_radialSublevelSet`,
  `Convex.zero_mem_radialSublevelSet`, `Convex.mem_radialSublevelSet_of_ne_zero`,
  `Convex.mem_radialSublevelSet_iff_radialGaugeSq_le_one`,
  `Convex.radialSublevelSet_eq_starSetOfSphereFun`.
- `Convex.radialSublevelBody`, `Convex.radialSublevelBody_def`, `Convex.coe_radialSublevelBody`,
  `Convex.isStarBody_radialSublevelBody`, `Convex.zero_mem_interior_radialSublevelBody`,
  `Convex.radialFun_radialSublevelBody`, `Convex.radialFun_radialSublevelBody_ne_zero`.
- `Convex.gradient_smul_pos_of_homogeneous_two`,
  `Convex.fderiv_gradient_smul_pos_of_homogeneous_two`,
  `Convex.exists_pos_convexOn_radialGaugeSq_add`.
- `Convex.quadraticRadialFun`, `Convex.quadraticRadialFun_def`, `Convex.quadraticRadialFun_zero`,
  `Convex.quadraticRadialFun_of_ne_zero`, `Convex.quadraticRadialFun_pos`,
  `Convex.quadraticRadialFun_smul_pos`, `Convex.radialGaugeSq_quadraticRadialFun`,
  `Convex.contDiffOn_quadraticRadialFun`, `Convex.hasGradientAt_inner_self`,
  `Convex.gradient_inner_self`, `Convex.fderiv_gradient_inner_self`,
  `Convex.fderiv_gradient_radialGaugeSq_quadraticRadialFun`,
  `Convex.exists_pos_convexOn_radialGaugeSq_quadratic_add`.
- Witnesses: `Convex.posPartCube_neg_one`, `Convex.posPartCube_two`,
  `Convex.negAbs_punctured_hessian_nonneg_and_not_convexOn`,
  `Convex.exists_convexBody_perturbed_unitDisk_finTwo`.
-/

public section

open Filter Metric Set InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace

namespace Convex

/-! ### Private analytic helpers -/

private lemma norm_unit_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma norm_smul_unit_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖ • (‖x‖⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

private lemma unit_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.mpr (norm_unit_smul hx)

private lemma ne_zero_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

private noncomputable def scaleEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : t ≠ 0) : E ≃L[ℝ] E where
  toFun := (t • ·)
  invFun := (t⁻¹ • ·)
  map_add' := smul_add t
  map_smul' r x := by simp only [RingHom.id_apply, smul_comm t r x]
  left_inv x := inv_smul_smul₀ ht x
  right_inv x := smul_inv_smul₀ ht x
  continuous_toFun := continuous_const_smul t
  continuous_invFun := continuous_const_smul t⁻¹

private lemma fderiv_comp_scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) {t : ℝ} (ht : t ≠ 0) (x : E) :
    fderiv ℝ (fun y ↦ f (t • y)) x = t • fderiv ℝ f (t • x) := by
  let e : E ≃L[ℝ] E := scaleEquiv ht
  have h := e.comp_right_fderiv (f := f) (x := x)
  change fderiv ℝ (fun y ↦ f (t • y)) x = (fderiv ℝ f (t • x)).comp (e : E →L[ℝ] E) at h
  rw [h]
  ext v
  simp [e, scaleEquiv, map_smul]

private lemma exists_strict_pos_inner_on_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (h0 : (0 : E) ∉ segment ℝ x y) :
    ∃ z₀ : E, ∀ z ∈ segment ℝ x y, 0 < ⟪z₀, z⟫_ℝ := by
  have hcomp : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous (R := ℝ))
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    hcomp.exists_isMinOn ⟨x, left_mem_segment ℝ x y⟩ (continuous_norm.pow 2).continuousOn
  have hz₀_sq_pos : 0 < ‖z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ h0 (h ▸ hz₀_mem))
  refine ⟨z₀, fun z hz ↦ ?_⟩
  have hdiff_nonneg : 0 ≤ ⟪z₀, z - z₀⟫_ℝ := by
    by_contra hneg
    push Not at hneg
    have hzd_sq_pos : 0 < ‖z - z₀‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ by simp [h] at hneg)
    set t : ℝ := min 1 (-⟪z₀, z - z₀⟫_ℝ / ‖z - z₀‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) hzd_sq_pos)
    have ht_le_ratio : t * ‖z - z₀‖ ^ 2 ≤ -⟪z₀, z - z₀⟫_ℝ :=
      (le_div_iff₀ hzd_sq_pos).mp (min_le_right _ _)
    have hseg : z₀ + t • (z - z₀) ∈ segment ℝ x y := by
      convert (convex_segment x y) hz₀_mem hz (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le
        (sub_add_cancel 1 t) using 1
      module
    have hmin_le : ‖z₀‖ ^ 2 ≤ ‖z₀ + t • (z - z₀)‖ ^ 2 := hz₀_min hseg
    have hexpand : ‖z₀ + t • (z - z₀)‖ ^ 2 =
        ‖z₀‖ ^ 2 + 2 * t * ⟪z₀, z - z₀⟫_ℝ + t ^ 2 * ‖z - z₀‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, real_inner_smul_right]; ring
    rw [hexpand] at hmin_le
    nlinarith
  have hinner : ⟪z₀, z - z₀⟫_ℝ = ⟪z₀, z⟫_ℝ - ‖z₀‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

private lemma exists_ne_zero_orthogonal_of_zero_mem_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {x y : E} (h0 : (0 : E) ∈ segment ℝ x y) :
    ∃ w : E, w ≠ 0 ∧ ⟪w, x⟫_ℝ = 0 ∧ ⟪w, y⟫_ℝ = 0 := by
  obtain ⟨a, b, ha, -, hab, hcomb⟩ := h0
  have hex : ∃ v : E, x ∈ Submodule.span ℝ ({v} : Set E) ∧ y ∈ Submodule.span ℝ ({v} : Set E) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [zero_smul, zero_add, hb1, one_smul] at hcomb
      exact ⟨x, Submodule.subset_span rfl, hcomb ▸ Submodule.zero_mem _⟩
    · refine ⟨y, ?_, Submodule.subset_span rfl⟩
      have hx_eq : x = (-(b / a)) • y := by
        have h1 : a • x = -(b • y) := eq_neg_of_add_eq_zero_left hcomb
        calc x = a⁻¹ • (a • x) := (inv_smul_smul₀ ha_pos.ne' x).symm
          _ = a⁻¹ • (-(b • y)) := by rw [h1]
          _ = (-(b / a)) • y := by rw [smul_neg, smul_smul, neg_smul]; ring_nf
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨v, hxS, hyS⟩ := hex
  set S : Submodule ℝ E := Submodule.span ℝ ({v} : Set E)
  have hfinS : Module.finrank ℝ S ≤ 1 := by simpa [S] using finrank_span_le_card ({v} : Set E)
  have hsum := Submodule.finrank_add_finrank_orthogonal S
  have hfinOrth : 1 ≤ Module.finrank ℝ Sᗮ := by omega
  have hne_bot : Sᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot ℝ E] at hfinOrth
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨w, hw_ne, by rw [real_inner_comm]; exact hw_mem x hxS,
    by rw [real_inner_comm]; exact hw_mem y hyS⟩

/-! ### Positive cubic hinge (`Convex.posPartCube`) -/

section PosPartCube

/-- The $C^2$ positive cubic hinge $t \mapsto \max(t, 0)^3$. -/
noncomputable def posPartCube (t : ℝ) : ℝ :=
  (max t 0) ^ 3

/-- Definitional unfolding of `Convex.posPartCube`. -/
theorem posPartCube_def (t : ℝ) : posPartCube t = (max t 0) ^ 3 := by rfl

theorem posPartCube_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPartCube t = 0 := by
  rw [posPartCube_def, max_eq_right ht]; norm_num

theorem posPartCube_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPartCube t = t ^ 3 := by
  rw [posPartCube_def, max_eq_left ht]

@[simp, grind =]
theorem posPartCube_zero : posPartCube 0 = 0 :=
  posPartCube_of_nonpos le_rfl

theorem posPartCube_nonneg (t : ℝ) : 0 ≤ posPartCube t :=
  pow_nonneg (le_max_right t 0) 3

@[simp, grind =]
theorem posPartCube_pos_iff {t : ℝ} : 0 < posPartCube t ↔ 0 < t := by
  refine ⟨fun h ↦ by_contra fun hle ↦ ?_, fun ht ↦ by
    rw [posPartCube_of_nonneg ht.le]; exact pow_pos ht 3⟩
  push Not at hle
  rw [posPartCube_of_nonpos hle] at h
  exact lt_irrefl 0 h

/-- `Convex.posPartCube` is monotone on `ℝ`. -/
theorem monotone_posPartCube : Monotone posPartCube := fun a b hab ↦ by
  rw [posPartCube_def, posPartCube_def]
  exact pow_le_pow_left₀ (le_max_right a 0) (max_le_max_right 0 hab) 3

/-- `Convex.posPartCube` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_posPartCube : StrictMonoOn posPartCube (Ici (0 : ℝ)) := fun _ ha _ hb hab ↦ by
  rw [posPartCube_of_nonneg ha, posPartCube_of_nonneg hb]
  exact pow_lt_pow_left₀ hab ha (by norm_num)

/-- First derivative of `Convex.posPartCube`: `(d/dt) max(t, 0)^3 = 3 * max(t, 0)^2`. -/
theorem hasDerivAt_posPartCube (t : ℝ) : HasDerivAt posPartCube (3 * (max t 0) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le]
    simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s (hs : s < 0) ↦ posPartCube_of_nonpos hs.le)
  · rw [max_self, hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, posPartCube_zero, sub_zero, smul_eq_mul,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    have htend : Tendsto (fun s : ℝ ↦ ‖s‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ ↦ ‖s‖ ^ 2) := continuous_norm.pow 2
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ ‖s‖ ^ 2) ?_ htend
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    by_cases hle : s ≤ 0
    · rw [posPartCube_of_nonpos hle, mul_zero, norm_zero]; exact sq_nonneg _
    · push Not at hle
      rw [posPartCube_of_nonneg hle.le, show s⁻¹ * s ^ 3 = s ^ 2 by field_simp, norm_pow]
  · rw [max_eq_left ht.le]
    exact (by simpa using hasDerivAt_pow 3 t : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t
      ).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦
        posPartCube_of_nonneg hs.le)

@[simp, grind =]
theorem deriv_posPartCube (t : ℝ) : deriv posPartCube t = 3 * (max t 0) ^ 2 :=
  (hasDerivAt_posPartCube t).deriv

/-- Second derivative of `Convex.posPartCube`: `(d/dt) (deriv posPartCube) = 6 * max(t, 0)`. -/
theorem hasDerivAt_posPartCube_deriv (t : ℝ) :
    HasDerivAt (deriv posPartCube) (6 * max t 0) t := by
  rw [show deriv posPartCube = fun s ↦ 3 * (max s 0) ^ 2 from funext deriv_posPartCube]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le]
    simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s (hs : s < 0) ↦ by
        rw [max_eq_right hs.le]; norm_num)
  · rw [max_self, hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, max_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, smul_eq_mul]
    have htend : Tendsto (fun s : ℝ ↦ 3 * ‖s‖) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ ↦ 3 * ‖s‖) := continuous_const.mul continuous_norm
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ 3 * ‖s‖) ?_ htend
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    by_cases hle : s ≤ 0
    · rw [max_eq_right hle]; simp
    · push Not at hle
      rw [max_eq_left hle.le, show s⁻¹ * (3 * s ^ 2) = 3 * s by field_simp, norm_mul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  · rw [max_eq_left ht.le]
    have hpow : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1; ring
    exact hpow.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun s (hs : 0 < s) ↦ by
        dsimp only; rw [max_eq_left hs.le])

@[simp, grind =]
theorem deriv_deriv_posPartCube (t : ℝ) : deriv (deriv posPartCube) t = 6 * max t 0 :=
  (hasDerivAt_posPartCube_deriv t).deriv

/-- `Convex.posPartCube` is twice continuously differentiable on `ℝ`. -/
theorem contDiff_posPartCube : ContDiff ℝ 2 posPartCube := by
  have h1 : ContDiff ℝ 1 (deriv posPartCube) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_posPartCube_deriv t).differentiableAt, by
      rw [show deriv (deriv posPartCube) = fun s ↦ 6 * max s 0 from funext deriv_deriv_posPartCube]
      exact continuous_const.mul (continuous_id.max continuous_const)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_posPartCube t).differentiableAt, by simp, h1⟩

end PosPartCube

/-! ### Punctured-space Hessian convexity criterion -/

section PuncturedHessian

/-- **Punctured-space Hessian convexity criterion.** In a finite-dimensional real inner product
space `E` of dimension at least `2`, if `F : E → ℝ` is continuous on `E`, differentiable on
`E \ {0}`, and its gradient `∇ F` has derivative `H x` at every `x ≠ 0` satisfying
`0 ≤ ⟪H x v, v⟫_ℝ` for all `v : E`, then `F` is convex on `Set.univ`.

The dimension hypothesis `2 ≤ Module.finrank ℝ E` is sharp; see
`Convex.negAbs_punctured_hessian_nonneg_and_not_convexOn`. -/
theorem convexOn_univ_of_hasFDerivAt_gradient_punctured {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {F : E → ℝ} {H : E → E →L[ℝ] E} (hcont : Continuous F)
    (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ F x)
    (hH : ∀ x ≠ 0, HasFDerivAt (∇ F) (H x) x)
    (hpos : ∀ x ≠ 0, ∀ v : E, 0 ≤ ⟪H x v, v⟫_ℝ) :
    ConvexOn ℝ Set.univ F := by
  have hseg : ∀ {x y : E}, (0 : E) ∉ segment ℝ x y →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
        F (a • x + b • y) ≤ a * F x + b * F y := by
    intro x y h0 a b ha hb hab
    obtain ⟨z₀, hz₀⟩ := exists_strict_pos_inner_on_segment h0
    set U : Set E := {z : E | 0 < ⟪z₀, z⟫_ℝ}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hU_conv : Convex ℝ U := by
      intro u hu v hv p q hp hq hpq
      simp only [U, mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hu hv ⊢
      rcases hp.eq_or_lt with rfl | hp_pos
      · simpa [show q = 1 by linarith] using hv
      · exact add_pos_of_pos_of_nonneg (mul_pos hp_pos hu) (mul_nonneg hq hv.le)
    have hU_ne : ∀ z ∈ U, z ≠ 0 := fun z hz hzero ↦ by simp [U, hzero] at hz
    have hconvU := TauCeti.convexOn_of_hasFDerivAt_gradient hU_conv hU_open
      (fun z hz ↦ hdiff z (hU_ne z hz)) (fun z hz ↦ hH z (hU_ne z hz))
      (fun z hz v ↦ hpos z (hU_ne z hz) v)
    simpa [smul_eq_mul] using
      hconvU.2 (hz₀ x (left_mem_segment ℝ x y)) (hz₀ y (right_mem_segment ℝ x y)) ha hb hab
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  by_cases h0 : (0 : E) ∈ segment ℝ x y
  · obtain ⟨w, hw_ne, hwx, hwy⟩ := exists_ne_zero_orthogonal_of_zero_mem_segment hdim h0
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hshift : ∀ t : ℝ, 0 < t → (0 : E) ∉ segment ℝ (x + t • w) (y + t • w) := by
      intro t ht ⟨p, q, _, _, hpq, hcomb⟩
      have hinner : ⟪w, p • (x + t • w) + q • (y + t • w)⟫_ℝ = 0 := by
        rw [hcomb, inner_zero_right]
      have hcalc : ⟪w, p • (x + t • w) + q • (y + t • w)⟫_ℝ = t * ‖w‖ ^ 2 := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_right,
          inner_add_right, hwx, hwy, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq]
        calc p * (t * ‖w‖ ^ 2) + q * (t * ‖w‖ ^ 2) = (p + q) * (t * ‖w‖ ^ 2) := by ring
          _ = t * ‖w‖ ^ 2 := by rw [hpq, one_mul]
      linarith [mul_pos ht hw_sq_pos]
    have hline : ∀ z : E, Tendsto (fun t : ℝ ↦ F (z + t • w)) (𝓝[>] 0) (𝓝 (F z)) := fun z ↦ by
      have hc : Continuous (fun t : ℝ ↦ F (z + t • w)) :=
        hcont.comp (continuous_const.add (continuous_id.smul continuous_const))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        F ((a • x + b • y) + t • w) ≤ a * F (x + t • w) + b * F (y + t • w) := by
      refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
      have hcomb : a • (x + t • w) + b • (y + t • w) = (a • x + b • y) + t • w := by
        calc a • (x + t • w) + b • (y + t • w) = (a • x + b • y) + (a + b) • (t • w) := by module
          _ = (a • x + b • y) + t • w := by rw [hab, one_smul]
      rw [← hcomb]
      exact hseg (hshift t ht) ha hb hab
    simpa [smul_eq_mul] using le_of_tendsto_of_tendsto (hline (a • x + b • y))
      (((hline x).const_mul a).add ((hline y).const_mul b)) hev
  · simpa [smul_eq_mul] using hseg h0 ha hb hab

end PuncturedHessian

/-! ### Squared radial gauge and bundled convex bodies -/

section RadialGaugeBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- The squared radial gauge `x ↦ ‖x‖ ^ 2 / (f x) ^ 2` for `x ≠ 0` and `0` at `x = 0`. -/
noncomputable def radialGaugeSq (f : E → ℝ) (x : E) : ℝ :=
  if ‖x‖ = 0 then 0 else ‖x‖ ^ 2 / (f x) ^ 2

/-- Definitional unfolding of `Convex.radialGaugeSq`. -/
theorem radialGaugeSq_def (f : E → ℝ) (x : E) :
    radialGaugeSq f x = if ‖x‖ = 0 then 0 else ‖x‖ ^ 2 / (f x) ^ 2 := by rfl

@[simp, grind =]
theorem radialGaugeSq_zero (f : E → ℝ) : radialGaugeSq f (0 : E) = 0 := by
  simp [radialGaugeSq_def]

theorem radialGaugeSq_of_ne_zero (f : E → ℝ) {x : E} (hx : x ≠ 0) :
    radialGaugeSq f x = ‖x‖ ^ 2 / (f x) ^ 2 := by
  simp [radialGaugeSq_def, norm_eq_zero, hx]

theorem radialGaugeSq_nonneg (f : E → ℝ) (x : E) : 0 ≤ radialGaugeSq f x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radialGaugeSq_of_ne_zero f hx]
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The radial sublevel set `{x | x = 0 ∨ ‖x‖ ≤ f x}` associated with a radial profile `f`. -/
def radialSublevelSet (f : E → ℝ) : Set E :=
  {x : E | x = 0 ∨ ‖x‖ ≤ f x}

/-- Definitional unfolding of `Convex.radialSublevelSet`. -/
theorem radialSublevelSet_def (f : E → ℝ) :
    radialSublevelSet f = {x : E | x = 0 ∨ ‖x‖ ≤ f x} := by rfl

@[simp, grind =]
theorem mem_radialSublevelSet {f : E → ℝ} {x : E} :
    x ∈ radialSublevelSet f ↔ x = 0 ∨ ‖x‖ ≤ f x := by rfl

/-- The origin always belongs to `radialSublevelSet f`. -/
theorem zero_mem_radialSublevelSet (f : E → ℝ) : (0 : E) ∈ radialSublevelSet f :=
  Or.inl rfl

theorem mem_radialSublevelSet_of_ne_zero {f : E → ℝ} {x : E} (hx : x ≠ 0) :
    x ∈ radialSublevelSet f ↔ ‖x‖ ≤ f x := by
  simp [hx]

/-- When `f` is strictly positive on `{0}ᶜ`, membership in `radialSublevelSet f` is equivalent to
the squared radial gauge inequality `radialGaugeSq f x ≤ 1`. -/
theorem mem_radialSublevelSet_iff_radialGaugeSq_le_one {f : E → ℝ}
    (hf_pos : ∀ x ≠ 0, 0 < f x) {x : E} :
    x ∈ radialSublevelSet f ↔ radialGaugeSq f x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [mem_radialSublevelSet_of_ne_zero hx, radialGaugeSq_of_ne_zero f hx]
    have hfx : 0 < f x := hf_pos x hx
    rw [div_le_one (sq_pos_of_pos hfx)]
    exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg x) h 2,
      fun h ↦ nonneg_le_nonneg_of_sq_le_sq hfx.le (by simpa [sq] using h)⟩

end RadialGaugeBasic

section RadialGaugeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive `2`-homogeneity of `Convex.radialGaugeSq f` when `f` is `0`-homogeneous on `{0}ᶜ`. -/
theorem radialGaugeSq_smul_pos {f : E → ℝ}
    (hf_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, f (t • x) = f x)
    {t : ℝ} (ht : 0 < t) (x : E) :
    radialGaugeSq f (t • x) = t ^ 2 * radialGaugeSq f x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radialGaugeSq_of_ne_zero f (smul_ne_zero ht.ne' hx), radialGaugeSq_of_ne_zero f hx,
      hf_hom ht x hx, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_div_assoc]

/-- Continuity of `Convex.radialGaugeSq f` on a proper real normed space when `f` is continuous and
strictly positive on the unit sphere and `0`-homogeneous on `{0}ᶜ`. -/
theorem continuous_radialGaugeSq [ProperSpace E] {f : E → ℝ}
    (hf_cont : ContinuousOn f (sphere (0 : E) 1))
    (hf_pos : ∀ u ∈ sphere (0 : E) 1, 0 < f u)
    (hf_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, f (t • x) = f x) :
    Continuous (radialGaugeSq f) := by
  have hf_eq_unit : ∀ x ≠ 0, f x = f (‖x‖⁻¹ • x) := fun x hx ↦ by
    have h := hf_hom (norm_pos_iff.mpr hx) (‖x‖⁻¹ • x)
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx)
    simpa [norm_smul_unit_eq_self hx] using h
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    by_cases hne : (sphere (0 : E) 1).Nonempty
    · obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hf_cont
      have hm_pos : 0 < f u₀ := hf_pos u₀ hu₀_mem
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨Real.sqrt ε * f u₀, mul_pos (Real.sqrt_pos.mpr hε) hm_pos, fun y hy ↦ ?_⟩
      rw [dist_zero_right] at hy
      rw [radialGaugeSq_zero, Real.dist_eq, sub_zero, abs_of_nonneg (radialGaugeSq_nonneg f y)]
      by_cases hy0 : y = 0
      · simpa [hy0] using hε
      · have hsq : ‖y‖ ^ 2 < ε * (f u₀) ^ 2 := by
          have h1 := pow_lt_pow_left₀ hy (norm_nonneg y) (by norm_num : 2 ≠ 0)
          rwa [mul_pow, Real.sq_sqrt hε.le] at h1
        rw [radialGaugeSq_of_ne_zero f hy0, hf_eq_unit y hy0]
        calc ‖y‖ ^ 2 / f (‖y‖⁻¹ • y) ^ 2
            ≤ ‖y‖ ^ 2 / (f u₀) ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _)
                (sq_pos_of_pos hm_pos) (pow_le_pow_left₀ hm_pos.le
                (hu₀_min (unit_smul_mem_sphere hy0)) 2)
          _ < (ε * (f u₀) ^ 2) / (f u₀) ^ 2 := div_lt_div_of_pos_right hsq (sq_pos_of_pos hm_pos)
          _ = ε := mul_div_cancel_right₀ ε (pow_ne_zero 2 hm_pos.ne')
    · have hconst : radialGaugeSq f = fun _ ↦ (0 : ℝ) := funext fun y ↦ by
        by_cases hy : y = 0
        · simp [hy]
        · exact (hne ⟨‖y‖⁻¹ • y, unit_smul_mem_sphere hy⟩).elim
      rw [hconst]; exact continuousAt_const
  · have hunit : ContinuousOn (fun y : E ↦ ‖y‖⁻¹ • y) ({0}ᶜ : Set E) :=
      (continuous_norm.continuousOn.inv₀ fun _ hy ↦ norm_ne_zero_iff.mpr hy).smul continuousOn_id
    have hcont_quot : ContinuousOn (fun y : E ↦ ‖y‖ ^ 2 / (f (‖y‖⁻¹ • y)) ^ 2) ({0}ᶜ : Set E) :=
      (continuous_norm.pow 2).continuousOn.div
        ((hf_cont.comp hunit fun _ hy ↦ unit_smul_mem_sphere hy).pow 2)
        fun _ hy ↦ pow_ne_zero 2 (hf_pos _ (unit_smul_mem_sphere hy)).ne'
    refine (hcont_quot.continuousAt (isOpen_ne.mem_nhds hx)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [radialGaugeSq_of_ne_zero f hy, hf_eq_unit y hy]

/-- For a nonnegative `0`-homogeneous profile `f`, `radialSublevelSet f` coincides with
`Convex.starSetOfSphereFun` applied to the restriction of `f` to the unit sphere. -/
theorem radialSublevelSet_eq_starSetOfSphereFun {f : E → ℝ}
    (hf_nonneg : ∀ u : sphere (0 : E) 1, 0 ≤ f u.1)
    (hf_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, f (t • x) = f x) :
    radialSublevelSet f = starSetOfSphereFun (fun u : sphere (0 : E) 1 ↦ f u.1) := by
  ext x
  simp only [mem_radialSublevelSet, mem_starSetOfSphereFun]
  by_cases hx : x = 0
  · subst hx
    simp only [true_or, norm_zero, zero_smul, true_iff]
    exact fun u _ ↦ hf_nonneg u
  · simp only [hx, false_or]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let ux : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, unit_smul_mem_sphere hx⟩
    have hfx_eq : f x = f ux.1 := by
      simpa [ux, norm_smul_unit_eq_self hx] using hf_hom hx_pos ux.1 (ne_zero_of_mem_sphere ux.2)
    refine ⟨fun hle u hu ↦ ?_, fun h ↦ hfx_eq ▸ h ux (norm_smul_unit_eq_self hx).symm⟩
    have heq : u = ux := Subtype.ext (by
      calc u.1 = ‖x‖⁻¹ • (‖x‖ • u.1) := (inv_smul_smul₀ hx_pos.ne' u.1).symm
        _ = ‖x‖⁻¹ • x := congrArg (‖x‖⁻¹ • ·) hu.symm)
    rwa [heq, ← hfx_eq]

section RadialSublevelBody

variable [ProperSpace E] (f : E → ℝ)
  (hf_cont : ContinuousOn f ({0}ᶜ : Set E))
  (hf_pos : ∀ x ≠ 0, 0 < f x)
  (hf_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, f (t • x) = f x)
  (hconv : ConvexOn ℝ Set.univ (radialGaugeSq f))

/-- The bundled `ConvexBody E` determined by a continuous, strictly positive, `0`-homogeneous
radial profile `f : E → ℝ` whose squared radial gauge is convex on `Set.univ`. -/
def radialSublevelBody : ConvexBody E where
  carrier := radialSublevelSet f
  convex' := by
    have heq : radialSublevelSet f = {x : E | radialGaugeSq f x ≤ 1} :=
      Set.ext fun _ ↦ mem_radialSublevelSet_iff_radialGaugeSq_le_one hf_pos
    rw [heq]
    simpa [mem_univ, true_and] using hconv.convex_le 1
  isCompact' := by
    have hnn : ∀ u : sphere (0 : E) 1, 0 ≤ f u.1 :=
      fun u ↦ (hf_pos u.1 (ne_zero_of_mem_sphere u.2)).le
    rw [radialSublevelSet_eq_starSetOfSphereFun hnn hf_hom]
    exact (isStarBody_starSetOfSphereFun (continuousOn_iff_continuous_domRestrict.mp
      (hf_cont.mono fun _ hu ↦ ne_zero_of_mem_sphere hu))
      fun u ↦ hf_pos u.1 (ne_zero_of_mem_sphere u.2)).isCompact
  nonempty' := ⟨0, zero_mem_radialSublevelSet f⟩

/-- Definitional unfolding of the carrier of `Convex.radialSublevelBody`. -/
theorem radialSublevelBody_def :
    (radialSublevelBody f hf_cont hf_pos hf_hom hconv).carrier = radialSublevelSet f := by rfl

@[simp, grind =]
theorem coe_radialSublevelBody :
    ((radialSublevelBody f hf_cont hf_pos hf_hom hconv : ConvexBody E) : Set E) =
      radialSublevelSet f := by rfl

/-- The convex body `Convex.radialSublevelBody` is a star body. -/
theorem isStarBody_radialSublevelBody :
    IsStarBody ((radialSublevelBody f hf_cont hf_pos hf_hom hconv : ConvexBody E) : Set E) := by
  have hnn : ∀ u : sphere (0 : E) 1, 0 ≤ f u.1 :=
    fun u ↦ (hf_pos u.1 (ne_zero_of_mem_sphere u.2)).le
  rw [coe_radialSublevelBody, radialSublevelSet_eq_starSetOfSphereFun hnn hf_hom]
  exact isStarBody_starSetOfSphereFun (continuousOn_iff_continuous_domRestrict.mp
    (hf_cont.mono fun _ hu ↦ ne_zero_of_mem_sphere hu))
    fun u ↦ hf_pos u.1 (ne_zero_of_mem_sphere u.2)

/-- The origin belongs to the interior of `Convex.radialSublevelBody`. -/
theorem zero_mem_interior_radialSublevelBody :
    (0 : E) ∈ interior
      ((radialSublevelBody f hf_cont hf_pos hf_hom hconv : ConvexBody E) : Set E) :=
  (isStarBody_radialSublevelBody f hf_cont hf_pos hf_hom hconv).zero_mem_interior

/-- On the unit sphere, the radial function of `Convex.radialSublevelBody` equals `f`. -/
theorem radialFun_radialSublevelBody {u : E} (hu : u ∈ sphere (0 : E) 1) :
    radialFun ((radialSublevelBody f hf_cont hf_pos hf_hom hconv : ConvexBody E) : Set E) u =
      f u := by
  have hnn : ∀ v : sphere (0 : E) 1, 0 ≤ f v.1 :=
    fun v ↦ (hf_pos v.1 (ne_zero_of_mem_sphere v.2)).le
  rw [coe_radialSublevelBody, radialSublevelSet_eq_starSetOfSphereFun hnn hf_hom]
  exact radialFun_starSetOfSphereFun hnn ⟨u, hu⟩

/-- On nonzero vectors `x ≠ 0`, the radial function of `Convex.radialSublevelBody` equals
`f x / ‖x‖`. -/
theorem radialFun_radialSublevelBody_ne_zero {x : E} (hx : x ≠ 0) :
    radialFun ((radialSublevelBody f hf_cont hf_pos hf_hom hconv : ConvexBody E) : Set E) x =
      f x / ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu := unit_smul_mem_sphere hx
  have hsmul := radialFun_smul_pos
    ((radialSublevelBody f hf_cont hf_pos hf_hom hconv : ConvexBody E) : Set E) hpos (‖x‖⁻¹ • x)
  rw [norm_smul_unit_eq_self hx] at hsmul
  rw [hsmul, radialFun_radialSublevelBody f hf_cont hf_pos hf_hom hconv hu,
    hf_hom (inv_pos.mpr hpos) x hx, div_eq_inv_mul]

end RadialSublevelBody

end RadialGaugeNormed

/-! ### Homogeneity of gradient and Hessian, and Koldobsky--Yaskin perturbation theorem -/

section Homogeneity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Positive `1`-homogeneity of the gradient of a positive `2`-homogeneous function on `{0}ᶜ`. -/
theorem gradient_smul_pos_of_homogeneous_two {F : E → ℝ}
    (hF_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, F (t • x) = t ^ 2 * F x)
    {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    ∇ F (t • x) = t • ∇ F x := by
  have heq : (fun y ↦ F (t • y)) =ᶠ[𝓝 x] ((t ^ 2 : ℝ) • F) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simpa [smul_eq_mul] using hF_hom ht y hy
  have hfderiv : fderiv ℝ (fun y ↦ F (t • y)) x = fderiv ℝ ((t ^ 2 : ℝ) • F) x := heq.fderiv_eq
  have : Invertible (t ^ 2 : ℝ) := invertibleOfNonzero (pow_ne_zero 2 ht.ne')
  rw [fderiv_comp_scale F ht.ne' x, fderiv_const_smul_of_invertible (t ^ 2 : ℝ)] at hfderiv
  have hfd : fderiv ℝ F (t • x) = t • fderiv ℝ F x := by
    calc fderiv ℝ F (t • x)
        = t⁻¹ • (t • fderiv ℝ F (t • x)) := (inv_smul_smul₀ ht.ne' _).symm
      _ = t⁻¹ • (t ^ 2 • fderiv ℝ F x) := by rw [hfderiv]
      _ = t • fderiv ℝ F x := by rw [smul_smul]; congr 1; field_simp [ht.ne']
  rw [gradient, gradient, hfd, map_smul]

/-- Positive `0`-homogeneity of the Hessian `fderiv ℝ (∇ F)` of a positive `2`-homogeneous function
on `{0}ᶜ`. -/
theorem fderiv_gradient_smul_pos_of_homogeneous_two {F : E → ℝ}
    (hF_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, F (t • x) = t ^ 2 * F x)
    {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (∇ F) (t • x) = fderiv ℝ (∇ F) x := by
  have heq : (fun y ↦ ∇ F (t • y)) =ᶠ[𝓝 x] (t • ∇ F) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact gradient_smul_pos_of_homogeneous_two hF_hom ht hy
  have hfderiv : fderiv ℝ (fun y ↦ ∇ F (t • y)) x = fderiv ℝ (t • ∇ F) x := heq.fderiv_eq
  have : Invertible t := invertibleOfNonzero ht.ne'
  rw [fderiv_comp_scale (∇ F) ht.ne' x, fderiv_const_smul_of_invertible t] at hfderiv
  calc fderiv ℝ (∇ F) (t • x)
      = t⁻¹ • (t • fderiv ℝ (∇ F) (t • x)) := (inv_smul_smul₀ ht.ne' _).symm
    _ = t⁻¹ • (t • fderiv ℝ (∇ F) x) := by rw [hfderiv]
    _ = fderiv ℝ (∇ F) x := inv_smul_smul₀ ht.ne' _

end Homogeneity

section Perturbation

private lemma hasFDerivAt_gradient_slice {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Φ : ℝ × E → ℝ} {ε : ℝ} {x : E}
    (hΦ : ContDiffAt ℝ 2 Φ (ε, x)) (v w : E) :
    ⟪fderiv ℝ (∇ (fun z ↦ Φ (ε, z))) x v, w⟫_ℝ =
      fderiv ℝ (fderiv ℝ Φ) (ε, x) (0, v) (0, w) := by
  set F : E → ℝ := fun z ↦ Φ (ε, z)
  set inrCLM : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hι : ∀ z : E, HasFDerivAt (fun y : E ↦ (ε, y)) inrCLM z := fun z ↦
    (hasFDerivAt_const ε z).prodMk (hasFDerivAt_id z)
  have hF_fd : ∀ᶠ z in 𝓝 x, fderiv ℝ F z = (fderiv ℝ Φ (ε, z)).comp inrCLM := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (hΦ.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (hι z)).fderiv
  have hΦ_fd_diff : DifferentiableAt ℝ (fderiv ℝ Φ) (ε, x) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  set precompCLM : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip inrCLM
  have hF_fd_has : HasFDerivAt (fderiv ℝ F)
      (precompCLM.comp ((fderiv ℝ (fderiv ℝ Φ) (ε, x)).comp inrCLM)) x :=
    (precompCLM.hasFDerivAt.comp x (hΦ_fd_diff.hasFDerivAt.comp x (hι x))).congr_of_eventuallyEq
      hF_fd
  set toDualInv : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_has : HasFDerivAt (∇ F)
      (toDualInv.comp (precompCLM.comp ((fderiv ℝ (fderiv ℝ Φ) (ε, x)).comp inrCLM))) x :=
    toDualInv.hasFDerivAt.comp x hF_fd_has
  rw [hgrad_has.fderiv]
  simp only [ContinuousLinearMap.comp_apply, toDualInv, precompCLM,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, inrCLM,
    ContinuousLinearMap.inr_apply]
  change ⟪(toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ Φ) (ε, x) (0, v)).comp
    (ContinuousLinearMap.inr ℝ ℝ E)), w⟫_ℝ = _
  rw [← toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  simp

/-- **Koldobsky--Yaskin small-$C^2$ radial perturbation convexity theorem.**
In a finite-dimensional real inner product space `E` of dimension at least `2`, let `f₀, g : E → ℝ`
be `0`-homogeneous and `C²` on `E \ {0}`, with `f₀ > 0` on the unit sphere. If the Hessian of
`radialGaugeSq f₀` is uniformly coercive on the unit sphere, i.e.,
`∃ c > 0, ∀ x ∈ sphere 0 1, ∀ v, c * ‖v‖^2 ≤ ⟪fderiv ℝ (∇ (radialGaugeSq f₀)) x v, v⟫_ℝ`,
then there exists `ε₀ > 0` such that for every `ε` with `|ε| < ε₀`:
1. `f₀ x + ε * g x > 0` for all `x ≠ 0`, and
2. `radialGaugeSq (fun x ↦ f₀ x + ε * g x)` is convex on `Set.univ`. -/
theorem exists_pos_convexOn_radialGaugeSq_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {f₀ g : E → ℝ}
    (hf₀_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, f₀ (t • x) = f₀ x)
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = g x)
    (hf₀_c2 : ContDiffOn ℝ 2 f₀ ({0}ᶜ : Set E))
    (hg_c2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set E))
    (hf₀_pos : ∀ x ∈ sphere (0 : E) 1, 0 < f₀ x)
    (hcoerc : ∃ c > 0, ∀ x ∈ sphere (0 : E) 1, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ (radialGaugeSq f₀)) x v, v⟫_ℝ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      (∀ x ≠ 0, 0 < f₀ x + ε * g x) ∧
      ConvexOn ℝ Set.univ (radialGaugeSq (fun x ↦ f₀ x + ε * g x)) := by
  obtain ⟨c, hc_pos, hc⟩ := hcoerc
  set V : Set (ℝ × E) := {p : ℝ × E | p.2 ≠ 0}
  have hV_open : IsOpen V := isOpen_ne.preimage continuous_snd
  set h : ℝ × E → ℝ := fun p ↦ f₀ p.2 + p.1 * g p.2
  have hh_c2 : ContDiffOn ℝ 2 h V :=
    (hf₀_c2.comp contDiffOn_snd fun _ hp ↦ hp).add
      (contDiffOn_fst.mul (hg_c2.comp contDiffOn_snd fun _ hp ↦ hp))
  set W : Set (ℝ × E) := {p : ℝ × E | p.2 ≠ 0 ∧ 0 < h p}
  have hW_open : IsOpen W := hh_c2.continuousOn.isOpen_inter_preimage hV_open isOpen_Ioi
  set Φ : ℝ × E → ℝ := fun p ↦ ‖p.2‖ ^ 2 / (h p) ^ 2
  have hΦ_c2 : ContDiffOn ℝ 2 Φ W := by
    have hnum : ContDiffOn ℝ 2 (fun p : ℝ × E ↦ ‖p.2‖ ^ 2) W := by
      have : (fun p : ℝ × E ↦ ‖p.2‖ ^ 2) = fun p : ℝ × E ↦ ⟪p.2, p.2⟫_ℝ :=
        funext fun p ↦ (real_inner_self_eq_norm_sq p.2).symm
      rw [this]
      exact (contDiff_snd.inner ℝ contDiff_snd).contDiffOn
    have hW_sub : W ⊆ V := fun _ hp ↦ hp.1
    exact hnum.div ((hh_c2.mono hW_sub).pow 2) fun _ hp ↦ pow_ne_zero 2 hp.2.ne'
  set HΦ : ℝ × E → (ℝ × E) →L[ℝ] ((ℝ × E) →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ Φ)
  have hHΦ_cont : ∀ p ∈ W, ContinuousAt HΦ p := fun p hp ↦
    ((hΦ_c2.contDiffAt (hW_open.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)
      ).continuousAt_fderiv one_ne_zero
  set proj0 : ℝ × E → ℝ × E := fun p ↦ (0, p.2)
  set W₀ : Set (ℝ × E) := W ∩ proj0 ⁻¹' W
  set O : Set (ℝ × E) := W₀ ∩ (fun p : ℝ × E ↦ ‖HΦ p - HΦ (proj0 p)‖) ⁻¹' Iio c
  have hO_open : IsOpen O := by
    have hW₀_open : IsOpen W₀ :=
      hW_open.inter (hW_open.preimage (continuous_const.prodMk continuous_snd))
    have hcont_diff : ContinuousOn (fun p : ℝ × E ↦ ‖HΦ p - HΦ (proj0 p)‖) W₀ := fun p hp ↦
      ((hHΦ_cont p hp.1).sub ((hHΦ_cont (proj0 p) hp.2).comp
        (f := proj0) (continuous_const.prodMk continuous_snd).continuousAt)).norm.continuousWithinAt
    exact hcont_diff.isOpen_inter_preimage hW₀_open isOpen_Iio
  have hsub : ({(0 : ℝ)} ×ˢ sphere (0 : E) 1) ⊆ O := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    obtain rfl : ε = 0 := hε
    have hmemW : ((0 : ℝ), x) ∈ W := ⟨ne_zero_of_mem_sphere hx, by simpa [h] using hf₀_pos x hx⟩
    exact ⟨⟨hmemW, hmemW⟩, by simpa [proj0, sub_self, norm_zero] using hc_pos⟩
  obtain ⟨U, V', hU_open, -, h0U, hSV', hprod⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      (isCompact_sphere (0 : E) 1) hO_open hsub
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.isOpen_iff.mp hU_open 0 (h0U rfl)
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hεU : ε ∈ U := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hε)
  have hhom_eps : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, f₀ (t • x) + ε * g (t • x) = f₀ x + ε * g x :=
    fun ht x hx ↦ by rw [hf₀_hom ht x hx, hg_hom ht x hx]
  have hpos_sph : ∀ u ∈ sphere (0 : E) 1, 0 < f₀ u + ε * g u := fun u hu ↦
    (hprod (mk_mem_prod hεU (hSV' hu))).1.1.2
  have hpos_ne : ∀ x ≠ 0, 0 < f₀ x + ε * g x := fun x hx ↦ by
    have h1 := hpos_sph (‖x‖⁻¹ • x) (unit_smul_mem_sphere hx)
    have h2 := hhom_eps (norm_pos_iff.mpr hx) (‖x‖⁻¹ • x)
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx)
    rw [norm_smul_unit_eq_self hx] at h2
    rwa [h2]
  refine ⟨hpos_ne, ?_⟩
  set fε : E → ℝ := fun x ↦ f₀ x + ε * g x
  set Fε : E → ℝ := radialGaugeSq fε
  have hFε_cont : Continuous Fε := continuous_radialGaugeSq
    ((hf₀_c2.continuousOn.add (continuousOn_const.mul hg_c2.continuousOn)).mono
      fun _ hu ↦ ne_zero_of_mem_sphere hu) hpos_sph hhom_eps
  have hslice_eq : ∀ y ≠ 0, Fε =ᶠ[𝓝 y] fun z ↦ Φ (ε, z) := fun y hy ↦
    eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz ↦ radialGaugeSq_of_ne_zero fε hz
  have hΦ_at_eps : ∀ y ≠ 0, ContDiffAt ℝ 2 Φ (ε, y) := fun y hy ↦
    hΦ_c2.contDiffAt (hW_open.mem_nhds ⟨hy, hpos_ne y hy⟩)
  have hFε_c2 : ∀ y ≠ 0, ContDiffAt ℝ 2 Fε y := fun y hy ↦
    ((hΦ_at_eps y hy).comp y (contDiff_const.prodMk contDiff_id).contDiffAt).congr_of_eventuallyEq
      (hslice_eq y hy)
  have hhess_sph : ∀ u ∈ sphere (0 : E) 1, ∀ v : E, 0 ≤ ⟪fderiv ℝ (∇ Fε) u v, v⟫_ℝ := by
    intro u hu v
    have hu_ne : u ≠ 0 := ne_zero_of_mem_sphere hu
    have hO_mem : (ε, u) ∈ O := hprod (mk_mem_prod hεU (hSV' hu))
    have hFε_eq : ⟪fderiv ℝ (∇ Fε) u v, v⟫_ℝ = HΦ (ε, u) (0, v) (0, v) := by
      rw [(hslice_eq u hu_ne).gradient.fderiv_eq]
      exact hasFDerivAt_gradient_slice (hΦ_at_eps u hu_ne) v v
    have hF0_eq : ⟪fderiv ℝ (∇ (radialGaugeSq f₀)) u v, v⟫_ℝ = HΦ (0, u) (0, v) (0, v) := by
      have h0eq : radialGaugeSq f₀ =ᶠ[𝓝 u] fun z ↦ Φ (0, z) :=
        eventually_of_mem (isOpen_ne.mem_nhds hu_ne) fun z hz ↦ by
          rw [radialGaugeSq_of_ne_zero f₀ hz]; simp [Φ, h]
      rw [h0eq.gradient.fderiv_eq]
      exact hasFDerivAt_gradient_slice (hΦ_c2.contDiffAt (hW_open.mem_nhds hO_mem.1.2)) v v
    have hdiff_bound : |HΦ (ε, u) (0, v) (0, v) - HΦ (0, u) (0, v) (0, v)| ≤
        ‖HΦ (ε, u) - HΦ (0, u)‖ * ‖v‖ ^ 2 := by
      change |(HΦ (ε, u) - HΦ (0, u)) (0, v) (0, v)| ≤ _
      rw [← Real.norm_eq_abs]
      have hv_norm : ‖((0 : ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
      calc ‖(HΦ (ε, u) - HΦ (0, u)) (0, v) (0, v)‖
          ≤ ‖(HΦ (ε, u) - HΦ (0, u)) (0, v)‖ * ‖((0 : ℝ), v)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖HΦ (ε, u) - HΦ (0, u)‖ * ‖((0 : ℝ), v)‖) * ‖((0 : ℝ), v)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖HΦ (ε, u) - HΦ (0, u)‖ * ‖v‖ ^ 2 := by rw [hv_norm]; ring
    have hnorm_lt : ‖HΦ (ε, u) - HΦ (0, u)‖ < c := hO_mem.2
    have hbase : c * ‖v‖ ^ 2 ≤ HΦ (0, u) (0, v) (0, v) := hF0_eq ▸ hc u hu v
    have hneg := (abs_le.mp (hdiff_bound.trans
      (mul_le_mul_of_nonneg_right hnorm_lt.le (sq_nonneg _)))).1
    rw [hFε_eq]; linarith
  refine convexOn_univ_of_hasFDerivAt_gradient_punctured hdim hFε_cont
    (fun y hy ↦ (hFε_c2 y hy).differentiableAt (by norm_num))
    (fun y hy ↦ ((hFε_c2 y hy).gradient_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero |>.hasFDerivAt)
    fun y hy v ↦ ?_
  have hFε_hom : ∀ {t : ℝ}, 0 < t → ∀ z ≠ 0, Fε (t • z) = t ^ 2 * Fε z := fun ht z _ ↦
    radialGaugeSq_smul_pos (f := fε) hhom_eps ht z
  have hhom := fderiv_gradient_smul_pos_of_homogeneous_two hFε_hom (norm_pos_iff.mpr hy)
    (ne_zero_of_mem_sphere (unit_smul_mem_sphere hy))
  rw [norm_smul_unit_eq_self hy] at hhom
  rw [hhom]
  exact hhess_sph (‖y‖⁻¹ • y) (unit_smul_mem_sphere hy) v

end Perturbation

/-! ### Quadratic-form radial profiles and ellipsoidal perturbation corollary -/

section QuadraticForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial profile `x ↦ ‖x‖ / √⟪A x, x⟫_ℝ` (with value `0` at `0`) of the ellipsoid
`{x | ⟪A x, x⟫_ℝ ≤ 1}` determined by a continuous linear operator `A : E →L[ℝ] E`. -/
noncomputable def quadraticRadialFun (A : E →L[ℝ] E) (x : E) : ℝ :=
  if ‖x‖ = 0 then 0 else ‖x‖ / Real.sqrt ⟪A x, x⟫_ℝ

/-- Definitional unfolding of `Convex.quadraticRadialFun`. -/
theorem quadraticRadialFun_def (A : E →L[ℝ] E) (x : E) :
    quadraticRadialFun A x = if ‖x‖ = 0 then 0 else ‖x‖ / Real.sqrt ⟪A x, x⟫_ℝ := by rfl

@[simp, grind =]
theorem quadraticRadialFun_zero (A : E →L[ℝ] E) : quadraticRadialFun A (0 : E) = 0 := by
  simp [quadraticRadialFun_def]

theorem quadraticRadialFun_of_ne_zero (A : E →L[ℝ] E) {x : E} (hx : x ≠ 0) :
    quadraticRadialFun A x = ‖x‖ / Real.sqrt ⟪A x, x⟫_ℝ := by
  simp [quadraticRadialFun_def, norm_eq_zero, hx]

theorem quadraticRadialFun_pos {A : E →L[ℝ] E}
    (hApos : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) {x : E} (hx : x ≠ 0) :
    0 < quadraticRadialFun A x := by
  rw [quadraticRadialFun_of_ne_zero A hx]
  exact div_pos (norm_pos_iff.mpr hx) (Real.sqrt_pos.mpr (hApos x hx))

/-- Positive `0`-homogeneity of `Convex.quadraticRadialFun A` on `{0}ᶜ`. -/
theorem quadraticRadialFun_smul_pos (A : E →L[ℝ] E)
    {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) :
    quadraticRadialFun A (t • x) = quadraticRadialFun A x := by
  rw [quadraticRadialFun_of_ne_zero A (smul_ne_zero ht.ne' hx),
    quadraticRadialFun_of_ne_zero A hx, norm_smul, Real.norm_of_nonneg ht.le,
    map_smul, real_inner_smul_left, real_inner_smul_right,
    show t * (t * ⟪A x, x⟫_ℝ) = t ^ 2 * ⟪A x, x⟫_ℝ by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le, mul_div_mul_left _ _ ht.ne']

/-- The squared radial gauge of `Convex.quadraticRadialFun A` equals `x ↦ ⟪A x, x⟫_ℝ`. -/
theorem radialGaugeSq_quadraticRadialFun {A : E →L[ℝ] E}
    (hApos : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : E) :
    radialGaugeSq (quadraticRadialFun A) x = ⟪A x, x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radialGaugeSq_of_ne_zero _ hx, quadraticRadialFun_of_ne_zero A hx, div_pow,
      Real.sq_sqrt (hApos x hx).le]
    have hnorm : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    field_simp [hnorm]

/-- Smoothness (`ContDiffOn ℝ 2`) of `Convex.quadraticRadialFun A` on `{0}ᶜ` when `A` is strictly
positive definite. -/
theorem contDiffOn_quadraticRadialFun {A : E →L[ℝ] E}
    (hApos : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) :
    ContDiffOn ℝ 2 (quadraticRadialFun A) ({0}ᶜ : Set E) := by
  have hq : ContDiff ℝ 2 (fun x : E ↦ ⟪A x, x⟫_ℝ) := A.contDiff.inner ℝ contDiff_id
  intro x (hne : x ≠ 0)
  have hdiv : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ / Real.sqrt ⟪A y, y⟫_ℝ) x :=
    (contDiffAt_norm ℝ hne).div (hq.contDiffAt.sqrt (hApos x hne).ne')
      (Real.sqrt_pos.mpr (hApos x hne)).ne'
  refine (hdiv.congr_of_eventuallyEq ?_).contDiffWithinAt
  exact eventually_of_mem (isOpen_ne.mem_nhds hne) fun y hy ↦ quadraticRadialFun_of_ne_zero A hy

/-- The gradient of `x ↦ ⟪A x, x⟫_ℝ` for a symmetric continuous linear operator `A` is `2 • A x`. -/
theorem hasGradientAt_inner_self [CompleteSpace E] {A : E →L[ℝ] E}
    (hAsymm : A.toLinearMap.IsSymmetric) (x : E) :
    HasGradientAt (fun y : E ↦ ⟪A y, y⟫_ℝ) ((2 : ℝ) • A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (A.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, toDual_apply_apply,
    real_inner_smul_left]
  have hsym : ⟪A v, x⟫_ℝ = ⟪v, A x⟫_ℝ := hAsymm v x
  rw [hsym, real_inner_comm v (A x)]
  ring

/-- Formula for the gradient of `x ↦ ⟪A x, x⟫_ℝ` when `A` is symmetric. -/
theorem gradient_inner_self [CompleteSpace E] {A : E →L[ℝ] E}
    (hAsymm : A.toLinearMap.IsSymmetric) (x : E) :
    ∇ (fun y : E ↦ ⟪A y, y⟫_ℝ) x = (2 : ℝ) • A x :=
  (hasGradientAt_inner_self hAsymm x).gradient

/-- The Hessian `fderiv ℝ (∇ (fun y ↦ ⟪A y, y⟫_ℝ))` of a symmetric quadratic form is `2 • A`. -/
theorem fderiv_gradient_inner_self [CompleteSpace E] {A : E →L[ℝ] E}
    (hAsymm : A.toLinearMap.IsSymmetric) (x : E) :
    fderiv ℝ (∇ (fun y : E ↦ ⟪A y, y⟫_ℝ)) x = (2 : ℝ) • A := by
  rw [show ∇ (fun y : E ↦ ⟪A y, y⟫_ℝ) = ((2 : ℝ) • A : E →L[ℝ] E) from
    funext (gradient_inner_self hAsymm)]
  exact ((2 : ℝ) • A).fderiv

/-- The Hessian of `radialGaugeSq (quadraticRadialFun A)` is constantly `2 • A` for any symmetric
strictly positive-definite continuous linear operator `A`. -/
theorem fderiv_gradient_radialGaugeSq_quadraticRadialFun [CompleteSpace E] {A : E →L[ℝ] E}
    (hAsymm : A.toLinearMap.IsSymmetric) (hApos : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ) (x : E) :
    fderiv ℝ (∇ (radialGaugeSq (quadraticRadialFun A))) x = (2 : ℝ) • A := by
  rw [show radialGaugeSq (quadraticRadialFun A) = fun y ↦ ⟪A y, y⟫_ℝ from
    funext (radialGaugeSq_quadraticRadialFun hApos)]
  exact fderiv_gradient_inner_self hAsymm x

/-- **Quadratic-form perturbation corollary.** Let `A : E →L[ℝ] E` be symmetric and strictly
positive-definite on a finite-dimensional real inner product space `E` with `2 ≤ finrank ℝ E`.
Then for any `0`-homogeneous `g : E → ℝ` with `ContDiffOn ℝ 2 g {0}ᶜ`, there exists `ε₀ > 0`
such that for every `|ε| < ε₀`, the perturbed radial profile `quadraticRadialFun A + ε • g` is
strictly positive on `E \ {0}` and its squared radial gauge is convex on `Set.univ`. -/
theorem exists_pos_convexOn_radialGaugeSq_quadratic_add [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E}
    (hAsymm : A.toLinearMap.IsSymmetric)
    (hAcoerc : ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ)
    {g : E → ℝ}
    (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = g x)
    (hg_c2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set E)) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      (∀ x ≠ 0, 0 < quadraticRadialFun A x + ε * g x) ∧
      ConvexOn ℝ Set.univ (radialGaugeSq (fun x ↦ quadraticRadialFun A x + ε * g x)) := by
  obtain ⟨c, hc_pos, hc⟩ := hAcoerc
  have hApos : ∀ x ≠ 0, 0 < ⟪A x, x⟫_ℝ := fun x hx ↦
    lt_of_lt_of_le (mul_pos hc_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hc x)
  refine exists_pos_convexOn_radialGaugeSq_add hdim
    (fun ht _ hx ↦ quadraticRadialFun_smul_pos A ht hx) hg_hom
    (contDiffOn_quadraticRadialFun hApos) hg_c2
    (fun x hx ↦ quadraticRadialFun_pos hApos (ne_zero_of_mem_sphere hx)) ?_
  refine ⟨2 * c, by linarith, fun x _ v ↦ ?_⟩
  rw [fderiv_gradient_radialGaugeSq_quadraticRadialFun hAsymm hApos x,
    smul_apply, real_inner_smul_left]
  nlinarith [hc v]

end QuadraticForm

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Positive witness for `Convex.posPartCube` at a negative argument. -/
theorem posPartCube_neg_one : posPartCube (-1) = 0 :=
  posPartCube_of_nonpos (by norm_num)

/-- Positive witness for `Convex.posPartCube` at a positive argument. -/
theorem posPartCube_two : posPartCube 2 = 8 := by
  rw [posPartCube_of_nonneg (by norm_num)]; norm_num

/-- **Sharpness of `2 ≤ Module.finrank ℝ E` in the punctured-space Hessian criterion.**
On `ℝ` (where `Module.finrank ℝ ℝ = 1`), the function `F x = -|x|` is continuous, differentiable on
`{0}ᶜ`, and has constant-zero Hessian `H x = 0` (hence `0 ≤ ⟪H x v, v⟫_ℝ`) on `{0}ᶜ`, yet `F` is
not convex on `Set.univ`. -/
theorem negAbs_punctured_hessian_nonneg_and_not_convexOn :
    let F : ℝ → ℝ := fun x ↦ -|x|
    Module.finrank ℝ ℝ = 1 ∧
      Continuous F ∧
      (∀ x ≠ 0, DifferentiableAt ℝ F x) ∧
      (∀ x ≠ 0, HasFDerivAt (∇ F) (0 : ℝ →L[ℝ] ℝ) x) ∧
      (∀ x ≠ 0, ∀ v : ℝ, 0 ≤ ⟪(0 : ℝ →L[ℝ] ℝ) v, v⟫_ℝ) ∧
      ¬ ConvexOn ℝ Set.univ F := by
  intro F
  have hneg_ev : ∀ {x : ℝ}, x < 0 → F =ᶠ[𝓝 x] fun y : ℝ ↦ y := fun hx ↦
    eventually_of_mem (isOpen_Iio.mem_nhds hx) fun y (hy : y < 0) ↦ by simp [F, abs_of_neg hy]
  have hpos_ev : ∀ {x : ℝ}, 0 < x → F =ᶠ[𝓝 x] fun y : ℝ ↦ -y := fun hx ↦
    eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y (hy : 0 < y) ↦ by simp [F, abs_of_pos hy]
  refine ⟨Module.finrank_self ℝ, continuous_abs.neg, ?_, ?_, fun _ _ _ ↦ by simp, ?_⟩
  · intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact differentiableAt_id.congr_of_eventuallyEq (hneg_ev hlt)
    · exact differentiableAt_id.neg.congr_of_eventuallyEq (hpos_ev hgt)
  · intro x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y (hy : y < 0) ↦ by
          have hd : HasDerivAt F 1 y := (hasDerivAt_id y).congr_of_eventuallyEq (hneg_ev hy)
          simp [gradient_eq_deriv, hd.deriv])
    · exact (hasFDerivAt_const (-1 : ℝ) x).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun y (hy : 0 < y) ↦ by
          have hd : HasDerivAt F (-1) y := (hasDerivAt_id y).neg.congr_of_eventuallyEq (hpos_ev hy)
          simp [gradient_eq_deriv, hd.deriv])
  · intro hconv
    have hineq := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [F, smul_eq_mul] at hineq
    norm_num at hineq

/-- **Nontrivial 2D positive witness.** Perturbing the unit disk in `EuclideanSpace ℝ (Fin 2)` by
the $C^2$ $0$-homogeneous bump `g x = posPartCube (⟪e₀, x⟫_ℝ / ‖x‖)` produces a strictly positive
family of convex bodies with `0` in their interior and exact radial function
`1 + ε * posPartCube (u 0)` on the unit circle. -/
theorem exists_convexBody_perturbed_unitDisk_finTwo :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ K : ConvexBody E, (0 : E) ∈ interior (K : Set E) ∧
        ∀ u ∈ sphere (0 : E) 1,
          radialFun (K : Set E) u = 1 + ε * posPartCube ⟪e₀, u⟫_ℝ := by
  intro E e₀
  set g : E → ℝ := fun x ↦ posPartCube (⟪e₀, x⟫_ℝ / ‖x‖)
  have hdim : 2 ≤ Module.finrank ℝ E := by simp [E]
  have hAsymm : (ContinuousLinearMap.id ℝ E).toLinearMap.IsSymmetric := fun _ _ ↦ rfl
  have hAcoerc : ∃ c > 0, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪ContinuousLinearMap.id ℝ E v, v⟫_ℝ :=
    ⟨1, zero_lt_one, fun v ↦ by simp⟩
  have hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, g (t • x) = g x := fun ht x _ ↦ by
    simp only [g, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le]
    rw [mul_div_mul_left _ _ ht.ne']
  have hg_c2 : ContDiffOn ℝ 2 g ({0}ᶜ : Set E) := fun x (hne : x ≠ 0) ↦
    (contDiff_posPartCube.contDiffAt.comp x
      ((innerSL ℝ e₀).contDiff.contDiffAt.div (contDiffAt_norm ℝ hne)
        (norm_ne_zero_iff.mpr hne))).contDiffWithinAt
  obtain ⟨ε₀, hε₀, hpert⟩ :=
    exists_pos_convexOn_radialGaugeSq_quadratic_add hdim hAsymm hAcoerc hg_hom hg_c2
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hpos, hconv⟩ := hpert ε hε
  set fε : E → ℝ := fun x ↦ quadraticRadialFun (ContinuousLinearMap.id ℝ E) x + ε * g x
  have hApos : ∀ x : E, x ≠ 0 → 0 < ⟪ContinuousLinearMap.id ℝ E x, x⟫_ℝ := fun x hx ↦ by
    simpa [real_inner_self_eq_norm_sq] using sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hfε_cont : ContinuousOn fε ({0}ᶜ : Set E) :=
    (contDiffOn_quadraticRadialFun hApos).continuousOn.add
      (continuousOn_const.mul hg_c2.continuousOn)
  have hfε_hom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, fε (t • x) = fε x := fun ht x hx ↦ by
    simp only [fε, quadraticRadialFun_smul_pos _ ht hx, hg_hom ht x hx]
  refine ⟨radialSublevelBody fε hfε_cont hpos hfε_hom hconv,
    zero_mem_interior_radialSublevelBody fε hfε_cont hpos hfε_hom hconv, fun u hu ↦ ?_⟩
  rw [radialFun_radialSublevelBody fε hfε_cont hpos hfε_hom hconv hu]
  have hunorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  simp [fε, g, quadraticRadialFun_of_ne_zero _ (ne_zero_of_mem_sphere hu), hunorm]

end Witnesses

end Convex

