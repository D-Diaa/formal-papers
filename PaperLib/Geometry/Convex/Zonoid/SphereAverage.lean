/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.Zonoid.CosineTransform
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Geometry.Convex.Tomography.Basic
import PaperLib.Geometry.Symmetrization.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Uniform Sphere Cosine Transform and Support-Function Ball Inclusion Bounds

Exact evaluation of the spherical cosine transform of the normalized uniform probability measure on
the unit sphere $\mathbb{S}(E)$ of a finite-dimensional real inner product space $E$, together with
complete inner-product support-function characterization of ball inclusions and linear images of
convex bodies:

- **Spherical average projection constant (`PaperLib.ConvexBody.sphereAbsProjConst`)**: the
  dimension-dependent constant
  $c_r = \Gamma(r / 2) / (\sqrt{\pi}\,\Gamma((r + 1) / 2))$ ($r \ge 1$, with $c_0 = 0$), satisfying
  $c_1 = 1$, $c_2 = 2 / \pi$, $c_3 = 1 / 2$, the two-step recurrence
  $c_{r + 2} = \frac{r}{r + 1} c_r$, positivity for $r \ge 1$, and $c_r \le 1$ (with $c_r < 1$ for
  $r \ge 2$).
- **Uniform sphere cosine transform
  (`PaperLib.ConvexBody.uniformSphereCosineTransform_eq_mul_norm`)**:
  orthogonal invariance (`PaperLib.ConvexBody.uniformSphereCosineTransform_linearIsometryEquiv`,
  `PaperLib.ConvexBody.uniformSphereCosineTransform_eq_of_norm_eq`), exact evaluation
  $T_{\sigma_E}(u) = c_{\dim E} \|u\|$, and identification of the associated cosine zonoid
  `ConvexBody.cosineZonoid (TauCeti.Probability.uniformSphereMeasure E)` as a closed Euclidean ball
  (`PaperLib.ConvexBody.cosineZonoid_uniformSphereMeasure`), illustrated in dimensions `2` and `3`.
- **Support-function ball bounds and linear images**: complementing
  `ConvexBody.le_iff_forall_innerSupportFun_le`, `ConvexBody.innerSupportFun_mono`,
  `ConvexBody.innerSupportFun_closedBall`, and `ConvexBody.innerSupportFun_smul_of_nonneg`, we
  record `PaperLib.ConvexBody.innerSupportFun_closedBall_zero`,
  `PaperLib.ConvexBody.innerSupportFun_closedBall_center`,
  `PaperLib.ConvexBody.closedBall_le_iff_forall_innerSupportFun`,
  `PaperLib.ConvexBody.le_closedBall_iff_forall_innerSupportFun`, their unit-sphere restrictions,
  and functoriality `PaperLib.ConvexBody.innerSupportFun_map` via `ContinuousLinearMap.adjoint`.

## Main definitions

- `PaperLib.ConvexBody.sphereAbsProjConst`: the dimension-dependent spherical absolute-projection
  constant $c_r$.

## Main results

- `PaperLib.ConvexBody.sphereAbsProjConst_def`, `PaperLib.ConvexBody.sphereAbsProjConst_zero`,
  `PaperLib.ConvexBody.sphereAbsProjConst_one`, `PaperLib.ConvexBody.sphereAbsProjConst_two`,
  `PaperLib.ConvexBody.sphereAbsProjConst_three`,
  `PaperLib.ConvexBody.sphereAbsProjConst_add_two`, `PaperLib.ConvexBody.sphereAbsProjConst_pos`,
  `PaperLib.ConvexBody.sphereAbsProjConst_nonneg`,
  `PaperLib.ConvexBody.sphereAbsProjConst_le_one`,
  `PaperLib.ConvexBody.sphereAbsProjConst_lt_one`: exact values, recurrence, positivity, and unit
  bounds for $c_r$.
- `PaperLib.ConvexBody.uniformSphereCosineTransform_linearIsometryEquiv`,
  `PaperLib.ConvexBody.uniformSphereCosineTransform_eq_of_norm_eq`,
  `PaperLib.ConvexBody.uniformSphereCosineTransform_eq_mul_norm`,
  `PaperLib.ConvexBody.cosineZonoid_uniformSphereMeasure`: orthogonal invariance, exact evaluation,
  and cosine-zonoid identification for the uniform sphere measure.
- `PaperLib.ConvexBody.innerSupportFun_closedBall_zero`,
  `PaperLib.ConvexBody.innerSupportFun_closedBall_center`,
  `PaperLib.ConvexBody.closedBall_le_iff_forall_innerSupportFun`,
  `PaperLib.ConvexBody.le_closedBall_iff_forall_innerSupportFun`,
  `PaperLib.ConvexBody.closedBall_le_iff_forall_sphere_innerSupportFun`,
  `PaperLib.ConvexBody.le_closedBall_iff_forall_sphere_innerSupportFun`,
  `PaperLib.ConvexBody.innerSupportFun_map`: support-function ball characterizations and adjoint
  functoriality.
- `PaperLib.ConvexBody.uniformSphereCosineTransform_euclideanFinTwo`,
  `PaperLib.ConvexBody.uniformSphereCosineTransform_euclideanFinThree`,
  `PaperLib.ConvexBody.cosineZonoid_uniformSphereMeasure_euclideanFinTwo`,
  `PaperLib.ConvexBody.cosineZonoid_uniformSphereMeasure_euclideanFinThree`: explicit evaluations
  on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.

## References

- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications 151, Cambridge University Press, Cambridge, 2014,
  doi:10.1017/cbo9781139003858, ISBN 978-1-107-60101-7.
- R. J. Gardner, *Geometric Tomography*, 2nd ed., Cambridge University Press, 2006,
  doi:10.1017/cbo9781107341029, ISBN 978-0-521-68493-4.
- P. Goodey and W. Weil, *Zonoids and Generalisations*, in *Handbook of Convex Geometry*,
  North-Holland, 1993, pp. 1297–1326, doi:10.1016/b978-0-444-89597-4.50020-2.

## Tags

convex body, zonoid, cosine transform, uniform sphere measure, support function
-/

public section

open ConvexBody Filter InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace PaperLib.ConvexBody

/-! ### Dimension-dependent spherical absolute-projection constant -/

section SphereAbsProjConst

/-- The average absolute inner product $\int_{\mathbb{S}^{r - 1}} |\langle v, u \rangle|\,
\mathrm{d}\sigma_r(v)$ for a unit vector $u$ in an $r$-dimensional real inner product space,
defined for $r \ge 1$ by $\Gamma(r / 2) / (\sqrt{\pi}\,\Gamma((r + 1) / 2))$ and as `0` for
$r = 0$. -/
noncomputable def sphereAbsProjConst (r : ℕ) : ℝ :=
  if r = 0 then 0
  else Real.Gamma ((r : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((r : ℝ) + 1) / 2))

/-- Definitional unfolding of `PaperLib.ConvexBody.sphereAbsProjConst`. -/
theorem sphereAbsProjConst_def (r : ℕ) :
    sphereAbsProjConst r =
      if r = 0 then 0
      else Real.Gamma ((r : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((r : ℝ) + 1) / 2)) :=
  (rfl)

/-- The spherical projection constant vanishes in dimension `0`. -/
@[simp, grind =]
theorem sphereAbsProjConst_zero : sphereAbsProjConst 0 = 0 := by
  simp [sphereAbsProjConst_def]

/-- In dimension `1`, `sphereAbsProjConst 1 = 1`. -/
@[simp, grind =]
theorem sphereAbsProjConst_one : sphereAbsProjConst 1 = 1 := by
  rw [sphereAbsProjConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
  exact hsqrt

/-- In dimension `2`, `sphereAbsProjConst 2 = 2 / Real.pi`. -/
@[simp, grind =]
theorem sphereAbsProjConst_two : sphereAbsProjConst 2 = 2 / Real.pi := by
  rw [sphereAbsProjConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hhalf : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have hthree : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [hhalf, hthree, Real.Gamma_one, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc
    1 / (Real.sqrt Real.pi * ((1 / 2 : ℝ) * Real.sqrt Real.pi))
        = 1 / ((1 / 2 : ℝ) * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
    _ = 1 / ((1 / 2 : ℝ) * Real.pi) := by rw [hsq]
    _ = 2 / Real.pi := by field_simp

/-- Two-step recurrence for `PaperLib.ConvexBody.sphereAbsProjConst`: for $r \ge 1$,
$c_{r + 2} = \frac{r}{r + 1} c_r$. -/
theorem sphereAbsProjConst_add_two {r : ℕ} (hr : 1 ≤ r) :
    sphereAbsProjConst (r + 2) = (r : ℝ) / ((r : ℝ) + 1) * sphereAbsProjConst r := by
  have hr0 : r ≠ 0 := by omega
  have hr2 : r + 2 ≠ 0 := by omega
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [sphereAbsProjConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr2,
    sphereAbsProjConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr0]
  have h1 : ((r + 2 : ℕ) : ℝ) / 2 = (r : ℝ) / 2 + 1 := by push_cast; ring
  have h2 : (((r + 2 : ℕ) : ℝ) + 1) / 2 = ((r : ℝ) + 1) / 2 + 1 := by push_cast; ring
  rw [h1, h2, Real.Gamma_add_one (div_pos hrpos two_pos).ne',
    Real.Gamma_add_one (div_pos (add_pos hrpos one_pos) two_pos).ne']
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hgam : Real.Gamma (((r : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (add_pos hrpos one_pos) two_pos)).ne'
  field_simp

/-- In dimension `3`, `sphereAbsProjConst 3 = 1 / 2`. -/
@[simp, grind =]
theorem sphereAbsProjConst_three : sphereAbsProjConst 3 = 1 / 2 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, sphereAbsProjConst_add_two le_rfl, sphereAbsProjConst_one]
  norm_num

/-- Positivity of `PaperLib.ConvexBody.sphereAbsProjConst` in every positive dimension. -/
theorem sphereAbsProjConst_pos {r : ℕ} (hr : 0 < r) : 0 < sphereAbsProjConst r := by
  rw [sphereAbsProjConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne']
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  exact div_pos (Real.Gamma_pos_of_pos (div_pos hrpos two_pos))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
      (Real.Gamma_pos_of_pos (div_pos (add_pos hrpos one_pos) two_pos)))

/-- Nonnegativity of `PaperLib.ConvexBody.sphereAbsProjConst` for every dimension
$r \in \mathbb{N}$. -/
theorem sphereAbsProjConst_nonneg (r : ℕ) : 0 ≤ sphereAbsProjConst r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact (sphereAbsProjConst_pos hr).le

/-- Upper bound `sphereAbsProjConst r ≤ 1` for every dimension $r \in \mathbb{N}$. -/
theorem sphereAbsProjConst_le_one (r : ℕ) : sphereAbsProjConst r ≤ 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | _ | k
    · simp
    · simp
    · rw [sphereAbsProjConst_two]
      exact (div_le_one Real.pi_pos).mpr Real.two_le_pi
    · rw [show k + 3 = (k + 1) + 2 by omega, sphereAbsProjConst_add_two (by omega)]
      have hratio : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      calc
        ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) * sphereAbsProjConst (k + 1)
            ≤ 1 * sphereAbsProjConst (k + 1) :=
          mul_le_mul_of_nonneg_right hratio (sphereAbsProjConst_nonneg (k + 1))
        _ = sphereAbsProjConst (k + 1) := one_mul _
        _ ≤ 1 := ih (k + 1) (by omega)

/-- Strict upper bound `sphereAbsProjConst r < 1` for every dimension $r \ge 2$. -/
theorem sphereAbsProjConst_lt_one {r : ℕ} (hr : 2 ≤ r) : sphereAbsProjConst r < 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · rw [sphereAbsProjConst_two, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  · have hsub : 1 ≤ r - 2 := by omega
    rw [show r = (r - 2) + 2 by omega, sphereAbsProjConst_add_two hsub]
    have hratio : ((r - 2 : ℕ) : ℝ) / (((r - 2 : ℕ) : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc
      ((r - 2 : ℕ) : ℝ) / (((r - 2 : ℕ) : ℝ) + 1) * sphereAbsProjConst (r - 2)
          < 1 * sphereAbsProjConst (r - 2) :=
        mul_lt_mul_of_pos_right hratio (sphereAbsProjConst_pos (by omega))
      _ = sphereAbsProjConst (r - 2) := one_mul _
      _ ≤ 1 := sphereAbsProjConst_le_one (r - 2)

end SphereAbsProjConst

/-! ### Private unit-sphere normalization and homogeneity helpers -/

private noncomputable def unitNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : u ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩

private lemma norm_mul_unitNormalize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : u ≠ 0) : ‖u‖ • (unitNormalize hu : E) = u := by
  simp [unitNormalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]

private lemma forall_le_iff_forall_sphere_le_of_posHom {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ}
    (hf0 : f 0 = 0) (hf_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ u : E, f (c • u) = c * f u)
    (hg0 : g 0 = 0) (hg_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ u : E, g (c • u) = c * g u) :
    (∀ u : E, f u ≤ g u) ↔ ∀ u : Metric.sphere (0 : E) 1, f u.1 ≤ g u.1 := by
  refine ⟨fun h u ↦ h u.1, fun h u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu, hf0, hg0]
  · have hupos : 0 ≤ ‖u‖ := norm_nonneg u
    have hv := mul_le_mul_of_nonneg_left (h (unitNormalize hu)) hupos
    rw [← hf_smul hupos (unitNormalize hu : E), ← hg_smul hupos (unitNormalize hu : E),
      norm_mul_unitNormalize hu] at hv
    exact hv

/-! ### Uniform sphere cosine transform and cosine zonoid -/

section UniformSphereCosineTransform

/-- Linear isometric equivalences preserve the spherical cosine transform of the uniform sphere
measure. -/
theorem uniformSphereCosineTransform_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (T : E ≃ₗᵢ[ℝ] F) (u : E) :
    sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure F) (T u) =
      sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure E) u := by
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : F) 1 :=
    Subtype.map T fun x hx ↦ by simpa using hx
  have hg : Measurable g := T.continuous.measurable.subtype_map _
  have hint : AEStronglyMeasurable (fun v : Metric.sphere (0 : F) 1 ↦ |⟪(v : F), T u⟫_ℝ|)
      (TauCeti.Probability.uniformSphereMeasure F) :=
    ((continuous_subtype_val.inner continuous_const).abs).aestronglyMeasurable
  rw [sphereCosineTransform_def, sphereCosineTransform_def, ← T.map_uniformSphereMeasure,
    integral_map hg.aemeasurable (T.map_uniformSphereMeasure ▸ hint)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [g, T.inner_map_map]

/-- The uniform sphere cosine transform depends only on the norm of its argument. -/
theorem uniformSphereCosineTransform_eq_of_norm_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u v : E} (huv : ‖u‖ = ‖v‖) :
    sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure E) u =
      sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure E) v := by
  obtain ⟨T, hT⟩ := Convex.exists_linearIsometryEquiv_apply_eq huv
  rw [← hT, uniformSphereCosineTransform_linearIsometryEquiv]

private lemma uniformSphereCosineTransform_unit_eq_of_finrank_eq_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 1)
    (e : Metric.sphere (0 : E) 1) :
    sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure E) (e : E) = 1 := by
  rw [sphereCosineTransform_def]
  have hcomm : (fun v : Metric.sphere (0 : E) 1 ↦ |⟪(v : E), (e : E)⟫_ℝ|) =
      fun v : Metric.sphere (0 : E) 1 ↦ |⟪(e : E), (v : E)⟫_ℝ| :=
    funext fun v ↦ by rw [real_inner_comm]
  have hmeas : Measurable fun v : Metric.sphere (0 : E) 1 ↦ ⟪(e : E), (v : E)⟫_ℝ :=
    (continuous_const.inner continuous_subtype_val).measurable
  rw [hcomm, ← integral_map hmeas.aemeasurable continuous_abs.aestronglyMeasurable,
    TauCeti.Probability.map_inner_uniformSphereMeasure_of_finrank_eq_one hdim e,
    TauCeti.Probability.integral_rademacherMeasure]
  norm_num

private lemma uniformSphereCosineTransform_unit_eq_of_two_le_finrank {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E)
    {w : E} (hw : ‖w‖ = 1) :
    sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure E) w =
      sphereAbsProjConst (Module.finrank ℝ E) := by
  set r : ℕ := Module.finrank ℝ E
  have hsq : (fun v : Metric.sphere (0 : E) 1 ↦ |⟪(v : E), w⟫_ℝ|) =
      fun v : Metric.sphere (0 : E) 1 ↦ (⟪w, (v : E)⟫_ℝ ^ 2) ^ (1 / 2 : ℝ) :=
    funext fun v ↦ by rw [real_inner_comm, ← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow]
  have hcont_pow : Continuous (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  have hmeas_sq : Measurable (fun v : Metric.sphere (0 : E) 1 ↦ ⟪w, (v : E)⟫_ℝ ^ 2) :=
    ((continuous_const.inner continuous_subtype_val).pow 2).measurable
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < ((r : ℝ) - 1) / 2 := by
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hd
    linarith
  have hint_eq : (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) =
      fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * (1 - x) ^ (0 : ℝ) :=
    funext fun x ↦ by rw [Real.rpow_zero, mul_one]
  rw [sphereCosineTransform_def, hsq,
    ← integral_map hmeas_sq.aemeasurable hcont_pow.aestronglyMeasurable,
    TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd w, hw, hint_eq]
  simp only [one_pow, one_mul, Measure.map_id']
  rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα hβ (by norm_num)
    (by linarith), ProbabilityTheory.beta, ProbabilityTheory.beta,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, add_zero, Real.Gamma_one, one_mul,
    show (1 : ℝ) + ((r : ℝ) - 1) / 2 = ((r : ℝ) + 1) / 2 by ring,
    show (1 / 2 : ℝ) + ((r : ℝ) - 1) / 2 = (r : ℝ) / 2 by ring, Real.Gamma_one_half_eq,
    sphereAbsProjConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  have hΓ1 : Real.Gamma (((r : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hΓ2 : Real.Gamma (((r : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ3 : Real.Gamma ((r : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- **Exact evaluation of the uniform sphere cosine transform**: in any finite-dimensional real
inner product space $E$ of dimension $r = \dim_{\mathbb{R}} E$, the spherical cosine transform of
the uniform probability measure $\sigma_E$ satisfies
$T_{\sigma_E}(u) = c_r \|u\|$ for every $u \in E$. -/
theorem uniformSphereCosineTransform_eq_mul_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : E) :
    sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure E) u =
      sphereAbsProjConst (Module.finrank ℝ E) * ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · have : Nontrivial E := ⟨⟨u, 0, hu⟩⟩
    have hpos_dim : 0 < Module.finrank ℝ E := Module.finrank_pos
    let w := unitNormalize hu
    have hw : ‖(w : E)‖ = 1 := norm_eq_of_mem_sphere w
    rw [← norm_mul_unitNormalize hu,
      sphereCosineTransform_smul_of_nonneg _ (norm_nonneg u), norm_smul,
      Real.norm_of_nonneg (norm_nonneg u), hw, mul_one, mul_comm ‖u‖]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos_dim) with h1 | hd
    · have hdim : Module.finrank ℝ E = 1 := h1.symm
      rw [uniformSphereCosineTransform_unit_eq_of_finrank_eq_one hdim w, hdim,
        sphereAbsProjConst_one]
    · rw [uniformSphereCosineTransform_unit_eq_of_two_le_finrank hd hw]

/-- The cosine zonoid generated by the uniform sphere probability measure on $\mathbb{S}(E)$ is the
closed Euclidean ball of radius `sphereAbsProjConst (Module.finrank ℝ E)` centered at the
origin. -/
theorem cosineZonoid_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    cosineZonoid (TauCeti.Probability.uniformSphereMeasure E) =
      closedBall (0 : E) _ (sphereAbsProjConst_nonneg (Module.finrank ℝ E)) := by
  refine (eq_cosineZonoid_of_forall_innerSupportFun_eq fun u ↦ ?_).symm
  rw [innerSupportFun_closedBall (sphereAbsProjConst_nonneg (Module.finrank ℝ E)),
    uniformSphereCosineTransform_eq_mul_norm]

end UniformSphereCosineTransform

/-! ### Support-function ball bounds and linear images -/

section SupportBallBounds

/-- Origin-centered specialization of `innerSupportFun_closedBall_center` (re-exporting
`ConvexBody.innerSupportFun_closedBall` in `PaperLib.ConvexBody`): the inner-product support
function of $\overline{B}(0, r)$ ($r \ge 0$) equals $r \|u\|$. -/
theorem innerSupportFun_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r) (u : E) :
    (closedBall (0 : E) _ hr).innerSupportFun u = r * ‖u‖ :=
  innerSupportFun_closedBall hr u

/-- The inner-product support function of a general closed ball $\overline{B}(x_0, r)$ ($r \ge 0$)
in a finite-dimensional real inner product space equals $\langle x_0, u \rangle + r \|u\|$. -/
@[simp, grind =]
theorem innerSupportFun_closedBall_center {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x₀ : E) {r : ℝ} (hr : 0 ≤ r) (u : E) :
    (closedBall x₀ _ hr).innerSupportFun u = ⟪x₀, u⟫_ℝ + r * ‖u‖ := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall,
    InnerProductSpace.toDual_apply_apply, real_inner_comm, LinearIsometryEquiv.norm_map]

/-- Characterization of $\overline{B}(0, r) \le K$ via the inner-product support function. -/
theorem closedBall_le_iff_forall_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r) {K : ConvexBody E} :
    closedBall (0 : E) _ hr ≤ K ↔ ∀ u : E, r * ‖u‖ ≤ K.innerSupportFun u := by
  simp only [le_iff_forall_innerSupportFun_le, innerSupportFun_closedBall hr]

/-- Characterization of $K \le \overline{B}(0, r)$ via the inner-product support function. -/
theorem le_closedBall_iff_forall_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} {r : ℝ} (hr : 0 ≤ r) :
    K ≤ closedBall (0 : E) _ hr ↔ ∀ u : E, K.innerSupportFun u ≤ r * ‖u‖ := by
  simp only [le_iff_forall_innerSupportFun_le, innerSupportFun_closedBall hr]

/-- Unit-sphere characterization of $\overline{B}(0, r) \le K$ via `innerSupportFun`. -/
theorem closedBall_le_iff_forall_sphere_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r) {K : ConvexBody E} :
    closedBall (0 : E) _ hr ≤ K ↔ ∀ u : Metric.sphere (0 : E) 1, r ≤ K.innerSupportFun u.1 := by
  rw [closedBall_le_iff_forall_innerSupportFun hr, forall_le_iff_forall_sphere_le_of_posHom
    (by simp) (fun {c} hc u ↦ by rw [norm_smul, Real.norm_of_nonneg hc]; ring)
    (by simp) (fun {c} hc u ↦ K.innerSupportFun_smul_of_nonneg u hc)]
  simp_rw [norm_eq_of_mem_sphere, mul_one]

/-- Unit-sphere characterization of $K \le \overline{B}(0, r)$ via `innerSupportFun`. -/
theorem le_closedBall_iff_forall_sphere_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ConvexBody E} {r : ℝ} (hr : 0 ≤ r) :
    K ≤ closedBall (0 : E) _ hr ↔ ∀ u : Metric.sphere (0 : E) 1, K.innerSupportFun u.1 ≤ r := by
  rw [le_closedBall_iff_forall_innerSupportFun hr, forall_le_iff_forall_sphere_le_of_posHom
    (by simp) (fun {c} hc u ↦ K.innerSupportFun_smul_of_nonneg u hc)
    (by simp) (fun {c} hc u ↦ by rw [norm_smul, Real.norm_of_nonneg hc]; ring)]
  simp_rw [norm_eq_of_mem_sphere, mul_one]

/-- Functoriality of the inner-product support function under a continuous linear map between
complete real inner product spaces: $H_{T(K)}(u) = H_K(T^* u)$. -/
@[simp, grind =]
theorem innerSupportFun_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (K : ConvexBody E) (u : F) :
    (K.map T).innerSupportFun u = K.innerSupportFun (T.adjoint u) := by
  rw [innerSupportFun_def, innerSupportFun_def, coe_map]
  congr 1
  ext r
  simp only [mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by rwa [ContinuousLinearMap.adjoint_inner_right]⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨T x, ⟨x, hx, rfl⟩, by rwa [← ContinuousLinearMap.adjoint_inner_right]⟩⟩

end SupportBallBounds

/-! ### Low-dimensional Euclidean specializations -/

section EuclideanSpecializations

/-- In `EuclideanSpace ℝ (Fin 2)`, the uniform sphere cosine transform equals `(2 / π) * ‖u‖`. -/
theorem uniformSphereCosineTransform_euclideanFinTwo (u : EuclideanSpace ℝ (Fin 2)) :
    sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) u =
      (2 / Real.pi) * ‖u‖ := by
  rw [uniformSphereCosineTransform_eq_mul_norm, finrank_euclideanSpace_fin, sphereAbsProjConst_two]

/-- In `EuclideanSpace ℝ (Fin 3)`, the uniform sphere cosine transform equals `(1 / 2) * ‖u‖`. -/
theorem uniformSphereCosineTransform_euclideanFinThree (u : EuclideanSpace ℝ (Fin 3)) :
    sphereCosineTransform (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) u =
      (1 / 2 : ℝ) * ‖u‖ := by
  rw [uniformSphereCosineTransform_eq_mul_norm, finrank_euclideanSpace_fin,
    sphereAbsProjConst_three]

/-- In `EuclideanSpace ℝ (Fin 2)`, the cosine zonoid of the uniform sphere probability measure is
the closed Euclidean ball of radius `2 / π`. -/
theorem cosineZonoid_uniformSphereMeasure_euclideanFinTwo :
    cosineZonoid (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) _ (by positivity : (0 : ℝ) ≤ 2 / Real.pi) := by
  refine (eq_cosineZonoid_of_forall_innerSupportFun_eq fun u ↦ ?_).symm
  rw [innerSupportFun_closedBall (by positivity : (0 : ℝ) ≤ 2 / Real.pi),
    uniformSphereCosineTransform_euclideanFinTwo]

/-- In `EuclideanSpace ℝ (Fin 3)`, the cosine zonoid of the uniform sphere probability measure is
the closed Euclidean ball of radius `1 / 2`. -/
theorem cosineZonoid_uniformSphereMeasure_euclideanFinThree :
    cosineZonoid (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) =
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) _ (by norm_num : (0 : ℝ) ≤ 1 / 2) := by
  refine (eq_cosineZonoid_of_forall_innerSupportFun_eq fun u ↦ ?_).symm
  rw [innerSupportFun_closedBall (by norm_num : (0 : ℝ) ≤ 1 / 2),
    uniformSphereCosineTransform_euclideanFinThree]

end EuclideanSpecializations

end PaperLib.ConvexBody
