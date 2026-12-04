module

public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Straight Boundary Panels and Analytical 2D Laplace Layer Integrals

Layer 3 infrastructure for straight boundary panels in `EuclideanSpace ℝ (Fin 2)` and exact
closed-form evaluation of 2D Laplace constant-element single-layer and double-layer integrals built
over `BoundaryElement.PlanarKernel`.

## Main declarations

* **Straight boundary panels**: `LinePanel`, `LinePanel.length`, `LinePanel.midpoint`,
  `LinePanel.point`, `LinePanel.tangent`, `LinePanel.normal`, `LinePanel.reverse`,
  `LinePanel.length_pos`, `LinePanel.norm_tangent`, `LinePanel.norm_normal`,
  `LinePanel.inner_normal_tangent`, `LinePanel.inner_point_sub_normal_eq_const`.
* **Distance-squared quadratic and discriminant**: `LinePanel.quadA`, `LinePanel.quadB`,
  `LinePanel.quadE`, `LinePanel.quadPoly`, `LinePanel.discriminant`,
  `LinePanel.norm_point_sub_sq_eq_quadPoly`, `LinePanel.discriminant_eq_four_mul_sq`,
  `LinePanel.discriminant_nonneg`, `LinePanel.discriminant_pos_iff`,
  `LinePanel.quadPoly_pos_of_discriminant_pos`.
* **Exact interval integrals**: `intervalIntegral_inv_quadratic_eq`,
  `intervalIntegral_log_quadratic_eq`, `intervalIntegral_log_mul_sq_shift_eq`.
* **Analytical layer integrals**: `singleLayerIntegral`, `doubleLayerIntegral`,
  `singleLayerIntegral_eq_of_discriminant_pos`, `singleLayerIntegral_eq_of_discriminant_zero`,
  `singleLayerIntegral_midpoint`, `doubleLayerIntegral_eq_of_discriminant_pos`,
  `doubleLayerIntegral_eq_zero_of_discriminant_zero`, `doubleLayerIntegral_eq_arctan`,
  `doubleLayerIntegral_eq_arg`.
* **Closed-polygon Gauss-flux sum and witnesses**: `IsClosedPolygon`, `doubleLayerPolygonSum`,
  `reversePolygon`, `exists_int_doubleLayerPolygonSum_eq`,
  `doubleLayerPolygonSum_eq_zero_of_exists_inner_pos`,
  `doubleLayerPolygonSum_eq_of_forall_inner_normal_pos`, `doubleLayerPolygonSum_midpoint_eq_half`,
  `unitSquarePanels`, `regularPolygonVertex`, `regularPolygonVertex_ne_succ`,
  `regularPolygonPanels`, `annulusFlux`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace BoundaryElement

/-! ### Section 1: Straight Boundary Panels and Distance-Squared Quadratics -/

/-- Non-degenerate straight planar boundary panel from `startPt` to `endPt`. -/
@[ext]
structure LinePanel where
  /-- Initial endpoint of the straight boundary panel. -/
  startPt : EuclideanSpace ℝ (Fin 2)
  /-- Terminal endpoint of the straight boundary panel. -/
  endPt : EuclideanSpace ℝ (Fin 2)
  /-- Non-degeneracy: endpoints are distinct so the panel has positive length. -/
  ne : startPt ≠ endPt

namespace LinePanel

/-- Euclidean length $\|p.\mathrm{endPt} - p.\mathrm{startPt}\|$ of a boundary panel. -/
noncomputable def length (p : LinePanel) : ℝ := ‖p.endPt - p.startPt‖
theorem length_def (p : LinePanel) : p.length = ‖p.endPt - p.startPt‖ := rfl
/-- Every straight boundary panel has strictly positive length. -/
theorem length_pos (p : LinePanel) : 0 < p.length := norm_sub_pos_iff.mpr p.ne.symm
/-- Every straight boundary panel has nonzero length. -/
theorem length_ne_zero (p : LinePanel) : p.length ≠ 0 := p.length_pos.ne'
/-- Geometric midpoint $\frac{1}{2}(p.\mathrm{startPt} + p.\mathrm{endPt})$ of a panel. -/
noncomputable def midpoint (p : LinePanel) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (p.startPt + p.endPt)
theorem midpoint_def (p : LinePanel) : p.midpoint = (1 / 2 : ℝ) • (p.startPt + p.endPt) := rfl
/-- Affine parametrization $t \mapsto p.\mathrm{startPt} + t(p.\mathrm{endPt} - p.\mathrm{startPt})$
from `startPt` to `endPt`. -/
def point (p : LinePanel) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p.startPt + t • (p.endPt - p.startPt)
theorem point_def (p : LinePanel) (t : ℝ) :
    p.point t = p.startPt + t • (p.endPt - p.startPt) := rfl
@[simp, grind =] theorem point_apply (p : LinePanel) (t : ℝ) :
    p.point t = p.startPt + t • (p.endPt - p.startPt) := rfl
@[grind =] theorem point_zero (p : LinePanel) : p.point 0 = p.startPt := by simp
@[grind =] theorem point_one (p : LinePanel) : p.point 1 = p.endPt := by simp
@[grind =] theorem point_half (p : LinePanel) : p.point (1 / 2) = p.midpoint := by
  rw [point_def, midpoint_def]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
/-- `LinePanel.point` is a simple open curve on $[0, 1]$. -/
theorem isOpenCurve_point (p : LinePanel) : IsOpenCurve p.point 0 1 := by
  refine ⟨zero_lt_one,
    (continuous_const.add (continuous_id.smul continuous_const)).continuousOn, fun s _ t _ hst ↦ ?_⟩
  have hdiff : (s - t) • (p.endPt - p.startPt) = 0 := by
    simpa [point_def, sub_smul] using sub_eq_zero.mpr hst
  rcases smul_eq_zero.mp hdiff with hst0 | hvec
  · exact sub_eq_zero.mp hst0
  · exact absurd (sub_eq_zero.mp hvec) p.ne.symm

/-- Unit tangent vector $(p.\mathrm{length})^{-1} (p.\mathrm{endPt} - p.\mathrm{startPt})$. -/
noncomputable def tangent (p : LinePanel) : EuclideanSpace ℝ (Fin 2) :=
  p.length⁻¹ • (p.endPt - p.startPt)
theorem tangent_def (p : LinePanel) : p.tangent = p.length⁻¹ • (p.endPt - p.startPt) := rfl
/-- The unit tangent vector has Euclidean norm `1`. -/
theorem norm_tangent (p : LinePanel) : ‖p.tangent‖ = 1 := by
  rw [tangent_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.length_pos.le),
    ← length_def, inv_mul_cancel₀ p.length_ne_zero]
/-- Outward unit normal $p.\mathrm{normal} = (p.\mathrm{length})^{-1}
R(p.\mathrm{endPt} - p.\mathrm{startPt})$. -/
noncomputable def normal (p : LinePanel) : EuclideanSpace ℝ (Fin 2) :=
  p.length⁻¹ • clockwiseRot2D (p.endPt - p.startPt)
theorem normal_def (p : LinePanel) :
    p.normal = p.length⁻¹ • clockwiseRot2D (p.endPt - p.startPt) := rfl
/-- The panel normal matches `BoundaryElement.outerUnitNormalParam`. -/
theorem outerUnitNormalParam_const_eq_normal (p : LinePanel) (t : ℝ) :
    outerUnitNormalParam (fun _ ↦ p.endPt - p.startPt) t = p.normal := by
  rw [outerUnitNormalParam_def, normal_def, length_def]
/-- The panel normal vector has Euclidean norm `1`. -/
theorem norm_normal (p : LinePanel) : ‖p.normal‖ = 1 := by
  rw [normal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.length_pos.le),
    norm_clockwiseRot2D, ← length_def, inv_mul_cancel₀ p.length_ne_zero]
/-- The panel normal and unit tangent vectors are orthogonal. -/
theorem inner_normal_tangent (p : LinePanel) : ⟪p.normal, p.tangent⟫ = 0 := by
  rw [normal_def, tangent_def, inner_smul_left, inner_smul_right,
    real_inner_comm (p.endPt - p.startPt) (clockwiseRot2D (p.endPt - p.startPt)),
    inner_clockwiseRot2D_self, mul_zero, mul_zero]
@[simp, grind =] theorem normal_apply_zero (p : LinePanel) :
    p.normal 0 = p.length⁻¹ * (p.endPt 1 - p.startPt 1) := by simp [normal_def]
@[simp, grind =] theorem normal_apply_one (p : LinePanel) :
    p.normal 1 = -(p.length⁻¹ * (p.endPt 0 - p.startPt 0)) := by
  simp only [normal_def, PiLp.smul_apply, clockwiseRot2D_apply_one, PiLp.sub_apply, smul_eq_mul]
  ring
/-- Constancy of the signed normal offset along the panel line. -/
theorem inner_point_sub_normal_eq_const (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪p.point t - ξ, p.normal⟫ = ⟪p.startPt - ξ, p.normal⟫ := by
  have hdiff : p.point t - ξ = (p.startPt - ξ) + (t * p.length) • p.tangent := by
    rw [point_def, tangent_def, smul_smul, mul_assoc, mul_inv_cancel₀ p.length_ne_zero, mul_one]
    abel
  rw [hdiff, inner_add_left, inner_smul_left, real_inner_comm p.normal p.tangent,
    p.inner_normal_tangent, mul_zero, add_zero]
/-- Leading quadratic coefficient $A = \|p.\mathrm{endPt} - p.\mathrm{startPt}\|^2$. -/
noncomputable def quadA (p : LinePanel) : ℝ := ‖p.endPt - p.startPt‖ ^ 2
theorem quadA_def (p : LinePanel) : p.quadA = ‖p.endPt - p.startPt‖ ^ 2 := rfl
theorem quadA_eq_length_sq (p : LinePanel) : p.quadA = p.length ^ 2 := rfl
theorem quadA_pos (p : LinePanel) : 0 < p.quadA := pow_pos p.length_pos 2

/-- Linear quadratic coefficient $B(\xi) = 2\langle p.\mathrm{startPt} - \xi,
p.\mathrm{endPt} - p.\mathrm{startPt}\rangle$. -/
noncomputable def quadB (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * ⟪p.startPt - ξ, p.endPt - p.startPt⟫
theorem quadB_def (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    p.quadB ξ = 2 * ⟪p.startPt - ξ, p.endPt - p.startPt⟫ := rfl

theorem quadB_eq_two_mul_length_mul_inner_tangent
    (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    p.quadB ξ = 2 * p.length * ⟪p.startPt - ξ, p.tangent⟫ := by
  rw [quadB_def, tangent_def, inner_smul_right,
    show 2 * p.length * (p.length⁻¹ * ⟪p.startPt - ξ, p.endPt - p.startPt⟫) =
      2 * (p.length * p.length⁻¹) * ⟪p.startPt - ξ, p.endPt - p.startPt⟫ by ring,
    mul_inv_cancel₀ p.length_ne_zero, mul_one]

theorem two_mul_quadA_add_quadB (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    2 * p.quadA + p.quadB ξ = 2 * p.length * ⟪p.endPt - ξ, p.tangent⟫ := by
  have hend : p.endPt - ξ = (p.startPt - ξ) + p.length • p.tangent := by
    rw [tangent_def, smul_smul, mul_inv_cancel₀ p.length_ne_zero, one_smul]; abel
  rw [hend, inner_add_left, inner_smul_left,
    show ⟪p.tangent, p.tangent⟫ = 1 by rw [real_inner_self_eq_norm_sq, p.norm_tangent, one_pow],
    starRingEnd_apply, star_trivial, quadA_eq_length_sq,
    p.quadB_eq_two_mul_length_mul_inner_tangent ξ]
  ring

/-- Constant quadratic coefficient $E(\xi) = \|p.\mathrm{startPt} - \xi\|^2$. -/
noncomputable def quadE (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖p.startPt - ξ‖ ^ 2
theorem quadE_def (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    p.quadE ξ = ‖p.startPt - ξ‖ ^ 2 := rfl

/-- Distance-squared quadratic $Q_\xi(t) = A t^2 + B(\xi) t + E(\xi)$. -/
noncomputable def quadPoly (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  p.quadA * t ^ 2 + p.quadB ξ * t + p.quadE ξ
theorem quadPoly_def (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    p.quadPoly ξ t = p.quadA * t ^ 2 + p.quadB ξ * t + p.quadE ξ := rfl
@[simp, grind =] theorem quadPoly_apply (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    p.quadPoly ξ t = p.quadA * t ^ 2 + p.quadB ξ * t + p.quadE ξ := rfl

/-- Exact expansion $\|p.\mathrm{point}(t) - \xi\|^2 = p.\mathrm{quadPoly}\,\xi\,t$. -/
theorem norm_point_sub_sq_eq_quadPoly (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖p.point t - ξ‖ ^ 2 = p.quadPoly ξ t := by
  rw [point_def, show p.startPt + t • (p.endPt - p.startPt) - ξ =
    (p.startPt - ξ) + t • (p.endPt - p.startPt) by abel,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    quadPoly_def, quadA_def, quadB_def, quadE_def]; ring

/-- Nonnegative quadratic discriminant $D(\xi) = 4 A E(\xi) - B(\xi)^2$. -/
noncomputable def discriminant (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * p.quadA * p.quadE ξ - (p.quadB ξ) ^ 2
theorem discriminant_def (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    p.discriminant ξ = 4 * p.quadA * p.quadE ξ - (p.quadB ξ) ^ 2 := rfl

/-- Exact Lagrange identity relating the quadratic discriminant to the normal offset. -/
theorem discriminant_eq_four_mul_sq (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    p.discriminant ξ = 4 * p.length ^ 2 * ⟪p.startPt - ξ, p.normal⟫ ^ 2 := by
  rw [discriminant_def, quadA_def, quadB_def, quadE_def, normal_def, inner_smul_right, ← length_def]
  have hcancel :
      4 * p.length ^ 2 * (p.length⁻¹ * ⟪p.startPt - ξ, clockwiseRot2D (p.endPt - p.startPt)⟫) ^ 2 =
        4 * (p.length * p.length⁻¹) ^ 2 *
          ⟪p.startPt - ξ, clockwiseRot2D (p.endPt - p.startPt)⟫ ^ 2 := by ring
  rw [hcancel, mul_inv_cancel₀ p.length_ne_zero, one_pow, mul_one, length_def,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, star_trivial, clockwiseRot2D_apply_zero,
    clockwiseRot2D_apply_one]; ring

/-- The panel quadratic discriminant is everywhere nonnegative. -/
theorem discriminant_nonneg (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ p.discriminant ξ := by rw [discriminant_eq_four_mul_sq]; positivity

/-- The quadratic discriminant is strictly positive iff $\xi$ is off the panel line. -/
theorem discriminant_pos_iff (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 < p.discriminant ξ ↔ ⟪p.startPt - ξ, p.normal⟫ ≠ 0 := by
  rw [discriminant_eq_four_mul_sq,
    mul_pos_iff_of_pos_left (mul_pos (by norm_num) (pow_pos p.length_pos 2)), sq_pos_iff]

/-- When `0 < p.discriminant ξ`, `p.quadPoly ξ t` is strictly positive for all
$t \in \mathbb{R}$. -/
theorem quadPoly_pos_of_discriminant_pos {p : LinePanel} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hD : 0 < p.discriminant ξ) (t : ℝ) : 0 < p.quadPoly ξ t := by
  have h4A : 0 < 4 * p.quadA := mul_pos (by norm_num) p.quadA_pos
  have hid : 4 * p.quadA * p.quadPoly ξ t =
      (2 * p.quadA * t + p.quadB ξ) ^ 2 + p.discriminant ξ := by
    rw [quadPoly_def, discriminant_def]; ring
  nlinarith [sq_nonneg (2 * p.quadA * t + p.quadB ξ)]

/-- When `p.discriminant ξ = 0`, `p.quadPoly ξ t` factors as a perfect square. -/
theorem quadPoly_eq_of_discriminant_zero {p : LinePanel} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hD : p.discriminant ξ = 0) (t : ℝ) :
    p.quadPoly ξ t = p.quadA * (t + p.quadB ξ / (2 * p.quadA)) ^ 2 := by
  have hA : p.quadA ≠ 0 := p.quadA_pos.ne'
  rw [discriminant_def] at hD; rw [quadPoly_def]; field_simp; linear_combination hD

/-- Orientation-reversed boundary panel from `p.endPt` to `p.startPt`. -/
def reverse (p : LinePanel) : LinePanel where
  startPt := p.endPt
  endPt := p.startPt
  ne := p.ne.symm
@[simp, grind =] theorem length_reverse (p : LinePanel) : p.reverse.length = p.length := by
  rw [length_def, length_def, reverse, norm_sub_rev]
@[simp, grind =] theorem midpoint_reverse (p : LinePanel) : p.reverse.midpoint = p.midpoint := by
  rw [midpoint_def, midpoint_def, reverse, add_comm]
@[grind =] theorem point_reverse (p : LinePanel) (t : ℝ) :
    p.reverse.point t = p.point (1 - t) := by
  rw [point_def, point_def, reverse]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
@[simp, grind =] theorem normal_reverse (p : LinePanel) : p.reverse.normal = -p.normal := by
  rw [normal_def, normal_def, length_reverse, reverse]; ext i; fin_cases i <;> simp <;> ring

end LinePanel

/-! ### Section 2: Exact Antiderivative Interval-Integral Formulas -/

private theorem quad_pos_of_disc_pos {A B E : ℝ} (hA : 0 < A) (hD : 0 < 4 * A * E - B ^ 2)
    (t : ℝ) : 0 < A * t ^ 2 + B * t + E := by
  have hid : 4 * A * (A * t ^ 2 + B * t + E) = (2 * A * t + B) ^ 2 + (4 * A * E - B ^ 2) := by ring
  nlinarith [sq_nonneg (2 * A * t + B)]

private theorem hasDerivAt_arctan_quadratic_arg {A B E : ℝ}
    (hA : 0 < A) (hD : 0 < 4 * A * E - B ^ 2) (t : ℝ) :
    HasDerivAt (fun r ↦ Real.arctan ((2 * A * r + B) / Real.sqrt (4 * A * E - B ^ 2)))
      (Real.sqrt (4 * A * E - B ^ 2) / (2 * (A * t ^ 2 + B * t + E))) t := by
  set s := Real.sqrt (4 * A * E - B ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hs_sq : 4 * A * E - B ^ 2 = s ^ 2 := (Real.sq_sqrt hD.le).symm
  have hpoly_ne : A * t ^ 2 + B * t + E ≠ 0 := (quad_pos_of_disc_pos hA hD t).ne'
  have hA_ne : A ≠ 0 := hA.ne'
  have hlin : HasDerivAt (fun r ↦ (2 * A * r + B) / s) ((2 * A) / s) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 * A)).add_const B).div_const s
  have hden : s ^ 2 + (2 * A * t + B) ^ 2 = 4 * A * (A * t ^ 2 + B * t + E) := by rw [← hs_sq]; ring
  have heq : 1 / (1 + ((2 * A * t + B) / s) ^ 2) * (2 * A / s) =
      s / (2 * (A * t ^ 2 + B * t + E)) := by
    calc _ = (2 * A * s) / (s ^ 2 + (2 * A * t + B) ^ 2) := by field_simp
      _ = (2 * A * s) / (4 * A * (A * t ^ 2 + B * t + E)) := by rw [hden]
      _ = s / (2 * (A * t ^ 2 + B * t + E)) := by field_simp; ring
  exact heq ▸ hlin.arctan

/-- Exact interval integral of the reciprocal positive-discriminant quadratic. -/
theorem intervalIntegral_inv_quadratic_eq {A B E : ℝ}
    (hA : 0 < A) (hD : 0 < 4 * A * E - B ^ 2) :
    ∫ t in (0 : ℝ)..1, (A * t ^ 2 + B * t + E)⁻¹ =
      (2 / Real.sqrt (4 * A * E - B ^ 2)) *
        (Real.arctan ((2 * A + B) / Real.sqrt (4 * A * E - B ^ 2)) -
          Real.arctan (B / Real.sqrt (4 * A * E - B ^ 2))) := by
  set s := Real.sqrt (4 * A * E - B ^ 2)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ (2 / s) * Real.arctan ((2 * A * r + B) / s))
        (A * t ^ 2 + B * t + E)⁻¹ t := fun t _ ↦ by
    have hpoly_ne : A * t ^ 2 + B * t + E ≠ 0 := (quad_pos_of_disc_pos hA hD t).ne'
    have h1 := (hasDerivAt_arctan_quadratic_arg hA hD t).const_mul (2 / s)
    rwa [show (2 / s) * (Real.sqrt (4 * A * E - B ^ 2) / (2 * (A * t ^ 2 + B * t + E))) =
      (A * t ^ 2 + B * t + E)⁻¹ by dsimp only [s]; field_simp] at h1
  have hcont : Continuous (fun t ↦ (A * t ^ 2 + B * t + E)⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun t ↦ (quad_pos_of_disc_pos hA hD t).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, zero_add]; ring

/-- Exact interval integral of the logarithm of a positive-discriminant quadratic. -/
theorem intervalIntegral_log_quadratic_eq {A B E : ℝ}
    (hA : 0 < A) (hD : 0 < 4 * A * E - B ^ 2) :
    ∫ t in (0 : ℝ)..1, Real.log (A * t ^ 2 + B * t + E) =
      (1 + B / (2 * A)) * Real.log (A + B + E) - (B / (2 * A)) * Real.log E - 2 +
        (Real.sqrt (4 * A * E - B ^ 2) / A) *
          (Real.arctan ((2 * A + B) / Real.sqrt (4 * A * E - B ^ 2)) -
            Real.arctan (B / Real.sqrt (4 * A * E - B ^ 2))) := by
  set s := Real.sqrt (4 * A * E - B ^ 2)
  have hs_sq : 4 * A * E - B ^ 2 = s ^ 2 := (Real.sq_sqrt hD.le).symm
  let F : ℝ → ℝ := fun r ↦
    (r + B / (2 * A)) * Real.log (A * r ^ 2 + B * r + E) - 2 * r +
      (s / A) * Real.arctan ((2 * A * r + B) / s)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.log (A * t ^ 2 + B * t + E)) t := fun t _ ↦ by
    have hpoly_ne : A * t ^ 2 + B * t + E ≠ 0 := (quad_pos_of_disc_pos hA hD t).ne'
    have hpoly_deriv : HasDerivAt (fun r ↦ A * r ^ 2 + B * r + E) (2 * A * t + B) t := by
      have hp1 := (hasDerivAt_pow 2 t).const_mul A
      have hp2 : HasDerivAt (fun r ↦ B * r) B t := by simpa using (hasDerivAt_id t).const_mul B
      convert (hp1.add hp2).add_const E using 1; ring
    have hterm1 := ((hasDerivAt_id t).add_const (B / (2 * A))).mul (hpoly_deriv.log hpoly_ne)
    have hterm2 : HasDerivAt (fun r ↦ 2 * r) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hterm3 := (hasDerivAt_arctan_quadratic_arg hA hD t).const_mul (s / A)
    have hA_ne : A ≠ 0 := hA.ne'
    have hnum : (2 * A * t + B) ^ 2 + s ^ 2 = 4 * A * (A * t ^ 2 + B * t + E) := by
      rw [← hs_sq]; ring
    have hden_ne : 2 * A * (A * t ^ 2 + B * t + E) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hA_ne) hpoly_ne
    have hid : (t + B / (2 * A)) * ((2 * A * t + B) / (A * t ^ 2 + B * t + E)) +
        (s / A) * (Real.sqrt (4 * A * E - B ^ 2) / (2 * (A * t ^ 2 + B * t + E))) = 2 := by
      change (t + B / (2 * A)) * ((2 * A * t + B) / (A * t ^ 2 + B * t + E)) +
        (s / A) * (s / (2 * (A * t ^ 2 + B * t + E))) = 2
      calc _ = ((2 * A * t + B) ^ 2 + s ^ 2) / (2 * A * (A * t ^ 2 + B * t + E)) := by field_simp
        _ = (2 * (2 * A * (A * t ^ 2 + B * t + E))) / (2 * A * (A * t ^ 2 + B * t + E)) := by
            rw [hnum]; ring
        _ = 2 := mul_div_cancel_right₀ 2 hden_ne
    have hcomb := (hterm1.sub hterm2).add hterm3
    have hcomb_eq : 1 * Real.log (A * t ^ 2 + B * t + E) +
        (t + B / (2 * A)) * ((2 * A * t + B) / (A * t ^ 2 + B * t + E)) - 2 +
        (s / A) * (Real.sqrt (4 * A * E - B ^ 2) / (2 * (A * t ^ 2 + B * t + E))) =
        Real.log (A * t ^ 2 + B * t + E) := by linarith
    exact hcomb_eq ▸ hcomb
  have hcont : Continuous (fun t ↦ Real.log (A * t ^ 2 + B * t + E)) :=
    Continuous.log (by fun_prop) fun t ↦ (quad_pos_of_disc_pos hA hD t).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  dsimp only [F]; simp only [one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add]; ring

/-- Exact collinear logarithmic integral handling nonsingular, endpoint-singular, and interior-
singular shifts alike for all $A > 0$ and all $c \in \mathbb{R}$. -/
theorem intervalIntegral_log_mul_sq_shift_eq {A : ℝ} (hA : 0 < A) (c : ℝ) :
    ∫ t in (0 : ℝ)..1, Real.log (A * (t + c) ^ 2) =
      2 * (Real.log (Real.sqrt A) + (1 + c) * Real.log |1 + c| - c * Real.log |c| - 1) := by
  set s := Real.sqrt A; have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hlog_eq : ∀ t : ℝ, Real.log (A * (t + c) ^ 2) = 2 * Real.log (s * t + s * c) := fun t ↦ by
    have hsq : A * (t + c) ^ 2 = (s * t + s * c) ^ 2 := by
      have hss : s ^ 2 = A := Real.sq_sqrt hA.le; linear_combination -(t + c) ^ 2 * hss
    rw [hsq, Real.log_pow]; norm_num
  simp_rw [hlog_eq, intervalIntegral.integral_const_mul]
  have hshift := intervalIntegral.mul_integral_comp_mul_add (f := Real.log) (a := 0) (b := 1)
    s (s * c)
  rw [mul_zero, zero_add, mul_one, integral_log] at hshift
  have hmul : ∫ t in (0 : ℝ)..1, Real.log (s * t + s * c) =
      s⁻¹ * ((s + s * c) * Real.log (s + s * c) - (s * c) * Real.log (s * c) -
        (s + s * c) + s * c) := by
    calc _ = s⁻¹ * (s * ∫ t in (0 : ℝ)..1, Real.log (s * t + s * c)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
      _ = _ := by rw [hshift]
  have hterm (x : ℝ) : x * Real.log (s * x) = x * Real.log s + x * Real.log |x| := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.log_mul hs_ne hx, Real.log_abs]; ring
  rw [hmul, show s + s * c = s * (1 + c) by ring,
    show s⁻¹ * ((s * (1 + c)) * Real.log (s * (1 + c)) - (s * c) * Real.log (s * c) -
      s * (1 + c) + s * c) =
      (s⁻¹ * s) * ((1 + c) * Real.log (s * (1 + c)) - c * Real.log (s * c) - 1) by ring,
    inv_mul_cancel₀ hs_ne, one_mul, hterm (1 + c), hterm c]; ring

/-! ### Section 3: Panel Single-Layer and Double-Layer Integrals -/

/-- Constant-element single-layer panel integral
$\ell_p \int_0^1 G(p.\mathrm{point}(t), \xi)\,\mathrm{d}t$. -/
noncomputable def singleLayerIntegral (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p.length * ∫ t in (0 : ℝ)..1, singleLayerKernel (p.point t) ξ
theorem singleLayerIntegral_def (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    singleLayerIntegral p ξ = p.length * ∫ t in (0 : ℝ)..1, singleLayerKernel (p.point t) ξ := rfl
@[simp, grind =] theorem singleLayerIntegral_apply (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    singleLayerIntegral p ξ = p.length * ∫ t in (0 : ℝ)..1, singleLayerKernel (p.point t) ξ := rfl

/-- Orientation reversal preserves the constant-element single-layer panel integral. -/
theorem singleLayerIntegral_reverse (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    singleLayerIntegral p.reverse ξ = singleLayerIntegral p ξ := by
  rw [singleLayerIntegral_def, singleLayerIntegral_def, LinePanel.length_reverse]
  simp_rw [LinePanel.point_reverse]
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ singleLayerKernel (p.point t) ξ) 1]; norm_num

/-- Constant-element double-layer panel integral
$\ell_p \int_0^1 K(p.\mathrm{point}(t), \xi, p.\mathrm{normal})\,\mathrm{d}t$. -/
noncomputable def doubleLayerIntegral (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p.length * ∫ t in (0 : ℝ)..1, doubleLayerKernel (p.point t) ξ p.normal
theorem doubleLayerIntegral_def (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerIntegral p ξ =
      p.length * ∫ t in (0 : ℝ)..1, doubleLayerKernel (p.point t) ξ p.normal := rfl
@[simp, grind =] theorem doubleLayerIntegral_apply (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerIntegral p ξ =
      p.length * ∫ t in (0 : ℝ)..1, doubleLayerKernel (p.point t) ξ p.normal := rfl

/-- Orientation reversal negates the constant-element double-layer panel integral. -/
theorem doubleLayerIntegral_reverse (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerIntegral p.reverse ξ = -doubleLayerIntegral p ξ := by
  rw [doubleLayerIntegral_def, doubleLayerIntegral_def, LinePanel.length_reverse]
  simp_rw [LinePanel.point_reverse, LinePanel.normal_reverse, doubleLayerKernel_def,
    inner_neg_right, neg_div, mul_neg]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left
      (fun t ↦ (1 / (2 * Real.pi)) * (⟪p.point t - ξ, p.normal⟫ / ‖p.point t - ξ‖ ^ 2)) 1]
  norm_num

private theorem singleLayerKernel_point_eq_log_quadPoly
    (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    singleLayerKernel (p.point t) ξ = -(1 / (4 * Real.pi)) * Real.log (p.quadPoly ξ t) := by
  rw [singleLayerKernel_def, show Real.log ‖p.point t - ξ‖ =
      (1 / 2) * Real.log (‖p.point t - ξ‖ ^ 2) by rw [Real.log_pow]; ring,
    p.norm_point_sub_sq_eq_quadPoly]; ring

/-- Analytical formula for `singleLayerIntegral` when `0 < p.discriminant ξ`. -/
theorem singleLayerIntegral_eq_of_discriminant_pos
    (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (hD : 0 < p.discriminant ξ) :
    singleLayerIntegral p ξ =
      -(p.length / (4 * Real.pi)) *
        ((1 + p.quadB ξ / (2 * p.quadA)) * Real.log (p.quadA + p.quadB ξ + p.quadE ξ) -
          (p.quadB ξ / (2 * p.quadA)) * Real.log (p.quadE ξ) - 2 +
          (Real.sqrt (p.discriminant ξ) / p.quadA) *
            (Real.arctan ((2 * p.quadA + p.quadB ξ) / Real.sqrt (p.discriminant ξ)) -
              Real.arctan (p.quadB ξ / Real.sqrt (p.discriminant ξ)))) := by
  rw [singleLayerIntegral_def]
  simp_rw [singleLayerKernel_point_eq_log_quadPoly, intervalIntegral.integral_const_mul,
    LinePanel.quadPoly_def]
  rw [intervalIntegral_log_quadratic_eq p.quadA_pos
    (by simpa [LinePanel.discriminant_def] using hD), ← LinePanel.discriminant_def]; ring

/-- Analytical formula for `singleLayerIntegral` in the collinear case `p.discriminant ξ = 0`. -/
theorem singleLayerIntegral_eq_of_discriminant_zero
    (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (hD : p.discriminant ξ = 0) :
    singleLayerIntegral p ξ =
      -(p.length / (2 * Real.pi)) *
        (Real.log p.length +
          (1 + p.quadB ξ / (2 * p.quadA)) * Real.log |1 + p.quadB ξ / (2 * p.quadA)| -
          (p.quadB ξ / (2 * p.quadA)) * Real.log |p.quadB ξ / (2 * p.quadA)| - 1) := by
  have hker : ∀ t : ℝ, singleLayerKernel (p.point t) ξ =
      -(1 / (4 * Real.pi)) * Real.log (p.quadA * (t + p.quadB ξ / (2 * p.quadA)) ^ 2) := fun t ↦ by
    rw [singleLayerKernel_point_eq_log_quadPoly, p.quadPoly_eq_of_discriminant_zero hD t]
  rw [singleLayerIntegral_def]; simp_rw [hker, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_log_mul_sq_shift_eq p.quadA_pos (p.quadB ξ / (2 * p.quadA)),
    p.quadA_eq_length_sq, Real.sqrt_sq p.length_pos.le]; ring

/-- Exact self-panel midpoint value of the single-layer integral. -/
theorem singleLayerIntegral_midpoint (p : LinePanel) :
    singleLayerIntegral p p.midpoint =
      (p.length / (2 * Real.pi)) * (1 - Real.log (p.length / 2)) := by
  have hsub : p.startPt - p.midpoint = -(1 / 2 : ℝ) • (p.endPt - p.startPt) := by
    rw [LinePanel.midpoint_def]; ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hnorm0 : ⟪p.startPt - p.midpoint, p.normal⟫ = 0 := by
    rw [hsub, inner_smul_left, LinePanel.normal_def, inner_smul_right, inner_clockwiseRot2D_self,
      mul_zero, mul_zero]
  have hD : p.discriminant p.midpoint = 0 := by rw [p.discriminant_eq_four_mul_sq, hnorm0]; ring
  have hBA : p.quadB p.midpoint / (2 * p.quadA) = -(1 / 2 : ℝ) := by
    rw [LinePanel.quadB_def, hsub, inner_smul_left, real_inner_self_eq_norm_sq, LinePanel.quadA_def]
    simp only [starRingEnd_apply, star_trivial, ← LinePanel.length_def]
    field_simp [p.length_ne_zero]
  rw [singleLayerIntegral_eq_of_discriminant_zero p p.midpoint hD, hBA,
    show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num,
    show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num,
    show Real.log p.length + 1 / 2 * Real.log (1 / 2) - -(1 / 2) * Real.log (1 / 2) - 1 =
      Real.log p.length + Real.log (1 / 2) - 1 by ring,
    ← Real.log_mul p.length_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0),
    show p.length * (1 / 2 : ℝ) = p.length / 2 by ring]; ring

/-- Analytical formula for `doubleLayerIntegral` when `0 < p.discriminant ξ`. -/
theorem doubleLayerIntegral_eq_of_discriminant_pos
    (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (hD : 0 < p.discriminant ξ) :
    doubleLayerIntegral p ξ =
      (p.length * ⟪p.startPt - ξ, p.normal⟫ / (Real.pi * Real.sqrt (p.discriminant ξ))) *
        (Real.arctan ((2 * p.quadA + p.quadB ξ) / Real.sqrt (p.discriminant ξ)) -
          Real.arctan (p.quadB ξ / Real.sqrt (p.discriminant ξ))) := by
  have hker : ∀ t : ℝ, doubleLayerKernel (p.point t) ξ p.normal =
      (⟪p.startPt - ξ, p.normal⟫ / (2 * Real.pi)) * (p.quadPoly ξ t)⁻¹ := fun t ↦ by
    rw [doubleLayerKernel_def, p.inner_point_sub_normal_eq_const, p.norm_point_sub_sq_eq_quadPoly]
    ring
  rw [doubleLayerIntegral_def]
  simp_rw [hker, intervalIntegral.integral_const_mul, LinePanel.quadPoly_def]
  rw [intervalIntegral_inv_quadratic_eq p.quadA_pos
    (by simpa [LinePanel.discriminant_def] using hD), ← LinePanel.discriminant_def]; ring

/-- The double-layer panel integral vanishes whenever `p.discriminant ξ = 0`. -/
theorem doubleLayerIntegral_eq_zero_of_discriminant_zero
    (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) (hD : p.discriminant ξ = 0) :
    doubleLayerIntegral p ξ = 0 := by
  have h4l : 4 * p.length ^ 2 ≠ 0 := (mul_pos (by norm_num) (pow_pos p.length_pos 2)).ne'
  have h0 : ⟪p.startPt - ξ, p.normal⟫ = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp ((hD ▸ p.discriminant_eq_four_mul_sq ξ).symm)).resolve_left h4l)
  have hker : ∀ t : ℝ, doubleLayerKernel (p.point t) ξ p.normal = 0 := fun t ↦ by
    rw [doubleLayerKernel_def, p.inner_point_sub_normal_eq_const, h0, zero_div, mul_zero]
  rw [doubleLayerIntegral_def]; simp only [hker, intervalIntegral.integral_zero, mul_zero]

private theorem toComplex_mul_star_normal (p : LinePanel) (u : EuclideanSpace ℝ (Fin 2)) :
    toComplex u * star (toComplex p.normal) =
      ((⟪u, p.normal⟫ : ℝ) : ℂ) + ((⟪u, p.tangent⟫ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp only [Complex.mul_re, toComplex_re, toComplex_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  · simp only [Complex.mul_im, toComplex_re, toComplex_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.add_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      Complex.ofReal_re, zero_add, add_zero]
    rw [p.normal_apply_zero, p.normal_apply_one, LinePanel.tangent_def,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, star_trivial]; ring

private theorem complex_arg_div_eq_sub {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (hdiff : Complex.arg w - Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (w / z) = Complex.arg w - Complex.arg z := by
  have hnorm : 0 < ‖w‖ / ‖z‖ := div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hz)
  have heq : w / z = (((‖w‖ / ‖z‖ : ℝ) : ℂ) *
      (Complex.cos ((Complex.arg w - Complex.arg z : ℝ) : ℂ) +
        Complex.sin ((Complex.arg w - Complex.arg z : ℝ) : ℂ) * Complex.I)) := by
    conv_lhs =>
      rw [(Complex.norm_mul_exp_arg_mul_I w).symm, (Complex.norm_mul_exp_arg_mul_I z).symm]
    rw [← Complex.exp_mul_I, Complex.ofReal_sub, sub_mul, Complex.exp_sub]; push_cast; ring
  rw [heq]; exact Complex.arg_mul_cos_add_sin_mul_I hnorm hdiff

private theorem arctan_sub_arctan_eq_arg_div (a b : ℝ) :
    Real.arctan b - Real.arctan a =
      Complex.arg ((1 + (b : ℂ) * Complex.I) / (1 + (a : ℂ) * Complex.I)) := by
  have hne : ∀ x : ℝ, (1 + (x : ℂ) * Complex.I) ≠ 0 := fun x h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have harg (x : ℝ) : Complex.arg (1 + (x : ℂ) * Complex.I) = Real.arctan x := by
    have hpos : 0 < Real.sqrt (1 + x ^ 2) := by positivity
    have hsq_ne : Real.sqrt (1 + x ^ 2) ≠ 0 := hpos.ne'
    have hre : Real.sqrt (1 + x ^ 2) * Real.cos (Real.arctan x) = 1 := by
      rw [Real.cos_arctan]; field_simp
    have him : Real.sqrt (1 + x ^ 2) * Real.sin (Real.arctan x) = x := by
      rw [Real.sin_arctan]; field_simp
    have hmul : (1 + (x : ℂ) * Complex.I) = (Real.sqrt (1 + x ^ 2) : ℂ) *
        (Complex.cos (Real.arctan x) + Complex.sin (Real.arctan x) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; apply Complex.ext
      · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.mul_im, zero_add, zero_mul, sub_zero]; exact hre.symm
      · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
          Complex.add_re, Complex.mul_re, sub_self, zero_mul]; exact him.symm
    rw [hmul]; have hx := Real.arctan_mem_Ioo x
    exact Complex.arg_mul_cos_add_sin_mul_I hpos
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
  have ha := Real.arctan_mem_Ioo a; have hb := Real.arctan_mem_Ioo b
  rw [complex_arg_div_eq_sub (hne b) (hne a) (by
    rw [harg b, harg a]; exact ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩),
    harg b, harg a]

/-- Signed-angle arctangent formula for `doubleLayerIntegral` when $\xi$ is off the panel line. -/
theorem doubleLayerIntegral_eq_arctan {p : LinePanel} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hd : ⟪p.startPt - ξ, p.normal⟫ ≠ 0) :
    doubleLayerIntegral p ξ =
      (1 / (2 * Real.pi)) *
        (Real.arctan (⟪p.endPt - ξ, p.tangent⟫ / ⟪p.startPt - ξ, p.normal⟫) -
          Real.arctan (⟪p.startPt - ξ, p.tangent⟫ / ⟪p.startPt - ξ, p.normal⟫)) := by
  set d := ⟪p.startPt - ξ, p.normal⟫
  have hD : 0 < p.discriminant ξ := (p.discriminant_pos_iff ξ).mpr hd
  have hL : p.length ≠ 0 := p.length_ne_zero
  have hsqrt : Real.sqrt (p.discriminant ξ) = 2 * p.length * |d| := by
    rw [p.discriminant_eq_four_mul_sq,
      show 4 * p.length ^ 2 * d ^ 2 = (2 * p.length * |d|) ^ 2 by
        rw [mul_pow, mul_pow, sq_abs]; ring,
      Real.sqrt_sq (mul_nonneg (by linarith [p.length_pos]) (abs_nonneg d))]
  rw [doubleLayerIntegral_eq_of_discriminant_pos p ξ hD, hsqrt, p.two_mul_quadA_add_quadB ξ,
    p.quadB_eq_two_mul_length_mul_inner_tangent ξ]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · rw [abs_of_neg hneg, show 2 * p.length * ⟪p.endPt - ξ, p.tangent⟫ / (2 * p.length * -d) =
        -(⟪p.endPt - ξ, p.tangent⟫ / d) by field_simp,
      show 2 * p.length * ⟪p.startPt - ξ, p.tangent⟫ / (2 * p.length * -d) =
        -(⟪p.startPt - ξ, p.tangent⟫ / d) by field_simp,
      show p.length * d / (Real.pi * (2 * p.length * -d)) = -(1 / (2 * Real.pi)) by field_simp,
      Real.arctan_neg, Real.arctan_neg]; ring
  · rw [abs_of_pos hpos, show 2 * p.length * ⟪p.endPt - ξ, p.tangent⟫ / (2 * p.length * d) =
        ⟪p.endPt - ξ, p.tangent⟫ / d by field_simp,
      show 2 * p.length * ⟪p.startPt - ξ, p.tangent⟫ / (2 * p.length * d) =
        ⟪p.startPt - ξ, p.tangent⟫ / d by field_simp,
      show p.length * d / (Real.pi * (2 * p.length * d)) = 1 / (2 * Real.pi) by field_simp]

/-- Exact complex signed-angle formula for `doubleLayerIntegral`. -/
theorem doubleLayerIntegral_eq_arg {p : LinePanel} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hd : ⟪p.startPt - ξ, p.normal⟫ ≠ 0) :
    doubleLayerIntegral p ξ =
      (1 / (2 * Real.pi)) * Complex.arg (toComplex (p.endPt - ξ) / toComplex (p.startPt - ξ)) := by
  set d := ⟪p.startPt - ξ, p.normal⟫
  have hν_ne : star (toComplex p.normal) ≠ 0 := by
    rw [star_ne_zero]; intro h0
    have hn := p.norm_normal; rw [← norm_toComplex, h0, norm_zero] at hn; norm_num at hn
  have hd_c : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hstart : (toComplex (p.startPt - ξ) * star (toComplex p.normal)) / (d : ℂ) =
      1 + ((⟪p.startPt - ξ, p.tangent⟫ / d : ℝ) : ℂ) * Complex.I := by
    rw [toComplex_mul_star_normal, add_div, div_self hd_c, Complex.ofReal_div]; ring
  have hend : (toComplex (p.endPt - ξ) * star (toComplex p.normal)) / (d : ℂ) =
      1 + ((⟪p.endPt - ξ, p.tangent⟫ / d : ℝ) : ℂ) * Complex.I := by
    have hdn : ⟪p.endPt - ξ, p.normal⟫ = d := by simpa using p.inner_point_sub_normal_eq_const ξ 1
    rw [toComplex_mul_star_normal, hdn, add_div, div_self hd_c, Complex.ofReal_div]; ring
  have hdiv : toComplex (p.endPt - ξ) / toComplex (p.startPt - ξ) =
      (1 + ((⟪p.endPt - ξ, p.tangent⟫ / d : ℝ) : ℂ) * Complex.I) /
        (1 + ((⟪p.startPt - ξ, p.tangent⟫ / d : ℝ) : ℂ) * Complex.I) := by
    rw [← hend, ← hstart]; field_simp [hν_ne, hd_c]
  rw [doubleLayerIntegral_eq_arctan hd, hdiv,
    arctan_sub_arctan_eq_arg_div (⟪p.startPt - ξ, p.tangent⟫ / d) (⟪p.endPt - ξ, p.tangent⟫ / d)]

/-- Strict positivity of `doubleLayerIntegral p ξ` when $\xi$ lies on the positive normal side. -/
theorem doubleLayerIntegral_pos_of_inner_pos {p : LinePanel} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hd : 0 < ⟪p.startPt - ξ, p.normal⟫) : 0 < doubleLayerIntegral p ξ := by
  rw [doubleLayerIntegral_eq_arctan hd.ne']
  have hlt : ⟪p.startPt - ξ, p.tangent⟫ < ⟪p.endPt - ξ, p.tangent⟫ := by
    have hdiff : ⟪p.endPt - ξ, p.tangent⟫ - ⟪p.startPt - ξ, p.tangent⟫ = p.length := by
      rw [← inner_sub_left, show (p.endPt - ξ) - (p.startPt - ξ) = p.length • p.tangent by
        rw [LinePanel.tangent_def, smul_smul, mul_inv_cancel₀ p.length_ne_zero, one_smul]; abel,
        inner_smul_left, real_inner_self_eq_norm_sq, p.norm_tangent]; simp
    linarith [p.length_pos]
  exact mul_pos (by positivity)
    (sub_pos.mpr (Real.arctan_strictMono (div_lt_div_of_pos_right hlt hd)))

/-- Strict bound $|I_2(p, \xi)| < \frac{1}{2}$ for every panel $p$ and field point $\xi$. -/
theorem abs_doubleLayerIntegral_lt_half (p : LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    |doubleLayerIntegral p ξ| < 1 / 2 := by
  by_cases hd : ⟪p.startPt - ξ, p.normal⟫ = 0
  · rw [doubleLayerIntegral_eq_zero_of_discriminant_zero p ξ
      (by rw [p.discriminant_eq_four_mul_sq, hd]; ring), abs_zero]; norm_num
  · rw [doubleLayerIntegral_eq_arctan hd, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    have ha := Real.arctan_mem_Ioo (⟪p.startPt - ξ, p.tangent⟫ / ⟪p.startPt - ξ, p.normal⟫)
    have hb := Real.arctan_mem_Ioo (⟪p.endPt - ξ, p.tangent⟫ / ⟪p.startPt - ξ, p.normal⟫)
    have habs : |Real.arctan (⟪p.endPt - ξ, p.tangent⟫ / ⟪p.startPt - ξ, p.normal⟫) -
        Real.arctan (⟪p.startPt - ξ, p.tangent⟫ / ⟪p.startPt - ξ, p.normal⟫)| < Real.pi :=
      abs_lt.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    calc (1 / (2 * Real.pi)) * |Real.arctan _ - Real.arctan _|
        < (1 / (2 * Real.pi)) * Real.pi := mul_lt_mul_of_pos_left habs (by positivity)
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]

/-! ### Section 4: Closed-Polygon Gauss-Flux Sum and Non-Vacuity Witnesses -/

/-- Closed polygonal chain of $n$ panels with `(panels i).endPt = (panels (i + 1)).startPt`. -/
def IsClosedPolygon {n : ℕ} [NeZero n] (panels : Fin n → LinePanel) : Prop :=
  ∀ i : Fin n, (panels i).endPt = (panels (i + 1)).startPt
theorem isClosedPolygon_def {n : ℕ} [NeZero n] (panels : Fin n → LinePanel) :
    IsClosedPolygon panels ↔ ∀ i : Fin n, (panels i).endPt = (panels (i + 1)).startPt := Iff.rfl
@[simp, grind =] theorem isClosedPolygon_iff {n : ℕ} [NeZero n] (panels : Fin n → LinePanel) :
    IsClosedPolygon panels ↔ ∀ i : Fin n, (panels i).endPt = (panels (i + 1)).startPt := Iff.rfl

/-- Total double-layer flux sum $\sum_i I_2(p_i, \xi)$ over a finite family of straight panels. -/
noncomputable def doubleLayerPolygonSum {n : ℕ}
    (panels : Fin n → LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin n, doubleLayerIntegral (panels i) ξ
theorem doubleLayerPolygonSum_def {n : ℕ}
    (panels : Fin n → LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerPolygonSum panels ξ = ∑ i : Fin n, doubleLayerIntegral (panels i) ξ := rfl
@[simp, grind =] theorem doubleLayerPolygonSum_apply {n : ℕ}
    (panels : Fin n → LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerPolygonSum panels ξ = ∑ i : Fin n, doubleLayerIntegral (panels i) ξ := rfl

/-- Orientation reversal of a closed polygon, indexing reversed panels in reverse cyclic order. -/
def reversePolygon {n : ℕ} (panels : Fin n → LinePanel) : Fin n → LinePanel :=
  fun i ↦ (panels (-i)).reverse

theorem isClosedPolygon_reversePolygon {n : ℕ} [NeZero n]
    {panels : Fin n → LinePanel} (hpoly : IsClosedPolygon panels) :
    IsClosedPolygon (reversePolygon panels) := fun i ↦ by
  simp only [reversePolygon, LinePanel.reverse]
  have h1 := hpoly (-(i + 1)); rw [show -(i + 1) + 1 = -i by abel] at h1; exact h1.symm

theorem doubleLayerPolygonSum_reversePolygon {n : ℕ}
    (panels : Fin n → LinePanel) (ξ : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerPolygonSum (reversePolygon panels) ξ = -doubleLayerPolygonSum panels ξ := by
  rw [doubleLayerPolygonSum_def, doubleLayerPolygonSum_def]
  simp_rw [reversePolygon, doubleLayerIntegral_reverse, Finset.sum_neg_distrib]
  congr 1; exact Fintype.sum_equiv (Equiv.neg (Fin n)) _ _ fun _ ↦ rfl

private theorem toComplex_sub_ne_zero_of_inner_normal_ne {p : LinePanel}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hd : ⟪p.startPt - ξ, p.normal⟫ ≠ 0) :
    toComplex (p.startPt - ξ) ≠ 0 := fun h0 ↦
  hd (by rw [show p.startPt - ξ = 0 from toComplex_injective (by simpa using h0), inner_zero_left])

private theorem eq_inner_tangent_smul_of_inner_normal_eq_zero {p : LinePanel}
    {u : EuclideanSpace ℝ (Fin 2)} (h0 : ⟪u, p.normal⟫ = 0) :
    u = ⟪u, p.tangent⟫ • p.tangent := by
  apply toComplex_injective
  have hν_ne : star (toComplex p.normal) ≠ 0 := by
    rw [star_ne_zero]; intro hz
    have hn := p.norm_normal; rw [← norm_toComplex, hz, norm_zero] at hn; norm_num at hn
  have h1 : toComplex u * star (toComplex p.normal) = ((⟪u, p.tangent⟫ : ℝ) : ℂ) * Complex.I := by
    rw [toComplex_mul_star_normal, h0]; simp
  have h2 : toComplex (⟪u, p.tangent⟫ • p.tangent) * star (toComplex p.normal) =
      ((⟪u, p.tangent⟫ : ℝ) : ℂ) * Complex.I := by
    rw [toComplex_smul, Complex.real_smul, mul_assoc, toComplex_mul_star_normal,
      real_inner_comm p.normal p.tangent, p.inner_normal_tangent,
      show ⟪p.tangent, p.tangent⟫ = 1 by rw [real_inner_self_eq_norm_sq, p.norm_tangent, one_pow]]
    simp
  exact mul_right_cancel₀ hν_ne (h1.trans h2.symm)

/-- **Winding-number integrality of closed-polygon double-layer flux**. -/
theorem exists_int_doubleLayerPolygonSum_eq {n : ℕ} [NeZero n]
    {panels : Fin n → LinePanel} (hpoly : IsClosedPolygon panels)
    {ξ : EuclideanSpace ℝ (Fin 2)}
    (hne : ∀ i : Fin n, ⟪(panels i).startPt - ξ, (panels i).normal⟫ ≠ 0) :
    ∃ k : ℤ, doubleLayerPolygonSum panels ξ = k := by
  let z : Fin n → ℂ := fun i ↦ toComplex ((panels i).startPt - ξ)
  let u : Fin n → ℂ := fun i ↦ z i / (‖z i‖ : ℂ)
  have hz_ne : ∀ i : Fin n, z i ≠ 0 := fun i ↦ toComplex_sub_ne_zero_of_inner_normal_ne (hne i)
  have hu_ne : ∀ i : Fin n, u i ≠ 0 := fun i ↦
    div_ne_zero (hz_ne i) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne i)))
  have hnorm_c : ∀ i : Fin n, (‖z i‖ : ℂ) ≠ 0 := fun i ↦
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz_ne i))
  have hexp_term : ∀ i : Fin n,
      Complex.exp ((2 * Real.pi * doubleLayerIntegral (panels i) ξ : ℝ) * Complex.I) =
        u (i + 1) / u i := fun i ↦ by
    have harg : (2 * Real.pi * doubleLayerIntegral (panels i) ξ : ℝ) =
        Complex.arg (z (i + 1) / z i) := by
      rw [doubleLayerIntegral_eq_arg (hne i),
        show toComplex ((panels i).endPt - ξ) = z (i + 1) by dsimp [z]; rw [hpoly i]]
      dsimp only [z]; field_simp [Real.pi_ne_zero]
    rw [harg]
    have hnorm_ne : (‖z (i + 1) / z i‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero (hz_ne (i + 1)) (hz_ne i)))
    apply mul_left_cancel₀ hnorm_ne
    rw [Complex.norm_mul_exp_arg_mul_I (z (i + 1) / z i), norm_div]; dsimp only [u]; push_cast
    have := hnorm_c (i + 1); have := hnorm_c i; field_simp
  have hexp_sum :
      Complex.exp ((2 * Real.pi * doubleLayerPolygonSum panels ξ : ℝ) * Complex.I) = 1 := by
    rw [doubleLayerPolygonSum_def, Finset.mul_sum]
    simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    have hprod : ∏ i : Fin n,
        Complex.exp ((2 * Real.pi * doubleLayerIntegral (panels i) ξ : ℝ) * Complex.I) =
        ∏ i : Fin n, (u (i + 1) / u i) := Finset.prod_congr rfl fun i _ ↦ hexp_term i
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans (hprod.trans ?_)
    · push_cast; rfl
    · rw [Finset.prod_div_distrib,
        Fintype.prod_equiv (Equiv.addRight (1 : Fin n)) (fun i ↦ u (i + 1)) u (fun _ ↦ rfl),
        div_self (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu_ne i)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_sum; refine ⟨k, ?_⟩
  have hk_im := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul] at hk_im
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hk_im.trans (mul_comm _ _))

private theorem doubleLayerIntegral_eq_arg_sub_of_panel {p : LinePanel}
    {ξ : EuclideanSpace ℝ (Fin 2)} {u : ℂ} (hu_ne : u ≠ 0) {w₀ w₁ : ℂ}
    (hw0_def : w₀ = toComplex (p.startPt - ξ) / u) (hw1_def : w₁ = toComplex (p.endPt - ξ) / u)
    (hw0_ne : w₀ ≠ 0) (hw1_ne : w₁ ≠ 0)
    (hdiff : Complex.arg w₁ - Complex.arg w₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcol : ⟪p.startPt - ξ, p.normal⟫ = 0 → ∀ r : ℝ, w₁ = (r : ℂ) * w₀ → 0 < r) :
    doubleLayerIntegral p ξ = (1 / (2 * Real.pi)) * (Complex.arg w₁ - Complex.arg w₀) := by
  by_cases hd : ⟪p.startPt - ξ, p.normal⟫ = 0
  · rw [doubleLayerIntegral_eq_zero_of_discriminant_zero p ξ
      (by rw [p.discriminant_eq_four_mul_sq, hd]; ring)]
    have hdn : ⟪p.endPt - ξ, p.normal⟫ = 0 := by
      simpa [hd] using p.inner_point_sub_normal_eq_const ξ 1
    have hs0 := eq_inner_tangent_smul_of_inner_normal_eq_zero hd
    have hs1 := eq_inner_tangent_smul_of_inner_normal_eq_zero hdn
    set s₀ := ⟪p.startPt - ξ, p.tangent⟫; set s₁ := ⟪p.endPt - ξ, p.tangent⟫
    have hs0_ne : s₀ ≠ 0 := fun hz ↦
      hw0_ne (by rw [hw0_def, hs0, hz, zero_smul, toComplex_zero, zero_div])
    have hw_rel : w₁ = ((s₁ / s₀ : ℝ) : ℂ) * w₀ := by
      rw [hw1_def, hw0_def, show p.endPt - ξ = (s₁ / s₀) • (p.startPt - ξ) by
        rw [hs1, hs0, smul_smul, div_mul_cancel₀ _ hs0_ne],
        toComplex_smul, Complex.real_smul, mul_div_assoc]
    rw [hw_rel, Complex.arg_real_mul w₀ (hcol hd (s₁ / s₀) hw_rel), sub_self, mul_zero]
  · rw [doubleLayerIntegral_eq_arg hd]
    have hdiv : toComplex (p.endPt - ξ) / toComplex (p.startPt - ξ) = w₁ / w₀ := by
      rw [hw1_def, hw0_def]; field_simp [hu_ne]
    rw [hdiv, complex_arg_div_eq_sub hw1_ne hw0_ne hdiff]

private theorem re_toComplex_div {x v : EuclideanSpace ℝ (Fin 2)} :
    (toComplex x / toComplex v).re = ⟪x, v⟫ / ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp only [Complex.div_re, Complex.normSq_eq_norm_sq, norm_toComplex, toComplex_re,
      toComplex_im, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial]; field_simp

/-- **Exterior half-plane Gauss-flux vanishing**. -/
theorem doubleLayerPolygonSum_eq_zero_of_exists_inner_pos {n : ℕ} [NeZero n]
    {panels : Fin n → LinePanel} (hpoly : IsClosedPolygon panels)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hv : ∃ v, ∀ i : Fin n, 0 < ⟪(panels i).startPt - ξ, v⟫) :
    doubleLayerPolygonSum panels ξ = 0 := by
  obtain ⟨v, hv⟩ := hv
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h := hv 0; rw [h0, inner_zero_right] at h; exact lt_irrefl _ h
  have hu_ne : toComplex v ≠ 0 := fun h0 ↦ hv_ne (toComplex_injective (by simpa using h0))
  let w : Fin n → ℂ := fun i ↦ toComplex ((panels i).startPt - ξ) / toComplex v
  have hw_re : ∀ i : Fin n, 0 < (w i).re := fun i ↦ by
    dsimp [w]; rw [re_toComplex_div]; exact div_pos (hv i) (pow_pos (norm_pos_iff.mpr hv_ne) 2)
  have hw_ne : ∀ i : Fin n, w i ≠ 0 := fun i h0 ↦
    lt_irrefl (0 : ℝ) (by simpa [h0] using hw_re i)
  have hw_arg_lt : ∀ i : Fin n, |Complex.arg (w i)| < Real.pi / 2 := fun i ↦
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hw_re i))
  have hterm : ∀ i : Fin n, doubleLayerIntegral (panels i) ξ =
      (1 / (2 * Real.pi)) * (Complex.arg (w (i + 1)) - Complex.arg (w i)) := fun i ↦ by
    refine doubleLayerIntegral_eq_arg_sub_of_panel hu_ne rfl (by dsimp [w]; rw [hpoly i])
      (hw_ne i) (hw_ne (i + 1)) ?_ ?_
    · have h1 := abs_lt.mp (hw_arg_lt (i + 1)); have h0 := abs_lt.mp (hw_arg_lt i)
      exact ⟨by linarith, by linarith⟩
    · intro _ r hr; have hre := congrArg Complex.re hr
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      exact pos_of_mul_pos_left (by rw [← hre]; exact hw_re (i + 1)) (hw_re i).le
  rw [doubleLayerPolygonSum_def]; simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Fintype.sum_equiv (Equiv.addRight (1 : Fin n))
    (fun i ↦ Complex.arg (w (i + 1))) (fun i ↦ Complex.arg (w i)) (fun _ ↦ rfl),
    sub_self, mul_zero]

/-- **Convex-interior constancy of closed-polygon double-layer flux**. -/
theorem doubleLayerPolygonSum_eq_of_forall_inner_normal_pos {n : ℕ} [NeZero n]
    {panels : Fin n → LinePanel} (hpoly : IsClosedPolygon panels)
    {ξ₀ ξ₁ : EuclideanSpace ℝ (Fin 2)}
    (h₀ : ∀ i : Fin n, 0 < ⟪(panels i).startPt - ξ₀, (panels i).normal⟫)
    (h₁ : ∀ i : Fin n, 0 < ⟪(panels i).startPt - ξ₁, (panels i).normal⟫) :
    doubleLayerPolygonSum panels ξ₀ = doubleLayerPolygonSum panels ξ₁ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • ξ₀ + t • ξ₁
  have hpos_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin n,
      0 < ⟪(panels i).startPt - γ t, (panels i).normal⟫ := fun t ht i ↦ by
    have hsplit : (panels i).startPt - γ t =
        (1 - t) • ((panels i).startPt - ξ₀) + t • ((panels i).startPt - ξ₁) := by
      dsimp [γ]; ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using h₀ i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (h₀ i).le)
        (mul_pos ht_pos (h₁ i))
  have hγ : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hcont : ContinuousOn (fun t ↦ doubleLayerPolygonSum panels (γ t)) (Set.Icc 0 1) := by
    simp only [doubleLayerPolygonSum_def]; refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ⟪(panels i).startPt - γ s, (panels i).normal⟫ ≠ 0 :=
      fun s hs ↦ (hpos_seg s hs i).ne'
    exact (ContinuousOn.mul continuousOn_const (ContinuousOn.sub
      (Real.continuous_arctan.comp_continuousOn
        ((Continuous.inner (continuous_const.sub hγ) continuous_const).continuousOn.div
          (Continuous.inner (continuous_const.sub hγ) continuous_const).continuousOn hne))
      (Real.continuous_arctan.comp_continuousOn
        ((Continuous.inner (continuous_const.sub hγ) continuous_const).continuousOn.div
          (Continuous.inner (continuous_const.sub hγ) continuous_const).continuousOn hne)))).congr
      fun s hs ↦ doubleLayerIntegral_eq_arctan (hne s hs)
  obtain ⟨k₀, hk₀⟩ := exists_int_doubleLayerPolygonSum_eq hpoly fun i ↦ (h₀ i).ne'
  obtain ⟨k₁, hk₁⟩ := exists_int_doubleLayerPolygonSum_eq hpoly fun i ↦ (h₁ i).ne'
  by_contra hne_sum
  have hk_ne : k₀ ≠ k₁ := fun heq ↦ hne_sum (by rw [hk₀, hk₁, heq])
  have hγ0 : γ 0 = ξ₀ := by simp [γ]
  have hγ1 : γ 1 = ξ₁ := by simp [γ]
  have hodd (m k : ℤ) (heq : (k : ℝ) = (m : ℝ) + 1 / 2) : False := by
    have : (2 * k : ℤ) = 2 * m + 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 2 * m + 1)
    omega
  have hm_iv (m : ℤ) (hm : (m : ℝ) + 1 / 2 ∈ Set.uIcc (doubleLayerPolygonSum panels (γ 0))
      (doubleLayerPolygonSum panels (γ 1))) : False := by
    have hcont_u : ContinuousOn (fun t ↦ doubleLayerPolygonSum panels (γ t)) (Set.uIcc 0 1) := by
      rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    obtain ⟨t, ht, hmt⟩ := intermediate_value_uIcc hcont_u hm
    obtain ⟨k, hk⟩ := exists_int_doubleLayerPolygonSum_eq hpoly fun i ↦
      (hpos_seg t (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht) i).ne'
    dsimp only at hmt; rw [hk] at hmt; exact hodd m k hmt
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hle1 : (k₀ : ℝ) + 1 ≤ k₁ := by exact_mod_cast (by omega : k₀ + 1 ≤ k₁)
    exact hm_iv k₀
      (by rw [hγ0, hγ1, hk₀, hk₁]; exact Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
  · have hle1 : (k₁ : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k₁ + 1 ≤ k₀)
    exact hm_iv k₁
      (by rw [hγ0, hγ1, hk₀, hk₁]; exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith⟩))

private theorem toComplex_mul_star_tangent (p : LinePanel) (u : EuclideanSpace ℝ (Fin 2)) :
    toComplex u * star (toComplex p.tangent) =
      ((⟪u, p.tangent⟫ : ℝ) : ℂ) + ((⟪u, -p.normal⟫ : ℝ) : ℂ) * Complex.I := by
  have hnorm : toComplex p.normal = -Complex.I * toComplex p.tangent := by
    apply Complex.ext
    · rw [toComplex_re, p.normal_apply_zero, LinePanel.tangent_def]; simp
    · rw [toComplex_im, p.normal_apply_one, LinePanel.tangent_def]; simp
  have htan : star (toComplex p.tangent) = -Complex.I * star (toComplex p.normal) := by
    rw [hnorm, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, mul_comm, mul_assoc]
    simp
  rw [htan, ← mul_assoc, mul_comm (toComplex u) (-Complex.I), mul_assoc,
    toComplex_mul_star_normal, inner_neg_right]; ring_nf; simp

private theorem im_toComplex_div_tangent {p : LinePanel} {u : EuclideanSpace ℝ (Fin 2)} :
    (toComplex u / toComplex p.tangent).im = ⟪u, -p.normal⟫ := by
  have hnorm : ‖toComplex p.tangent‖ = 1 := by rw [norm_toComplex, p.norm_tangent]
  have hinv : (toComplex p.tangent)⁻¹ = star (toComplex p.tangent) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm, one_pow, inv_one, Complex.ofReal_one,
      mul_one]; rfl
  rw [div_eq_mul_inv, hinv, toComplex_mul_star_tangent]; simp

/-- **Boundary panel-midpoint jump flux** on a closed polygon with $n \ge 3$ panels. -/
theorem doubleLayerPolygonSum_midpoint_eq_half {n : ℕ} [NeZero n]
    {panels : Fin n → LinePanel} (hpoly : IsClosedPolygon panels) (hn : 3 ≤ n) (i₀ : Fin n)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ = (panels i₀).midpoint)
    (hside : ∀ i : Fin n, i ≠ i₀ → i ≠ i₀ + 1 → 0 < ⟪(panels i).startPt - ξ, -(panels i₀).normal⟫) :
    doubleLayerPolygonSum panels ξ = 1 / 2 := by
  have hu_ne : toComplex (panels i₀).tangent ≠ 0 := fun h0 ↦ by
    have hn1 := (panels i₀).norm_tangent
    rw [← norm_toComplex, h0, norm_zero] at hn1; norm_num at hn1
  let w : Fin n → ℂ := fun i ↦ toComplex ((panels i).startPt - ξ) / toComplex (panels i₀).tangent
  have hw_side : (panels i₀).startPt - ξ =
      (-(1 / 2 : ℝ) * (panels i₀).length) • (panels i₀).tangent ∧
      (panels (i₀ + 1)).startPt - ξ = ((1 / 2 : ℝ) * (panels i₀).length) • (panels i₀).tangent := by
    rw [hξ, LinePanel.midpoint_def, LinePanel.tangent_def, smul_smul, smul_smul,
      show -(1 / 2 : ℝ) * (panels i₀).length * (panels i₀).length⁻¹ = -(1 / 2 : ℝ) by
        field_simp [(panels i₀).length_ne_zero],
      show (1 / 2 : ℝ) * (panels i₀).length * (panels i₀).length⁻¹ = 1 / 2 by
        field_simp [(panels i₀).length_ne_zero]]
    refine ⟨?_, ?_⟩
    · ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    · rw [← hpoly i₀]; ext k
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hw0 : w i₀ = ((-(1 / 2 : ℝ) * (panels i₀).length : ℝ) : ℂ) := by
    dsimp [w]; rw [hw_side.1, toComplex_smul, Complex.real_smul, mul_div_cancel_right₀ _ hu_ne]
  have hw1 : w (i₀ + 1) = (((1 / 2 : ℝ) * (panels i₀).length : ℝ) : ℂ) := by
    dsimp [w]; rw [hw_side.2, toComplex_smul, Complex.real_smul, mul_div_cancel_right₀ _ hu_ne]
  have hw_im_nonneg : ∀ i : Fin n, 0 ≤ (w i).im := fun i ↦ by
    by_cases hi0 : i = i₀
    · rw [hi0, hw0]; simp
    · by_cases hi1 : i = i₀ + 1
      · rw [hi1, hw1]; simp
      · dsimp [w]; rw [im_toComplex_div_tangent]; exact (hside i hi0 hi1).le
  have hw_ne : ∀ i : Fin n, w i ≠ 0 := fun i ↦ by
    by_cases hi0 : i = i₀
    · rw [hi0, hw0, Complex.ofReal_ne_zero]; linarith [(panels i₀).length_pos]
    · by_cases hi1 : i = i₀ + 1
      · rw [hi1, hw1, Complex.ofReal_ne_zero]; linarith [(panels i₀).length_pos]
      · intro h0; have him := hside i hi0 hi1
        rw [← im_toComplex_div_tangent (p := panels i₀)] at him
        change 0 < (w i).im at him; rw [h0, Complex.zero_im] at him; exact lt_irrefl _ him
  have hw_arg_range : ∀ i : Fin n, Complex.arg (w i) ∈ Set.Icc 0 Real.pi := fun i ↦
    ⟨Complex.arg_nonneg_iff.mpr (hw_im_nonneg i), Complex.arg_le_pi _⟩
  have hw_im_pos : ∀ i : Fin n, i ≠ i₀ → i ≠ i₀ + 1 → 0 < (w i).im := fun i hi0 hi1 ↦ by
    dsimp [w]; rw [im_toComplex_div_tangent]; exact hside i hi0 hi1
  have hw_arg_Ioo : ∀ i : Fin n, i ≠ i₀ → i ≠ i₀ + 1 →
      Complex.arg (w i) ∈ Set.Ioo 0 Real.pi := fun i hi0 hi1 ↦ by
    have him := hw_im_pos i hi0 hi1
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ ?_,
      Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
    have him0 := (Complex.arg_eq_zero_iff.mp h0.symm).2; linarith
  have h1_ne_0 : (1 : Fin n) ≠ 0 := fun h1 ↦ by
    have hv := congrArg Fin.val h1
    rw [Fin.val_one' n, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv; omega
  have hnotboth (i : Fin n) (hi0 : i ≠ i₀) :
      (i ≠ i₀ ∧ i ≠ i₀ + 1) ∨ (i + 1 ≠ i₀ ∧ i + 1 ≠ i₀ + 1) := by
    by_cases hi1 : i = i₀ + 1
    · right; refine ⟨fun heq ↦ ?_, fun heq ↦ h1_ne_0 ?_⟩
      · have hval : (i₀ + 1 + 1).val = i₀.val := congrArg Fin.val (hi1 ▸ heq)
        rw [Fin.val_add, Fin.val_add, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_add_mod, Nat.add_assoc] at hval
        rcases lt_or_ge (i₀.val + 2) n with h2 | h2
        · rw [Nat.mod_eq_of_lt h2] at hval; omega
        · have hsub : i₀.val + 2 - n < n := by have := i₀.isLt; omega
          rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt hsub] at hval; omega
      · exact add_left_cancel (by rw [add_zero]; exact hi1 ▸ heq : (i₀ + 1) + 1 = (i₀ + 1) + 0)
    · exact Or.inl ⟨hi0, hi1⟩
  have hterm : ∀ i : Fin n, i ≠ i₀ → doubleLayerIntegral (panels i) ξ =
      (1 / (2 * Real.pi)) * (Complex.arg (w (i + 1)) - Complex.arg (w i)) := fun i hi0 ↦ by
    refine doubleLayerIntegral_eq_arg_sub_of_panel hu_ne rfl (by dsimp [w]; rw [hpoly i])
      (hw_ne i) (hw_ne (i + 1)) ?_ ?_
    · rcases hnotboth i hi0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha0 := hw_arg_Ioo i ha hb; have hb1 := hw_arg_range (i + 1)
        exact ⟨by linarith [ha0.2, hb1.1], by linarith [ha0.1, hb1.2]⟩
      · have hb1 := hw_arg_Ioo (i + 1) ha hb; have ha0 := hw_arg_range i
        exact ⟨by linarith [ha0.2, hb1.1], by linarith [ha0.1, hb1.2]⟩
    · intro _ r hr; by_contra hle
      have hneg : r < 0 := lt_of_le_of_ne (not_lt.mp hle) fun h0 ↦
        hw_ne (i + 1) (by rw [hr, h0, Complex.ofReal_zero, zero_mul])
      have him_rel : (w (i + 1)).im = r * (w i).im := by
        rw [hr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rcases hnotboth i hi0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : (w (i + 1)).im < 0 := by
          rw [him_rel]; exact mul_neg_of_neg_of_pos hneg (hw_im_pos i ha hb)
        linarith [hw_im_nonneg (i + 1)]
      · have : (w (i + 1)).im ≤ 0 := by
          rw [him_rel]; exact mul_nonpos_of_nonpos_of_nonneg hneg.le (hw_im_nonneg i)
        linarith [hw_im_pos (i + 1) ha hb]
  have hi₀_zero : doubleLayerIntegral (panels i₀) ξ = 0 := by
    have hnorm0 : ⟪(panels i₀).startPt - ξ, (panels i₀).normal⟫ = 0 := by
      have him := congrArg Complex.im hw0
      dsimp [w] at him; rw [im_toComplex_div_tangent] at him
      simp only [inner_neg_right, neg_eq_zero] at him; exact him
    exact doubleLayerIntegral_eq_zero_of_discriminant_zero (panels i₀) ξ
      (by rw [(panels i₀).discriminant_eq_four_mul_sq, hnorm0]; ring)
  let f : Fin n → ℝ := fun i ↦ (1 / (2 * Real.pi)) * (Complex.arg (w (i + 1)) - Complex.arg (w i))
  have hsum_f : ∑ i : Fin n, f i = 0 := by
    dsimp [f]; rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      Fintype.sum_equiv (Equiv.addRight (1 : Fin n))
        (fun i ↦ Complex.arg (w (i + 1))) (fun i ↦ Complex.arg (w i)) (fun _ ↦ rfl),
      sub_self, mul_zero]
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  rw [hsum_f] at hsplit
  have hfi₀ : f i₀ = -(1 / 2) := by
    dsimp [f]
    rw [hw1, Complex.arg_ofReal_of_nonneg (mul_nonneg (by norm_num) (panels i₀).length_pos.le),
      hw0, Complex.arg_ofReal_of_neg (by linarith [(panels i₀).length_pos])]
    field_simp [Real.pi_ne_zero]; ring
  rw [doubleLayerPolygonSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    hi₀_zero, zero_add, Finset.sum_congr rfl fun i hi ↦ hterm i (Finset.mem_erase.mp hi).1]
  linarith

/-! #### Concrete Non-Vacuity Witnesses: Unit Square, Regular $N$-gon, and Annulus -/

/-- Counterclockwise boundary panels of the unit square $[0, 1]^2$. -/
def unitSquarePanels : Fin 4 → LinePanel
  | 0 => ⟨!₂[0, 0], !₂[1, 0], fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0⟩
  | 1 => ⟨!₂[1, 0], !₂[1, 1], fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at h1⟩
  | 2 => ⟨!₂[1, 1], !₂[0, 1], fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0⟩
  | 3 => ⟨!₂[0, 1], !₂[0, 0], fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at h1⟩

/-- Witness: `unitSquarePanels` forms a closed polygon. -/
theorem isClosedPolygon_unitSquarePanels : IsClosedPolygon unitSquarePanels := by
  intro i; fin_cases i <;> rfl

private theorem unitSquarePanels_length (i : Fin 4) : (unitSquarePanels i).length = 1 := by
  have hlen {a₀ a₁ b₀ b₁ : ℝ} (h : (b₀ - a₀) ^ 2 + (b₁ - a₁) ^ 2 = 1) :
      ‖(!₂[b₀, b₁] : EuclideanSpace ℝ (Fin 2)) - !₂[a₀, a₁]‖ = 1 := by
    have hsq : ‖(!₂[b₀, b₁] : EuclideanSpace ℝ (Fin 2)) - !₂[a₀, a₁]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using h
    nlinarith [norm_nonneg ((!₂[b₀, b₁] : EuclideanSpace ℝ (Fin 2)) - !₂[a₀, a₁])]
  fin_cases i <;> exact hlen (by norm_num)

/-- Witness: single-layer integral of the bottom unit-square panel at its midpoint. -/
theorem singleLayerIntegral_unitSquarePanels_zero_midpoint :
    singleLayerIntegral (unitSquarePanels 0) (unitSquarePanels 0).midpoint =
      (1 + Real.log 2) / (2 * Real.pi) := by
  rw [singleLayerIntegral_midpoint, unitSquarePanels_length 0,
    show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]; ring

private theorem unitSquare_inner (i : Fin 4) :
    ⟪(unitSquarePanels i).startPt - !₂[1 / 2, 1 / 2], (unitSquarePanels i).normal⟫ = 1 / 2 ∧
      ⟪(unitSquarePanels i).startPt - !₂[1 / 2, 1 / 2], (unitSquarePanels i).tangent⟫ = -(1 / 2) ∧
      ⟪(unitSquarePanels i).endPt - !₂[1 / 2, 1 / 2], (unitSquarePanels i).tangent⟫ = 1 / 2 := by
  have hlen := unitSquarePanels_length i; refine ⟨?_, ?_, ?_⟩
  · rw [LinePanel.normal_def, hlen]; fin_cases i <;> simp only [unitSquarePanels, inv_one, one_smul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Fin.isValue,
      PiLp.sub_apply, clockwiseRot2D_apply_zero, clockwiseRot2D_apply_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_trivial] <;> norm_num
  all_goals
    rw [LinePanel.tangent_def, hlen]
    fin_cases i <;> simp only [unitSquarePanels, inv_one, one_smul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Fin.isValue,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial] <;> norm_num

private theorem unitSquare_center_term (i : Fin 4) :
    doubleLayerIntegral (unitSquarePanels i) !₂[1 / 2, 1 / 2] = 1 / 4 := by
  obtain ⟨hd, hs, he⟩ := unitSquare_inner i
  rw [doubleLayerIntegral_eq_arctan (by rw [hd]; norm_num), hd, hs, he]
  norm_num; field_simp [Real.pi_ne_zero]; ring

/-- Positive interior witness: on $[0, 1]^2$, the double-layer flux at $(1/2, 1/2)$ equals `1`. -/
theorem doubleLayerPolygonSum_unitSquarePanels_center :
    doubleLayerPolygonSum unitSquarePanels !₂[1 / 2, 1 / 2] = 1 := by
  rw [doubleLayerPolygonSum_def, Fin.sum_univ_four, unitSquare_center_term 0,
    unitSquare_center_term 1, unitSquare_center_term 2, unitSquare_center_term 3]; norm_num

/-- Boundary midpoint witness: on $[0, 1]^2$, the flux at the bottom midpoint equals `1 / 2`. -/
theorem doubleLayerPolygonSum_unitSquarePanels_midpoint :
    doubleLayerPolygonSum unitSquarePanels (unitSquarePanels 0).midpoint = 1 / 2 := by
  refine doubleLayerPolygonSum_midpoint_eq_half isClosedPolygon_unitSquarePanels (by norm_num) 0
    rfl fun i hi0 hi1 ↦ ?_
  have hlen0 := unitSquarePanels_length 0
  rw [LinePanel.midpoint_def, LinePanel.normal_def, hlen0]
  fin_cases i
  · exact absurd rfl hi0
  · exact absurd rfl hi1
  all_goals
    simp only [unitSquarePanels, inv_one, one_smul, inner_neg_right,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, Fin.isValue,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, clockwiseRot2D_apply_zero,
      clockwiseRot2D_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      star_trivial]; norm_num

/-- Exterior witness: on $[0, 1]^2$, the double-layer flux at $(2, 1/2)$ equals `0`. -/
theorem doubleLayerPolygonSum_unitSquarePanels_exterior :
    doubleLayerPolygonSum unitSquarePanels !₂[2, 1 / 2] = 0 := by
  refine doubleLayerPolygonSum_eq_zero_of_exists_inner_pos isClosedPolygon_unitSquarePanels
    ⟨!₂[-1, 0], fun i ↦ ?_⟩
  fin_cases i <;> simp only [unitSquarePanels, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_trivial] <;> norm_num

/-- Vertex $k \in \mathbb{N}$ of a regular $N$-gon with center $c$ and circumradius $r$. -/
noncomputable def regularPolygonVertex
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  c + !₂[r * Real.cos (2 * Real.pi * k / N), r * Real.sin (2 * Real.pi * k / N)]

private theorem toComplex_regularPolygonVertex_sub
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N k : ℕ) :
    toComplex (regularPolygonVertex c r N k - c) =
      (r : ℂ) * Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) := by
  rw [regularPolygonVertex, add_sub_cancel_left]; apply Complex.ext
  · simp only [toComplex_re, Matrix.cons_val_zero, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero]
  · simp only [toComplex_im, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, add_zero]

/-- Distinctness of consecutive vertices of a centered regular $N$-gon ($N \ge 3$, $r > 0$). -/
theorem regularPolygonVertex_ne_succ
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    regularPolygonVertex c r N k ≠ regularPolygonVertex c r N (k + 1) := by
  intro heq
  have hsub := congrArg (fun v ↦ toComplex (v - c)) heq
  rw [toComplex_regularPolygonVertex_sub, toComplex_regularPolygonVertex_sub] at hsub
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (N : ℂ)) = 1 := by
    have hr_ne : (r : ℂ) * Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    refine mul_left_cancel₀ hr_ne ?_
    calc (r : ℂ) * Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (N : ℂ))
        = (r : ℂ) * (Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (N : ℂ))) := by ring
      _ = (r : ℂ) * Complex.exp ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / N : ℝ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
      _ = (r : ℂ) * Complex.exp ((2 * Real.pi * k / N : ℝ) * Complex.I) * 1 := by
            rw [mul_one, ← hsub]
  rw [Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)] at h1
  have := Nat.le_of_dvd Nat.one_pos h1; omega

/-- Counterclockwise boundary panels of the centered regular $N$-gon. -/
noncomputable def regularPolygonPanels
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 3 ≤ N) :
    Fin N → LinePanel :=
  fun k ↦ ⟨regularPolygonVertex c r N k.val, regularPolygonVertex c r N (k.val + 1),
    regularPolygonVertex_ne_succ c hr hN k.val⟩

/-- `regularPolygonPanels` forms a closed polygonal chain. -/
theorem isClosedPolygon_regularPolygonPanels
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 3 ≤ N) :
    have : NeZero N := ⟨by omega⟩
    IsClosedPolygon (regularPolygonPanels c r hr N hN) := by
  dsimp only; have : NeZero N := ⟨by omega⟩; intro k; dsimp only [regularPolygonPanels]
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt k.isLt) with hlt | heq
  · rw [show (k + 1).val = k.val + 1 by
      rw [Fin.val_add, Fin.val_one' N, Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hlt]]
  · have hk1 : k.val + 1 = N := heq
    rw [show (k + 1).val = 0 by
      rw [Fin.val_add, Fin.val_one' N, Nat.mod_eq_of_lt (by omega : 1 < N), hk1, Nat.mod_self],
      hk1]
    simp only [regularPolygonVertex, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
      Real.sin_zero, mul_one]
    congr 1
    rw [show 2 * Real.pi * (N : ℝ) / (N : ℝ) = 2 * Real.pi by
      field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)], Real.cos_two_pi, Real.sin_two_pi,
      mul_one, mul_zero]

private theorem toComplex_clockwiseRot2D (v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (clockwiseRot2D v) = -Complex.I * toComplex v := by apply Complex.ext <;> simp

private theorem regularPolygonPanels_geom
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 3 ≤ N) (k : Fin N) :
    let α : ℝ := 2 * Real.pi * k.val / N
    let δ : ℝ := Real.pi / N
    toComplex (regularPolygonPanels c r hr N hN k).normal =
        Complex.exp ((α + δ : ℝ) * Complex.I) ∧
      (regularPolygonPanels c r hr N hN k).midpoint - c =
        (r * Real.cos δ) • (regularPolygonPanels c r hr N hN k).normal := by
  intro α δ
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hδ_lt : δ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N))
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt
  have h2δ : (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / N : ℝ) = α + 2 * δ := by
    dsimp [α, δ]; push_cast; ring
  have h0 : Complex.exp ((α : ℝ) * Complex.I) =
      Complex.exp ((α + δ : ℝ) * Complex.I) * Complex.exp ((-δ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp ((α + 2 * δ : ℝ) * Complex.I) =
      Complex.exp ((α + δ : ℝ) * Complex.I) * Complex.exp ((δ : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hdiff : toComplex ((regularPolygonPanels c r hr N hN k).endPt -
        (regularPolygonPanels c r hr N hN k).startPt) =
      ((2 * r * Real.sin δ : ℝ) : ℂ) * Complex.I * Complex.exp ((α + δ : ℝ) * Complex.I) := by
    rw [show (regularPolygonPanels c r hr N hN k).endPt -
        (regularPolygonPanels c r hr N hN k).startPt =
        (regularPolygonVertex c r N (k.val + 1) - c) - (regularPolygonVertex c r N k.val - c) by
        change regularPolygonVertex c r N (k.val + 1) - regularPolygonVertex c r N k.val = _; abel,
      toComplex_sub, toComplex_regularPolygonVertex_sub, toComplex_regularPolygonVertex_sub, h2δ,
      ← mul_sub, h0, h2, ← mul_sub]
    simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]; push_cast; ring
  have hlen : (regularPolygonPanels c r hr N hN k).length = 2 * r * Real.sin δ := by
    rw [LinePanel.length_def, ← norm_toComplex, hdiff, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_c : toComplex (regularPolygonPanels c r hr N hN k).normal =
      Complex.exp ((α + δ : ℝ) * Complex.I) := by
    rw [LinePanel.normal_def, toComplex_smul, Complex.real_smul, toComplex_clockwiseRot2D,
      hdiff, hlen, Complex.ofReal_inv]
    have hsin_c : ((2 * r * Real.sin δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    rw [show ((2 * r * Real.sin δ : ℝ) : ℂ)⁻¹ * (-Complex.I * (((2 * r * Real.sin δ : ℝ) : ℂ) *
        Complex.I * Complex.exp ((α + δ : ℝ) * Complex.I))) =
        ((((2 * r * Real.sin δ : ℝ) : ℂ)⁻¹ * ((2 * r * Real.sin δ : ℝ) : ℂ)) *
          (-Complex.I * Complex.I)) * Complex.exp ((α + δ : ℝ) * Complex.I) by ring,
      inv_mul_cancel₀ hsin_c, one_mul, show (-Complex.I * Complex.I : ℂ) = 1 by simp, one_mul]
  refine ⟨hnorm_c, toComplex_injective ?_⟩
  rw [toComplex_smul, Complex.real_smul, hnorm_c, toComplex_sub, LinePanel.midpoint_def,
    toComplex_smul, Complex.real_smul]
  have hsum_pt : (regularPolygonPanels c r hr N hN k).startPt +
      (regularPolygonPanels c r hr N hN k).endPt - (2 : ℝ) • c =
      (regularPolygonVertex c r N k.val - c) + (regularPolygonVertex c r N (k.val + 1) - c) := by
    change regularPolygonVertex c r N k.val + regularPolygonVertex c r N (k.val + 1) -
      (2 : ℝ) • c = _; module
  rw [show ((1 / 2 : ℝ) : ℂ) * toComplex ((regularPolygonPanels c r hr N hN k).startPt +
      (regularPolygonPanels c r hr N hN k).endPt) - toComplex c =
      ((1 / 2 : ℝ) : ℂ) * toComplex ((regularPolygonPanels c r hr N hN k).startPt +
        (regularPolygonPanels c r hr N hN k).endPt - (2 : ℝ) • c) by
      rw [toComplex_sub, toComplex_smul, Complex.real_smul]; push_cast; ring,
    hsum_pt, toComplex_add, toComplex_regularPolygonVertex_sub,
    toComplex_regularPolygonVertex_sub, h2δ, ← mul_add, h0, h2, ← mul_add]
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
    Real.sin_neg]; push_cast; ring

private theorem regularPolygonPanels_inner_vertex_normal
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 3 ≤ N) (k k₀ : Fin N) :
    ⟪(regularPolygonPanels c r hr N hN k).startPt - c,
      (regularPolygonPanels c r hr N hN k₀).normal⟫ =
      r * Real.cos (2 * Real.pi * k.val / N - (2 * Real.pi * k₀.val / N + Real.pi / N)) := by
  have hnorm_c := (regularPolygonPanels_geom c r hr N hN k₀).1
  rw [← real_inner_toComplex, Complex.inner,
    show (regularPolygonPanels c r hr N hN k).startPt - c =
      regularPolygonVertex c r N k.val - c from rfl,
    toComplex_regularPolygonVertex_sub, hnorm_c]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofReal_mul,
    zero_mul, sub_zero]
  rw [Real.cos_sub]; ring

/-- Interior witness for every centered regular $N$-gon ($N \ge 3$): for any $\xi$ with
$\|\xi - c\| < r \cos(\pi / N)$, `doubleLayerPolygonSum` equals `1`. -/
theorem doubleLayerPolygonSum_regularPolygonPanels_interior
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 3 ≤ N)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ - c‖ < r * Real.cos (Real.pi / N)) :
    doubleLayerPolygonSum (regularPolygonPanels c r hr N hN) ξ = 1 := by
  have : NeZero N := ⟨by omega⟩
  have hcos_pos : 0 < Real.cos (Real.pi / N) := by
    apply Real.cos_pos_of_mem_Ioo
    have hpos_div : 0 < Real.pi / N := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
    exact ⟨by linarith [Real.pi_pos],
      div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by exact_mod_cast (by omega : 2 < N))⟩
  have hinner_c : ∀ k : Fin N, ⟪(regularPolygonPanels c r hr N hN k).startPt - c,
      (regularPolygonPanels c r hr N hN k).normal⟫ = r * Real.cos (Real.pi / N) := fun k ↦ by
    rw [regularPolygonPanels_inner_vertex_normal,
      show 2 * Real.pi * k.val / N - (2 * Real.pi * k.val / N + Real.pi / N) =
        -(Real.pi / N) by ring, Real.cos_neg]
  have hpos_c : ∀ k : Fin N, 0 < ⟪(regularPolygonPanels c r hr N hN k).startPt - c,
      (regularPolygonPanels c r hr N hN k).normal⟫ := fun k ↦
    (hinner_c k).symm ▸ mul_pos hr hcos_pos
  have hpos_ξ : ∀ k : Fin N, 0 < ⟪(regularPolygonPanels c r hr N hN k).startPt - ξ,
      (regularPolygonPanels c r hr N hN k).normal⟫ := fun k ↦ by
    rw [show (regularPolygonPanels c r hr N hN k).startPt - ξ =
      ((regularPolygonPanels c r hr N hN k).startPt - c) - (ξ - c) by abel,
      inner_sub_left, hinner_c k]
    have hcs : ⟪ξ - c, (regularPolygonPanels c r hr N hN k).normal⟫ ≤ ‖ξ - c‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (by rw [(regularPolygonPanels c r hr N hN k).norm_normal, mul_one]))
    linarith
  have hc_term : ∀ k : Fin N,
      doubleLayerIntegral (regularPolygonPanels c r hr N hN k) c = (1 : ℝ) / N := fun k ↦ by
    rw [doubleLayerIntegral_eq_arg (hpos_c k).ne']
    have hquot : toComplex ((regularPolygonPanels c r hr N hN k).endPt - c) /
          toComplex ((regularPolygonPanels c r hr N hN k).startPt - c) =
        Complex.exp ((2 * Real.pi / N : ℝ) * Complex.I) := by
      simp only [regularPolygonPanels]
      rw [toComplex_regularPolygonVertex_sub, toComplex_regularPolygonVertex_sub]
      rw [show ((2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / N : ℝ) * Complex.I) =
          ((2 * Real.pi * k.val / N : ℝ) * Complex.I) + ((2 * Real.pi / N : ℝ) * Complex.I) by
          push_cast; ring, Complex.exp_add]
      have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have he_c := Complex.exp_ne_zero ((2 * Real.pi * k.val / N : ℝ) * Complex.I)
      field_simp [hr_c, he_c]
    have hmem : (2 * Real.pi / N : ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := by
      have hpos_div : 0 < 2 * Real.pi / N :=
        div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega))
      have hle : 2 * Real.pi / N < Real.pi := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < N))]
        have h2N : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
        nlinarith [Real.pi_pos]
      exact ⟨by linarith [Real.pi_pos], hle.le⟩
    rw [hquot, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hmem]
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  have hsum_c : doubleLayerPolygonSum (regularPolygonPanels c r hr N hN) c = 1 := by
    rw [doubleLayerPolygonSum_def]
    simp_rw [hc_term, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  rw [doubleLayerPolygonSum_eq_of_forall_inner_normal_pos
    (isClosedPolygon_regularPolygonPanels c r hr N hN) hpos_ξ hpos_c, hsum_c]

private theorem cos_mul_pi_div_lt {N : ℕ} (hN : 3 ≤ N) {m' : ℕ} (hm1 : 1 < m') (hmN : m' ≤ N) :
    Real.cos ((m' : ℝ) * Real.pi / N) < Real.cos (Real.pi / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hm1R : (1 : ℝ) < (m' : ℝ) := by exact_mod_cast hm1
  have hpi_mem : Real.pi / N ∈ Set.Icc 0 Real.pi := ⟨(div_pos Real.pi_pos hNpos).le,
    div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ N))⟩
  have hm_mem : (m' : ℝ) * Real.pi / N ∈ Set.Icc 0 Real.pi := ⟨by positivity, by
    rw [div_le_iff₀ hNpos, mul_comm Real.pi (N : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) Real.pi_pos.le⟩
  refine Real.strictAntiOn_cos hpi_mem hm_mem ?_
  rw [div_lt_div_iff_of_pos_right hNpos]; conv_lhs => rw [← one_mul Real.pi]
  exact mul_lt_mul_of_pos_right hm1R Real.pi_pos

private theorem cos_regular_gap_lt {N : ℕ} [NeZero N] (hN : 3 ≤ N) {k k₀ : Fin N}
    (hk0 : k ≠ k₀) (hk1 : k ≠ k₀ + 1) :
    Real.cos (2 * Real.pi * k.val / N - (2 * Real.pi * k₀.val / N + Real.pi / N)) <
      Real.cos (Real.pi / N) := by
  have hval1 : (k₀ + 1).val = (k₀.val + 1) % N := by
    rw [Fin.val_add, Fin.val_one' N, Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hm_exists : ∃ m : ℕ, 2 ≤ m ∧ m ≤ N - 1 ∧
      Real.cos (2 * Real.pi * k.val / N - (2 * Real.pi * k₀.val / N + Real.pi / N)) =
        Real.cos (((2 * (m : ℝ) - 1) * Real.pi) / N) := by
    rcases lt_or_ge k.val k₀.val with hlt | hge
    · refine ⟨k.val + N - k₀.val, ?_, by omega, ?_⟩
      · by_contra hle; have : k.val + N - k₀.val = 1 := by omega
        exact hk1 (Fin.ext (by rw [hval1, show k₀.val = N - 1 by omega,
          show N - 1 + 1 = N by omega, Nat.mod_self, show k.val = 0 by omega]))
      · have hle : k₀.val ≤ k.val + N := by omega
        rw [show 2 * Real.pi * k.val / N - (2 * Real.pi * k₀.val / N + Real.pi / N) =
            (((2 * ((k.val + N - k₀.val : ℕ) : ℝ) - 1) * Real.pi) / N) - 2 * Real.pi by
          rw [Nat.cast_sub hle, Nat.cast_add]; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
          ring, Real.cos_sub_two_pi]
    · have hne : k.val ≠ k₀.val := fun h ↦ hk0 (Fin.ext h)
      have hne1 : k.val ≠ k₀.val + 1 := fun h ↦ hk1 (Fin.ext (by
        rw [hval1, h, Nat.mod_eq_of_lt (by rw [← h]; exact k.isLt)]))
      refine ⟨k.val - k₀.val, by omega, by omega, ?_⟩
      congr 1; rw [Nat.cast_sub hge]; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]; ring
  obtain ⟨m, hm2, hmN, hcos⟩ := hm_exists; rw [hcos]
  rcases le_or_gt (2 * m - 1) N with hle | hgt
  · have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show (2 * (m : ℝ) - 1) * Real.pi / N = ((2 * m - 1 : ℕ) : ℝ) * Real.pi / N by rw [hcast]]
    exact cos_mul_pi_div_lt hN (by omega) hle
  · have hcast : ((2 * (N - m) + 1 : ℕ) : ℝ) = 2 * ((N : ℝ) - m) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : m ≤ N), Nat.cast_one]
    have hcos' : Real.cos ((2 * (m : ℝ) - 1) * Real.pi / N) =
        Real.cos (((2 * (N - m) + 1 : ℕ) : ℝ) * Real.pi / N) := by
      rw [show (2 * (m : ℝ) - 1) * Real.pi / N =
          2 * Real.pi - (((2 * (N - m) + 1 : ℕ) : ℝ) * Real.pi / N) by
        rw [hcast]; field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]; ring,
        Real.cos_two_pi_sub]
    rw [hcos']; exact cos_mul_pi_div_lt hN (by omega) (by omega)

/-- Boundary midpoint witness for every centered regular $N$-gon ($N \ge 3$). -/
theorem doubleLayerPolygonSum_regularPolygonPanels_midpoint
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 3 ≤ N) (k₀ : Fin N) :
    doubleLayerPolygonSum (regularPolygonPanels c r hr N hN)
      (regularPolygonPanels c r hr N hN k₀).midpoint = 1 / 2 := by
  have : NeZero N := ⟨by omega⟩
  set panels := regularPolygonPanels c r hr N hN; set ξ := (panels k₀).midpoint
  have hmid := (regularPolygonPanels_geom c r hr N hN k₀).2
  refine doubleLayerPolygonSum_midpoint_eq_half (isClosedPolygon_regularPolygonPanels c r hr N hN)
    hN k₀ rfl fun k hk0 hk1 ↦ ?_
  rw [show (panels k).startPt - ξ = ((panels k).startPt - c) - (ξ - c) by abel,
    inner_sub_left, inner_neg_right, inner_neg_right, hmid, inner_smul_left,
    real_inner_self_eq_norm_sq, (panels k₀).norm_normal, one_pow, mul_one,
    starRingEnd_apply, star_trivial]
  dsimp only [panels]
  rw [regularPolygonPanels_inner_vertex_normal,
    show -(r * Real.cos (2 * Real.pi * k.val / N - (2 * Real.pi * k₀.val / N + Real.pi / N))) -
        -(r * Real.cos (Real.pi / N)) =
      r * (Real.cos (Real.pi / N) -
        Real.cos (2 * Real.pi * k.val / N - (2 * Real.pi * k₀.val / N + Real.pi / N))) by ring]
  exact mul_pos hr (sub_pos.mpr (cos_regular_gap_lt hN hk0 hk1))

/-- Exterior witness for every centered regular $N$-gon ($N \ge 3$). -/
theorem doubleLayerPolygonSum_regularPolygonPanels_exterior
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 3 ≤ N)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : r < ‖ξ - c‖) :
    doubleLayerPolygonSum (regularPolygonPanels c r hr N hN) ξ = 0 := by
  have : NeZero N := ⟨by omega⟩
  refine doubleLayerPolygonSum_eq_zero_of_exists_inner_pos
    (isClosedPolygon_regularPolygonPanels c r hr N hN) ⟨c - ξ, fun k ↦ ?_⟩
  have hnorm_v : ‖(regularPolygonPanels c r hr N hN k).startPt - c‖ = r := by
    rw [← norm_toComplex, show (regularPolygonPanels c r hr N hN k).startPt - c =
      regularPolygonVertex c r N k.val - c from rfl, toComplex_regularPolygonVertex_sub,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hcs : -r * ‖ξ - c‖ ≤ ⟪(regularPolygonPanels c r hr N hN k).startPt - c, c - ξ⟫ := by
    have habs : |⟪(regularPolygonPanels c r hr N hN k).startPt - c, c - ξ⟫| ≤ r * ‖ξ - c‖ :=
      (abs_real_inner_le_norm _ _).trans (by rw [hnorm_v, norm_sub_rev c ξ])
    linarith [(abs_le.mp habs).1]
  rw [show (regularPolygonPanels c r hr N hN k).startPt - ξ =
    ((regularPolygonPanels c r hr N hN k).startPt - c) + (c - ξ) by abel,
    inner_add_left, real_inner_self_eq_norm_sq, norm_sub_rev c ξ]
  have h1 : r * ‖ξ - c‖ < ‖ξ - c‖ ^ 2 := by
    rw [sq]; exact mul_lt_mul_of_pos_right hξ (lt_trans hr hξ)
  linarith

/-- Total double-layer flux of a polygonal annulus formed by an outer counterclockwise regular
$N$-gon of radius $R$ and an inner clockwise regular $M$-gon of radius $r$. -/
noncomputable def annulusFlux
    (c : EuclideanSpace ℝ (Fin 2)) (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (N M : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  have : NeZero M := ⟨by omega⟩
  doubleLayerPolygonSum (regularPolygonPanels c R hR N hN) ξ +
    doubleLayerPolygonSum (reversePolygon (regularPolygonPanels c r hr M hM)) ξ

/-- Inside the inner hole ($\|\xi - c\| < r \cos(\pi/M)$) of the polygonal annulus, flux is `0`. -/
theorem annulusFlux_hole
    (c : EuclideanSpace ℝ (Fin 2)) (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (N M : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M) (hrR : r < R * Real.cos (Real.pi / N))
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ - c‖ < r * Real.cos (Real.pi / M)) :
    annulusFlux c r R hr hR N M hN hM ξ = 0 := by
  have : NeZero M := ⟨by omega⟩
  have houter : ‖ξ - c‖ < R * Real.cos (Real.pi / N) := by
    calc ‖ξ - c‖ < r * Real.cos (Real.pi / M) := hξ
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hr.le
      _ < R * Real.cos (Real.pi / N) := by simpa using hrR
  rw [annulusFlux, doubleLayerPolygonSum_reversePolygon,
    doubleLayerPolygonSum_regularPolygonPanels_interior c R hR N hN houter,
    doubleLayerPolygonSum_regularPolygonPanels_interior c r hr M hM hξ]; ring

/-- Inside the annular domain ($r < \|\xi - c\| < R \cos(\pi/N)$), flux equals `1`. -/
theorem annulusFlux_interior
    (c : EuclideanSpace ℝ (Fin 2)) (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (N M : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M) {ξ : EuclideanSpace ℝ (Fin 2)} (hlo : r < ‖ξ - c‖)
    (hhi : ‖ξ - c‖ < R * Real.cos (Real.pi / N)) : annulusFlux c r R hr hR N M hN hM ξ = 1 := by
  have : NeZero M := ⟨by omega⟩
  rw [annulusFlux, doubleLayerPolygonSum_reversePolygon,
    doubleLayerPolygonSum_regularPolygonPanels_interior c R hR N hN hhi,
    doubleLayerPolygonSum_regularPolygonPanels_exterior c r hr M hM hlo, neg_zero, add_zero]

private theorem norm_regularPolygonPanels_midpoint_sub
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r) (N : ℕ) (hN : 3 ≤ N) (k₀ : Fin N) :
    ‖(regularPolygonPanels c r hr N hN k₀).midpoint - c‖ = r * Real.cos (Real.pi / N) := by
  have hcos_pos : 0 < Real.cos (Real.pi / N) := by
    apply Real.cos_pos_of_mem_Ioo
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hNpos],
      div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by exact_mod_cast (by omega : 2 < N))⟩
  rw [(regularPolygonPanels_geom c r hr N hN k₀).2, norm_smul,
    Real.norm_of_nonneg (mul_pos hr hcos_pos).le, (regularPolygonPanels c r hr N hN k₀).norm_normal,
    mul_one]

/-- On an outer panel midpoint of the polygonal annulus ($r < R \cos(\pi/N)$), flux is `1 / 2`. -/
theorem annulusFlux_outer_midpoint (c : EuclideanSpace ℝ (Fin 2)) (r R : ℝ) (hr : 0 < r)
    (hR : 0 < R) (N M : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M) (hrR : r < R * Real.cos (Real.pi / N))
    (k₀ : Fin N) :
    annulusFlux c r R hr hR N M hN hM (regularPolygonPanels c R hR N hN k₀).midpoint = 1 / 2 := by
  have : NeZero M := ⟨by omega⟩
  have hnorm_ξ := norm_regularPolygonPanels_midpoint_sub c R hR N hN k₀
  rw [annulusFlux, doubleLayerPolygonSum_reversePolygon,
    doubleLayerPolygonSum_regularPolygonPanels_midpoint c R hR N hN k₀,
    doubleLayerPolygonSum_regularPolygonPanels_exterior c r hr M hM (by linarith),
    neg_zero, add_zero]
/-- On an inner panel midpoint of the polygonal annulus ($r < R \cos(\pi/N)$), flux is `1 / 2`. -/
theorem annulusFlux_inner_midpoint (c : EuclideanSpace ℝ (Fin 2)) (r R : ℝ) (hr : 0 < r)
    (hR : 0 < R) (N M : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M) (hrR : r < R * Real.cos (Real.pi / N))
    (j₀ : Fin M) :
    annulusFlux c r R hr hR N M hN hM (regularPolygonPanels c r hr M hM j₀).midpoint = 1 / 2 := by
  have : NeZero M := ⟨by omega⟩
  have hnorm_ξ : ‖(regularPolygonPanels c r hr M hM j₀).midpoint - c‖ <
      R * Real.cos (Real.pi / N) := calc
    ‖(regularPolygonPanels c r hr M hM j₀).midpoint - c‖ = r * Real.cos (Real.pi / M) :=
      norm_regularPolygonPanels_midpoint_sub c r hr M hM j₀
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hr.le
    _ < R * Real.cos (Real.pi / N) := by simpa using hrR
  rw [annulusFlux, doubleLayerPolygonSum_reversePolygon,
    doubleLayerPolygonSum_regularPolygonPanels_interior c R hR N hN hnorm_ξ,
    doubleLayerPolygonSum_regularPolygonPanels_midpoint c r hr M hM j₀]; norm_num
/-- Outside the outer polygon ($\|\xi - c\| > R$) of the polygonal annulus, flux is `0`. -/
theorem annulusFlux_exterior (c : EuclideanSpace ℝ (Fin 2)) (r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (N M : ℕ) (hN : 3 ≤ N) (hM : 3 ≤ M) (hrR : r ≤ R) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : R < ‖ξ - c‖) : annulusFlux c r R hr hR N M hN hM ξ = 0 := by
  have : NeZero M := ⟨by omega⟩
  rw [annulusFlux, doubleLayerPolygonSum_reversePolygon,
    doubleLayerPolygonSum_regularPolygonPanels_exterior c R hR N hN hξ,
    doubleLayerPolygonSum_regularPolygonPanels_exterior c r hr M hM (lt_of_le_of_lt hrR hξ),
    neg_zero, add_zero]
end BoundaryElement
