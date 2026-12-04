module

public import PaperLib.Geometry.DifferentialGeometry.ConformalCurve
public import PaperLib.Geometry.Euclidean.InversiveProduct

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Osculating Circles and Osculating Spheres of Space Curves

This module develops the osculating circle of a curve in any real inner product space and the
osculating sphere of a space curve in `EuclideanSpace ℝ (Fin 3)` ($\mathbb{R}^3$):

1. **Osculating circle**: `InnerProductGeometry.osculatingCircleCenter` and
   `InnerProductGeometry.osculatingCircleRadius`, with rigid-motion and dilation laws and the
   second-order contact property `InnerProductGeometry.osculatingCircle_secondOrderContact`.
2. **Osculating sphere**: `InnerProductGeometry.osculatingSphereCenter`,
   `InnerProductGeometry.osculatingSphereRadius`, and `InnerProductGeometry.osculatingSphere` on
   `EuclideanGeometry.Sphere ℝ³`, together with the explicit radius formula (and link to
   `InnerProductGeometry.conformalArcLengthDensity`), strict comparison with the osculating circle
   radius, and signed unit normal formula (`Real.sign (frenetTorsion γ t)`).
3. **Third-order contact and uniqueness**:
   `InnerProductGeometry.osculatingSphere_thirdOrderContact`,
   `InnerProductGeometry.eq_osculatingSphereCenter_of_inner_deriv_eq_zero`,
   `InnerProductGeometry.eq_osculatingSphereCenter_of_thirdOrderContact`, and
   `InnerProductGeometry.osculatingSphere_eq_of_thirdOrderContact`.
4. **Equivariance**: proper rigid-motion invariance, positive dilation scaling, preservation of
   nondegeneracy ($\kappa_{I \circ \gamma} > 0$, $\tau_{I \circ \gamma} \neq 0$) under inversion,
   and `InnerProductGeometry.osculatingSphere_inversion`.
5. **Explicit witnesses**: exact evaluation on `InnerProductGeometry.circularHelix` and separation
   of center and radius on `InnerProductGeometry.twistedCubicCurve` at $t = 1$.

## Main declarations

- `InnerProductGeometry.osculatingCircleCenter`, `InnerProductGeometry.osculatingCircleRadius`,
  `InnerProductGeometry.osculatingCircle_secondOrderContact`: osculating circle and second-order
  contact.
- `InnerProductGeometry.osculatingSphereCenter`, `InnerProductGeometry.osculatingSphereRadius`,
  `InnerProductGeometry.osculatingSphere`, `InnerProductGeometry.mem_osculatingSphere`,
  `InnerProductGeometry.osculatingSphereRadius_eq`,
  `InnerProductGeometry.osculatingSphereCenter_sub_div_radius`: osculating sphere, radius formula,
  and signed unit radial normal.
- `InnerProductGeometry.osculatingSphere_thirdOrderContact`,
  `InnerProductGeometry.eq_osculatingSphereCenter_of_inner_deriv_eq_zero`,
  `InnerProductGeometry.eq_osculatingSphereCenter_of_thirdOrderContact`,
  `InnerProductGeometry.osculatingSphere_eq_of_thirdOrderContact`: third-order contact and
  uniqueness characterization.
- `InnerProductGeometry.osculatingSphere_rigidMotion_of_det_one`,
  `InnerProductGeometry.osculatingSphere_smul`,
  `InnerProductGeometry.frenetCurvature_inversion_pos`,
  `InnerProductGeometry.frenetTorsion_inversion_ne_zero`,
  `InnerProductGeometry.osculatingSphere_inversion`: transformation laws and inversion
  equivariance.
- `InnerProductGeometry.osculatingSphere_circularHelix`,
  `InnerProductGeometry.osculatingCircleRadius_twistedCubicCurve_one_lt_osculatingSphereRadius`,
  `InnerProductGeometry.exists_osculatingSphereCenter_ne_osculatingCircleCenter`: explicit
  witnesses.
-/

public section

open Filter WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace InnerProductGeometry

section OsculatingCircle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma deriv_smul_uncond {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (f : ℝ → F) (t : ℝ) : deriv (fun s ↦ a • f s) t = a • deriv f t := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hf : DifferentiableAt ℝ f t
    · exact (hf.hasDerivAt.const_smul a).deriv
    · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ a • f s) t := fun h ↦ by
        apply hf
        have heq : f = fun s ↦ a⁻¹ • (a • f s) := funext fun s ↦ (inv_smul_smul₀ ha (f s)).symm
        rw [heq]; exact h.const_smul a⁻¹
      simp [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot]

private lemma deriv_const_mul_uncond (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ a * f s) t = a * deriv f t := deriv_smul_uncond a f t

private lemma deriv_smul_at {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {γ : ℝ → E'} {a t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s ↦ a • γ s) t = a • deriv γ t := (hγ.hasDerivAt.const_smul a).deriv

private lemma deriv2_smul_at {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {γ : ℝ → E'} {a t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv (fun s ↦ a • γ s)) t = a • deriv (deriv γ) t := by
  have hev : deriv (fun s ↦ a • γ s) =ᶠ[nhds t] fun s ↦ a • deriv γ s := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact deriv_smul_at (hs.differentiableAt (by norm_num))
  rw [hev.deriv_eq, deriv_smul_uncond]

private lemma curveNormalAccel_smul_at {γ : ℝ → E} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 2 γ t) :
    curveNormalAccel (fun s ↦ a • γ s) t = a • curveNormalAccel γ t := by
  have h1 := deriv_smul_at (a := a) (hγ.differentiableAt (by norm_num))
  have h2 := deriv2_smul_at (a := a) hγ
  rw [curveNormalAccel_def, curveNormalAccel_def, h1, h2, smul_sub]
  congr 1
  by_cases hreg : deriv γ t = 0
  · simp [hreg]
  · have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    rw [norm_smul, Real.norm_of_nonneg ha.le, real_inner_smul_left, real_inner_smul_right,
      smul_smul, smul_smul, smul_smul]
    have hcoeff : ((a * ‖deriv γ t‖) ^ 2)⁻¹ * (a * (a * ⟪deriv (deriv γ) t, deriv γ t⟫)) * a =
        a * (‖deriv γ t‖ ^ 2)⁻¹ * ⟪deriv (deriv γ) t, deriv γ t⟫ := by field_simp [ha.ne', hn0]
    rw [hcoeff, smul_smul]

private lemma principalNormal_smul_at {γ : ℝ → E} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 2 γ t) :
    principalNormal (fun s ↦ a • γ s) t = principalNormal γ t := by
  rw [principalNormal_def, principalNormal_def, curveNormalAccel_smul_at ha hγ, norm_smul,
    Real.norm_of_nonneg ha.le, _root_.mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one]

private lemma sq_dist_sub_sq_deriv_eventuallyEq {γ : ℝ → E} {t : ℝ} (p : E) (R : ℝ)
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (fun s ↦ dist (γ s) p ^ 2 - R ^ 2) =ᶠ[nhds t] fun s ↦ 2 * ⟪deriv γ s, γ s - p⟫ := by
  filter_upwards [hγ.eventually (by simp)] with s hs
  have hds := (hs.differentiableAt (by norm_num)).hasDerivAt
  have heq : (fun r ↦ dist (γ r) p ^ 2 - R ^ 2) = fun r ↦ ⟪γ r - p, γ r - p⟫ - R ^ 2 :=
    funext fun r ↦ by rw [dist_eq_norm, real_inner_self_eq_norm_sq]
  have hhas : HasDerivAt (fun r ↦ ⟪γ r - p, γ r - p⟫ - R ^ 2) (2 * ⟪deriv γ s, γ s - p⟫) s := by
    refine (((hds.sub_const p).inner ℝ (hds.sub_const p)).sub_const (R ^ 2)).congr_deriv ?_
    rw [real_inner_comm (γ s - p) (deriv γ s)]; ring
  rw [heq]; exact hhas.deriv

private lemma sq_dist_sub_sq_deriv2_eq {γ : ℝ → E} {t : ℝ} (p : E) (R : ℝ)
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (deriv (fun s ↦ dist (γ s) p ^ 2 - R ^ 2)) t =
      2 * (⟪deriv (deriv γ) t, γ t - p⟫ + ‖deriv γ t‖ ^ 2) := by
  have hev := sq_dist_sub_sq_deriv_eventuallyEq p R hγ
  have hd1 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd2 := ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hhas : HasDerivAt (fun s ↦ 2 * ⟪deriv γ s, γ s - p⟫)
      (2 * (⟪deriv (deriv γ) t, γ t - p⟫ + ‖deriv γ t‖ ^ 2)) t := by
    refine ((hd2.inner ℝ (hd1.sub_const p)).const_mul 2).congr_deriv ?_
    rw [real_inner_self_eq_norm_sq, add_comm]
  exact hev.deriv_eq.trans hhas.deriv

/-- The osculating circle center
$c_{\mathrm{circ}}(t) = \gamma(t) + \kappa_\gamma(t)^{-1} N_\gamma(t)$ of a curve
$\gamma : \mathbb{R} \to E$ at parameter $t \in \mathbb{R}$. -/
noncomputable def osculatingCircleCenter (γ : ℝ → E) (t : ℝ) : E :=
  γ t + (frenetCurvature γ t)⁻¹ • principalNormal γ t

/-- Definitional unfolding of `InnerProductGeometry.osculatingCircleCenter`. -/
lemma osculatingCircleCenter_def (γ : ℝ → E) (t : ℝ) :
    osculatingCircleCenter γ t = γ t + (frenetCurvature γ t)⁻¹ • principalNormal γ t := by rfl

/-- The osculating circle center of a constant curve at parameter $t$ is the constant point. -/
@[simp]
theorem osculatingCircleCenter_const (x : E) (t : ℝ) :
    osculatingCircleCenter (fun _ ↦ x) t = x := by simp [osculatingCircleCenter_def]

/-- The osculating circle radius $\kappa_\gamma(t)^{-1}$ of a curve $\gamma : \mathbb{R} \to E$
at parameter $t \in \mathbb{R}$. -/
noncomputable def osculatingCircleRadius (γ : ℝ → E) (t : ℝ) : ℝ :=
  (frenetCurvature γ t)⁻¹

/-- Definitional unfolding of `InnerProductGeometry.osculatingCircleRadius`. -/
lemma osculatingCircleRadius_def (γ : ℝ → E) (t : ℝ) :
    osculatingCircleRadius γ t = (frenetCurvature γ t)⁻¹ := by rfl

/-- The osculating circle radius of a constant curve vanishes everywhere under totalized
division. -/
@[simp]
theorem osculatingCircleRadius_const (x : E) (t : ℝ) :
    osculatingCircleRadius (fun _ ↦ x) t = 0 := by simp [osculatingCircleRadius_def]

/-- The osculating circle radius is nonnegative everywhere. -/
theorem osculatingCircleRadius_nonneg (γ : ℝ → E) (t : ℝ) :
    0 ≤ osculatingCircleRadius γ t := by
  rw [osculatingCircleRadius_def]; exact inv_nonneg.mpr (frenetCurvature_nonneg γ t)

/-- When $\kappa_\gamma(t) > 0$, the osculating circle radius is strictly positive. -/
theorem osculatingCircleRadius_pos {γ : ℝ → E} {t : ℝ} (hκ : 0 < frenetCurvature γ t) :
    0 < osculatingCircleRadius γ t := by rw [osculatingCircleRadius_def]; exact inv_pos.mpr hκ

/-- Ambient rigid motions $x \mapsto Q(x) + b$ preserve the osculating circle center equivariantly
at every $C^2$ point $t$. -/
theorem osculatingCircleCenter_rigidMotion {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {γ : ℝ → E} {t : ℝ} (Q : E →ₗᵢ[ℝ] F) (b : F)
    (hγ : ContDiffAt ℝ 2 γ t) :
    osculatingCircleCenter (fun s ↦ Q (γ s) + b) t = Q (osculatingCircleCenter γ t) + b := by
  rw [osculatingCircleCenter_def, osculatingCircleCenter_def, frenetCurvature_rigidMotion Q b hγ,
    principalNormal_rigidMotion Q b hγ, map_add, map_smul]; abel

/-- Ambient rigid motions $x \mapsto Q(x) + b$ preserve the osculating circle radius at every $C^2$
point $t$. -/
theorem osculatingCircleRadius_rigidMotion {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {γ : ℝ → E} {t : ℝ} (Q : E →ₗᵢ[ℝ] F) (b : F)
    (hγ : ContDiffAt ℝ 2 γ t) :
    osculatingCircleRadius (fun s ↦ Q (γ s) + b) t = osculatingCircleRadius γ t := by
  rw [osculatingCircleRadius_def, osculatingCircleRadius_def, frenetCurvature_rigidMotion Q b hγ]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) scale the osculating circle center
by $a$ at every $C^2$ point $t$. -/
theorem osculatingCircleCenter_smul {γ : ℝ → E} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 2 γ t) :
    osculatingCircleCenter (fun s ↦ a • γ s) t = a • osculatingCircleCenter γ t := by
  rw [osculatingCircleCenter_def, osculatingCircleCenter_def, frenetCurvature_smul ha hγ,
    principalNormal_smul_at ha hγ, mul_inv, inv_inv, smul_add, smul_smul]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) scale the osculating circle radius
by $a$ at every $C^2$ point $t$. -/
theorem osculatingCircleRadius_smul {γ : ℝ → E} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 2 γ t) :
    osculatingCircleRadius (fun s ↦ a • γ s) t = a * osculatingCircleRadius γ t := by
  rw [osculatingCircleRadius_def, osculatingCircleRadius_def, frenetCurvature_smul ha hγ,
    mul_inv, inv_inv]

/-- **Second-order contact of the osculating circle**: at a $C^2$ point $t$ with
$\kappa_\gamma(t) > 0$, the squared-distance discrepancy
$g(s) = d(\gamma(s), c_{\mathrm{circ}}(t))^2 - r_{\mathrm{circ}}(t)^2$ satisfies
$g(t) = g'(t) = g''(t) = 0$. -/
theorem osculatingCircle_secondOrderContact {γ : ℝ → E} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hκ : 0 < frenetCurvature γ t) :
    let g : ℝ → ℝ := fun s ↦
      dist (γ s) (osculatingCircleCenter γ t) ^ 2 - osculatingCircleRadius γ t ^ 2
    g t = 0 ∧ deriv g t = 0 ∧ deriv (deriv g) t = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hN1 : ‖principalNormal γ t‖ = 1 := norm_principalNormal hacc
  have hdiff : γ t - osculatingCircleCenter γ t =
      -(frenetCurvature γ t)⁻¹ • principalNormal γ t := by
    rw [osculatingCircleCenter_def, neg_smul]; abel
  have hinnerN : ⟪deriv γ t, principalNormal γ t⟫ = 0 := by
    rw [principalNormal_def, real_inner_smul_right, inner_deriv_curveNormalAccel, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [dist_eq_norm, hdiff, osculatingCircleRadius_def, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_inv, abs_of_pos hκ, hN1, mul_one, sub_self]
  · rw [(sq_dist_sub_sq_deriv_eventuallyEq (osculatingCircleCenter γ t)
      (osculatingCircleRadius γ t) hγ).self_of_nhds]
    dsimp only; rw [hdiff, real_inner_smul_right, hinnerN, mul_zero, mul_zero]
  · rw [sq_dist_sub_sq_deriv2_eq (osculatingCircleCenter γ t) (osculatingCircleRadius γ t) hγ,
      hdiff]
    have hdd : deriv (deriv γ) t = curveNormalAccel γ t +
        ((‖deriv γ t‖ ^ 2)⁻¹ * ⟪deriv (deriv γ) t, deriv γ t⟫) • deriv γ t := by
      rw [curveNormalAccel_def, smul_smul]; abel
    have hna_eq : curveNormalAccel γ t =
        (‖deriv γ t‖ ^ 2 * frenetCurvature γ t) • principalNormal γ t := by
      rw [frenetCurvature_def, principalNormal_def, smul_smul]
      have hc : ‖deriv γ t‖ ^ 2 * ((‖deriv γ t‖ ^ 2)⁻¹ * ‖curveNormalAccel γ t‖) *
          ‖curveNormalAccel γ t‖⁻¹ = 1 := by
        field_simp [norm_ne_zero_iff.mpr hreg, norm_ne_zero_iff.mpr hacc]
      rw [hc, one_smul]
    rw [hdd, hna_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hN1, hinnerN]
    field_simp [hκ.ne']; ring

end OsculatingCircle

section OsculatingSphere

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma differentiableAt_frenetCurvature {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    DifferentiableAt ℝ (frenetCurvature γ) t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  let W : ℝ → ℝ³ := fun s ↦ toLp 2 (ofLp (deriv γ s) ⨯₃ ofLp (deriv (deriv γ) s))
  have hd1 : ContDiffAt ℝ 2 (deriv γ) t := hγ.derivWithin (m := 2) (by norm_num)
  have hd2 : ContDiffAt ℝ 1 (deriv (deriv γ)) t := hd1.derivWithin (m := 1) (by norm_num)
  have hW_cd : ContDiffAt ℝ 1 W t := by
    have hfi := contDiffAt_euclidean.mp (hd1.of_le (m := 1) (by norm_num))
    have hgi := contDiffAt_euclidean.mp hd2
    refine contDiffAt_euclidean.mpr fun i ↦ ?_
    fin_cases i
    · exact ((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))
    · exact ((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))
    · exact ((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))
  have hnW := (hW_cd.norm ℝ ((curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mp
    hacc)).differentiableAt one_ne_zero
  have hnv := ((hd1.norm ℝ hreg).of_le (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdiv := hnW.div (hnv.pow 3) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hreg))
  rw [funext (frenetCurvature_eq_norm_crossProduct_div γ)]
  exact hdiv

private lemma deriv_deriv_frenet_eq {γ : ℝ → ℝ³} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hreg : deriv γ t ≠ 0) :
    deriv (deriv γ) t =
      deriv (fun s ↦ ‖deriv γ s‖) t • curveTangent γ t +
        (‖deriv γ t‖ ^ 2 * frenetCurvature γ t) • principalNormal γ t := by
  have hd1 : ContDiffAt ℝ 1 (deriv γ) t := hγ.derivWithin (m := 1) (by norm_num)
  have hv := ((hd1.norm ℝ hreg).differentiableAt one_ne_zero).hasDerivAt
  have hprod : ((fun s ↦ ‖deriv γ s‖) • curveTangent γ) = deriv γ := by
    funext s
    by_cases hs : deriv γ s = 0
    · simp [curveTangent_def, hs]
    · simp only [Pi.smul_apply', curveTangent_def, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs), one_smul]
  have hsm := hv.smul (hasDerivAt_curveTangent hγ hreg)
  rw [hprod] at hsm
  rw [hsm.deriv, smul_smul, add_comm, ← mul_assoc, ← pow_two]

private lemma deriv3_frenet_eq {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    deriv (deriv (deriv γ)) t =
      ⟪deriv (deriv (deriv γ)) t, curveTangent γ t⟫ • curveTangent γ t +
        (3 * ‖deriv γ t‖ * deriv (fun s ↦ ‖deriv γ s‖) t * frenetCurvature γ t +
          ‖deriv γ t‖ ^ 3 * curveArcDeriv (frenetCurvature γ) γ t) •
          principalNormal γ t +
        (‖deriv γ t‖ ^ 3 * frenetCurvature γ t * frenetTorsion γ t) • curveBinormal γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hd1 : ContDiffAt ℝ 2 (deriv γ) t := hγ.derivWithin (m := 2) (by norm_num)
  have hv_cd : ContDiffAt ℝ 2 (fun s ↦ ‖deriv γ s‖) t := hd1.norm ℝ hreg
  have hv' := (hv_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hv := (hv_cd.differentiableAt (by norm_num)).hasDerivAt
  have hκ_has : HasDerivAt (frenetCurvature γ)
      (‖deriv γ t‖ * curveArcDeriv (frenetCurvature γ) γ t) t := by
    refine (differentiableAt_frenetCurvature hγ hκ).hasDerivAt.congr_deriv ?_
    rw [curveArcDeriv_def, smul_eq_mul, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hreg)]
  have hterm1 := hv'.hasDerivAt.smul (hasDerivAt_curveTangent (hγ.of_le (by norm_num)) hreg)
  have hterm2 := ((hv.pow 2).mul hκ_has).smul (hasDerivAt_principalNormal hγ hreg hacc)
  have hev : deriv (deriv γ) =ᶠ[nhds t]
      ((deriv fun s ↦ ‖deriv γ s‖) • curveTangent γ +
        ((fun s ↦ ‖deriv γ s‖) ^ 2 * frenetCurvature γ) • principalNormal γ) := by
    filter_upwards [hγ.eventually (by simp), hd1.continuousAt.eventually_ne hreg] with s hs hs_reg
    exact deriv_deriv_frenet_eq (hs.of_le (by norm_num)) hs_reg
  have hsum := ((hterm1.add hterm2).congr_of_eventuallyEq hev).deriv
  have hraw :
      deriv (deriv (deriv γ)) t =
        (deriv (deriv (fun s ↦ ‖deriv γ s‖)) t - ‖deriv γ t‖ ^ 3 * frenetCurvature γ t ^ 2) •
            curveTangent γ t +
          (3 * ‖deriv γ t‖ * deriv (fun s ↦ ‖deriv γ s‖) t * frenetCurvature γ t +
            ‖deriv γ t‖ ^ 3 * curveArcDeriv (frenetCurvature γ) γ t) •
            principalNormal γ t +
          (‖deriv γ t‖ ^ 3 * frenetCurvature γ t * frenetTorsion γ t) • curveBinormal γ t := by
    rw [hsum]
    simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, smul_add, smul_smul, add_smul, sub_smul]
    module
  have ha0 : ⟪deriv (deriv (deriv γ)) t, curveTangent γ t⟫ =
      deriv (deriv (fun s ↦ ‖deriv γ s‖)) t - ‖deriv γ t‖ ^ 3 * frenetCurvature γ t ^ 2 := by
    conv_lhs => rw [hraw]
    simp only [inner_add_left, real_inner_smul_left, hf.inner_t_t, hf.inner_n_t, hf.inner_b_t,
      mul_one, mul_zero, add_zero]
  rw [ha0]; exact hraw

private lemma abs_div_eq_real_sign {a : ℝ} (ha : a ≠ 0) : |a| / a = Real.sign a := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · rw [abs_of_neg hn, neg_div, div_self hn.ne, Real.sign_of_neg hn]
  · exact (ha rfl).elim
  · rw [abs_of_pos hp, div_self hp.ne', Real.sign_of_pos hp]

/-- The osculating sphere center
$c_{\mathrm{sph}}(t) = \gamma(t) + \kappa_\gamma(t)^{-1} N_\gamma(t) -
\frac{D_s \kappa_\gamma(t)}{\tau_\gamma(t) \kappa_\gamma(t)^2} B_\gamma(t)$
of a space curve $\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter $t \in \mathbb{R}$. -/
noncomputable def osculatingSphereCenter (γ : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  γ t + (frenetCurvature γ t)⁻¹ • principalNormal γ t -
    (curveArcDeriv (frenetCurvature γ) γ t /
      (frenetTorsion γ t * frenetCurvature γ t ^ 2)) • curveBinormal γ t

/-- Definitional unfolding of `InnerProductGeometry.osculatingSphereCenter`. -/
lemma osculatingSphereCenter_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingSphereCenter γ t =
      γ t + (frenetCurvature γ t)⁻¹ • principalNormal γ t -
        (curveArcDeriv (frenetCurvature γ) γ t /
          (frenetTorsion γ t * frenetCurvature γ t ^ 2)) • curveBinormal γ t := by rfl

/-- The osculating sphere center of a constant space curve at parameter $t$ is the constant
point. -/
@[simp]
theorem osculatingSphereCenter_const (x : ℝ³) (t : ℝ) :
    osculatingSphereCenter (fun _ ↦ x) t = x := by simp [osculatingSphereCenter_def]

/-- The osculating sphere radius $\|c_{\mathrm{sph}}(t) - \gamma(t)\|$ of a space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter $t \in \mathbb{R}$. -/
noncomputable def osculatingSphereRadius (γ : ℝ → ℝ³) (t : ℝ) : ℝ :=
  ‖osculatingSphereCenter γ t - γ t‖

/-- Definitional unfolding of `InnerProductGeometry.osculatingSphereRadius`. -/
lemma osculatingSphereRadius_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingSphereRadius γ t = ‖osculatingSphereCenter γ t - γ t‖ := by rfl

/-- The osculating sphere radius of a constant space curve vanishes everywhere. -/
@[simp]
theorem osculatingSphereRadius_const (x : ℝ³) (t : ℝ) :
    osculatingSphereRadius (fun _ ↦ x) t = 0 := by simp [osculatingSphereRadius_def]

/-- The osculating sphere radius is nonnegative everywhere. -/
theorem osculatingSphereRadius_nonneg (γ : ℝ → ℝ³) (t : ℝ) :
    0 ≤ osculatingSphereRadius γ t := by rw [osculatingSphereRadius_def]; exact norm_nonneg _

/-- The osculating sphere `EuclideanGeometry.Sphere ℝ³` of a space curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ at parameter $t \in \mathbb{R}$. -/
noncomputable def osculatingSphere (γ : ℝ → ℝ³) (t : ℝ) : EuclideanGeometry.Sphere ℝ³ :=
  ⟨osculatingSphereCenter γ t, osculatingSphereRadius γ t⟩

/-- Definitional unfolding of `InnerProductGeometry.osculatingSphere`. -/
lemma osculatingSphere_def (γ : ℝ → ℝ³) (t : ℝ) :
    osculatingSphere γ t = ⟨osculatingSphereCenter γ t, osculatingSphereRadius γ t⟩ := by rfl

/-- Center of the osculating sphere `InnerProductGeometry.osculatingSphere γ t`. -/
@[simp, grind =]
theorem osculatingSphere_center (γ : ℝ → ℝ³) (t : ℝ) :
    (osculatingSphere γ t).center = osculatingSphereCenter γ t := by rfl

/-- Radius of the osculating sphere `InnerProductGeometry.osculatingSphere γ t`. -/
@[simp, grind =]
theorem osculatingSphere_radius (γ : ℝ → ℝ³) (t : ℝ) :
    (osculatingSphere γ t).radius = osculatingSphereRadius γ t := by rfl

/-- The curve point $\gamma(t)$ always lies on `InnerProductGeometry.osculatingSphere γ t`. -/
@[simp]
theorem mem_osculatingSphere (γ : ℝ → ℝ³) (t : ℝ) : γ t ∈ osculatingSphere γ t := by
  rw [EuclideanGeometry.mem_sphere, dist_eq_norm, norm_sub_rev, osculatingSphere_center,
    osculatingSphere_radius, osculatingSphereRadius_def]

/-- Explicit formula for the osculating sphere radius at a non-degenerate point ($\kappa_\gamma(t)
> 0$, $\tau_\gamma(t) \neq 0$):
$R(t) = \sqrt{\kappa_\gamma(t)^2 \tau_\gamma(t)^2 + (D_s \kappa_\gamma(t))^2} /
(|\tau_\gamma(t)| \kappa_\gamma(t)^2)$. -/
theorem osculatingSphereRadius_eq {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    osculatingSphereRadius γ t =
      √(frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2 +
          curveArcDeriv (frenetCurvature γ) γ t ^ 2) /
        (|frenetTorsion γ t| * frenetCurvature γ t ^ 2) := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hsub : osculatingSphereCenter γ t - γ t =
      (frenetCurvature γ t)⁻¹ • principalNormal γ t -
        (curveArcDeriv (frenetCurvature γ) γ t /
          (frenetTorsion γ t * frenetCurvature γ t ^ 2)) • curveBinormal γ t := by
    rw [osculatingSphereCenter_def]; abel
  refine (sq_eq_sq₀ (osculatingSphereRadius_nonneg γ t) (by positivity)).mp ?_
  rw [osculatingSphereRadius_def, hsub, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, hf.norm_n, hf.norm_b, mul_one, mul_one, real_inner_smul_left,
    real_inner_smul_right, hf.inner_n_b, div_pow, Real.sq_sqrt (by positivity), mul_pow]
  simp only [mul_zero, sub_zero, sq_abs]
  field_simp [hκ.ne', hτ]

/-- The osculating sphere radius expressed via the conformal arc-length density:
$R(t) = \nu_\gamma(t) / (|\tau_\gamma(t)| \kappa_\gamma(t)^2)$. -/
theorem osculatingSphereRadius_eq_conformalArcLengthDensity {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    osculatingSphereRadius γ t =
      conformalArcLengthDensity γ t / (|frenetTorsion γ t| * frenetCurvature γ t ^ 2) := by
  rw [osculatingSphereRadius_eq hκ hτ, conformalArcLengthDensity_def, add_comm]

/-- When $\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, the osculating sphere radius is
strictly positive. -/
theorem osculatingSphereRadius_pos {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    0 < osculatingSphereRadius γ t := by
  rw [osculatingSphereRadius_eq hκ hτ]
  have hsqrt : 0 < √(frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2 +
      curveArcDeriv (frenetCurvature γ) γ t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos hsqrt (mul_pos (abs_pos.mpr hτ) (pow_pos hκ 2))

/-- At any non-degenerate point ($\kappa_\gamma(t) > 0$, $\tau_\gamma(t) \neq 0$), the osculating
circle radius never exceeds the osculating sphere radius. -/
theorem osculatingCircleRadius_le_osculatingSphereRadius {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    osculatingCircleRadius γ t ≤ osculatingSphereRadius γ t := by
  refine (sq_le_sq₀ (osculatingCircleRadius_nonneg γ t) (osculatingSphereRadius_nonneg γ t)).mp ?_
  rw [osculatingCircleRadius_def, osculatingSphereRadius_eq hκ hτ, div_pow,
    Real.sq_sqrt (by positivity), mul_pow, sq_abs, inv_pow, le_div_iff₀ (by positivity)]
  calc
    (frenetCurvature γ t ^ 2)⁻¹ * (frenetTorsion γ t ^ 2 * (frenetCurvature γ t ^ 2) ^ 2)
        = frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2 := by field_simp [hκ.ne']
    _ ≤ frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2 +
          curveArcDeriv (frenetCurvature γ) γ t ^ 2 := le_add_of_nonneg_right (sq_nonneg _)

/-- The osculating circle radius is strictly less than the osculating sphere radius if and only
if $D_s \kappa_\gamma(t) \neq 0$. -/
theorem osculatingCircleRadius_lt_osculatingSphereRadius_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    osculatingCircleRadius γ t < osculatingSphereRadius γ t ↔
      curveArcDeriv (frenetCurvature γ) γ t ≠ 0 := by
  rw [← sq_lt_sq₀ (osculatingCircleRadius_nonneg γ t) (osculatingSphereRadius_nonneg γ t),
    osculatingCircleRadius_def, osculatingSphereRadius_eq hκ hτ, div_pow,
    Real.sq_sqrt (by positivity), mul_pow, sq_abs, inv_pow, lt_div_iff₀ (by positivity)]
  have hlhs :
      (frenetCurvature γ t ^ 2)⁻¹ * (frenetTorsion γ t ^ 2 * (frenetCurvature γ t ^ 2) ^ 2) =
        frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2 := by field_simp [hκ.ne']
  rw [hlhs, lt_add_iff_pos_right, sq_pos_iff]

/-- The osculating sphere center coincides with the osculating circle center if and only if
$D_s \kappa_\gamma(t) = 0$. -/
theorem osculatingSphereCenter_eq_osculatingCircleCenter_iff {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    osculatingSphereCenter γ t = osculatingCircleCenter γ t ↔
      curveArcDeriv (frenetCurvature γ) γ t = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hB0 : curveBinormal γ t ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_curveBinormal hreg hacc]; exact one_ne_zero)
  rw [osculatingSphereCenter_def, ← osculatingCircleCenter_def, sub_eq_self, smul_eq_zero,
    or_iff_left hB0, div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff]
  exact or_iff_left (not_or.mpr ⟨hτ, hκ.ne'⟩)

/-- Signed unit radial vector from $\gamma(t)$ to the osculating sphere center:
$R(t)^{-1} (c_{\mathrm{sph}}(t) - \gamma(t)) = \mathrm{sign}(\tau_\gamma(t))\, \nu_\gamma(t)^{-1}
(\kappa_\gamma(t)\tau_\gamma(t) N_\gamma(t) - D_s \kappa_\gamma(t) B_\gamma(t))$. -/
theorem osculatingSphereCenter_sub_div_radius {γ : ℝ → ℝ³} {t : ℝ}
    (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    (osculatingSphereRadius γ t)⁻¹ • (osculatingSphereCenter γ t - γ t) =
      Real.sign (frenetTorsion γ t) •
        ((√(frenetCurvature γ t ^ 2 * frenetTorsion γ t ^ 2 +
            curveArcDeriv (frenetCurvature γ) γ t ^ 2))⁻¹ •
          ((frenetCurvature γ t * frenetTorsion γ t) • principalNormal γ t -
            curveArcDeriv (frenetCurvature γ) γ t • curveBinormal γ t)) := by
  have hsub : osculatingSphereCenter γ t - γ t =
      (frenetTorsion γ t * frenetCurvature γ t ^ 2)⁻¹ •
        ((frenetCurvature γ t * frenetTorsion γ t) • principalNormal γ t -
          curveArcDeriv (frenetCurvature γ) γ t • curveBinormal γ t) := by
    rw [osculatingSphereCenter_def, smul_sub, smul_smul, smul_smul]
    have h1 : (frenetTorsion γ t * frenetCurvature γ t ^ 2)⁻¹ *
        (frenetCurvature γ t * frenetTorsion γ t) = (frenetCurvature γ t)⁻¹ := by
      field_simp [hκ.ne', hτ]
    have h2 : (frenetTorsion γ t * frenetCurvature γ t ^ 2)⁻¹ *
        curveArcDeriv (frenetCurvature γ) γ t =
        curveArcDeriv (frenetCurvature γ) γ t / (frenetTorsion γ t * frenetCurvature γ t ^ 2) := by
      ring
    rw [h1, h2]; abel
  rw [osculatingSphereRadius_eq hκ hτ, hsub, smul_smul, smul_smul, inv_div,
    ← abs_div_eq_real_sign hτ]
  congr 1; field_simp [hκ.ne', hτ]

/-! ### Third-Order Contact and Uniqueness -/

private lemma sq_dist_sub_sq_deriv3_eq {γ : ℝ → ℝ³} {t : ℝ} (p : ℝ³) (R : ℝ)
    (hγ : ContDiffAt ℝ 3 γ t) :
    deriv (deriv (deriv (fun s ↦ dist (γ s) p ^ 2 - R ^ 2))) t =
      2 * (⟪deriv (deriv (deriv γ)) t, γ t - p⟫ + 3 * ⟪deriv (deriv γ) t, deriv γ t⟫) := by
  have hev : deriv (deriv (fun s ↦ dist (γ s) p ^ 2 - R ^ 2)) =ᶠ[nhds t]
      fun s ↦ 2 * (⟪deriv (deriv γ) s, γ s - p⟫ + ‖deriv γ s‖ ^ 2) := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact sq_dist_sub_sq_deriv2_eq p R (hs.of_le (by norm_num))
  have hd1 := (hγ.differentiableAt (by norm_num)).hasDerivAt
  have hd2 := ((hγ.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hd3 := (((hγ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hnorm : HasDerivAt (fun s ↦ ‖deriv γ s‖ ^ 2) (2 * ⟪deriv (deriv γ) t, deriv γ t⟫) t := by
    have heq : (fun s ↦ ‖deriv γ s‖ ^ 2) = fun s ↦ ⟪deriv γ s, deriv γ s⟫ :=
      funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
    rw [heq]; refine (hd2.inner ℝ hd2).congr_deriv ?_; rw [real_inner_comm (deriv γ t)]; ring
  have hhas :
      HasDerivAt (fun s ↦ 2 * (⟪deriv (deriv γ) s, γ s - p⟫ + ‖deriv γ s‖ ^ 2))
        (2 * (⟪deriv (deriv (deriv γ)) t, γ t - p⟫ + 3 * ⟪deriv (deriv γ) t, deriv γ t⟫)) t := by
    refine (((hd3.inner ℝ (hd1.sub_const p)).add hnorm).const_mul 2).congr_deriv ?_; ring
  exact hev.deriv_eq.trans hhas.deriv

private lemma inner_deriv_expansion_eq {γ : ℝ → ℝ³} {t : ℝ} (p : ℝ³)
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) :
    let v := ‖deriv γ t‖
    let v' := deriv (fun s ↦ ‖deriv γ s‖) t
    let α := ⟪curveTangent γ t, p - γ t⟫
    let β := ⟪principalNormal γ t, p - γ t⟫
    let δ := ⟪curveBinormal γ t, p - γ t⟫
    ⟪deriv γ t, γ t - p⟫ = -(v * α) ∧
      deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫) t =
        -(v' * α + v ^ 2 * frenetCurvature γ t * β - v ^ 2) ∧
      deriv (deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫)) t =
        -(⟪deriv (deriv (deriv γ)) t, curveTangent γ t⟫ * α) -
          (3 * v * v' * frenetCurvature γ t +
            v ^ 3 * curveArcDeriv (frenetCurvature γ) γ t) * β -
          (v ^ 3 * frenetCurvature γ t * frenetTorsion γ t) * δ + 3 * (v * v') := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  have hdiff_p : γ t - p = -(p - γ t) := by abel
  have hp_exp := hf.eq_inner_smul_add (p - γ t)
  have hd_eq : deriv γ t = ‖deriv γ t‖ • curveTangent γ t := by
    rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg), one_smul]
  have hdd_eq := deriv_deriv_frenet_eq (hγ.of_le (by norm_num)) hreg
  have hddd_eq := deriv3_frenet_eq hγ hκ
  have h1 : ⟪deriv γ t, γ t - p⟫ = -(‖deriv γ t‖ * ⟪curveTangent γ t, p - γ t⟫) := by
    conv_lhs => rw [hdiff_p, inner_neg_right, hd_eq, real_inner_smul_left]
  have hev_inner : (fun s ↦ ⟪deriv γ s, γ s - p⟫) =ᶠ[nhds t]
      fun s ↦ 2⁻¹ * deriv (fun r ↦ dist (γ r) p ^ 2 - 0 ^ 2) s := by
    filter_upwards [sq_dist_sub_sq_deriv_eventuallyEq p 0 (hγ.of_le (by norm_num))] with s hs
    rw [hs]; ring
  have hd_inner2 :
      deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫) t =
        ⟪deriv (deriv γ) t, γ t - p⟫ + ‖deriv γ t‖ ^ 2 := by
    rw [hev_inner.deriv_eq, deriv_const_mul_uncond,
      sq_dist_sub_sq_deriv2_eq p 0 (hγ.of_le (by norm_num))]
    ring
  have h2 :
      deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫) t =
        -(deriv (fun s ↦ ‖deriv γ s‖) t * ⟪curveTangent γ t, p - γ t⟫ +
          ‖deriv γ t‖ ^ 2 * frenetCurvature γ t * ⟪principalNormal γ t, p - γ t⟫ -
          ‖deriv γ t‖ ^ 2) := by
    rw [hd_inner2, hdiff_p, inner_neg_right]
    conv_lhs => lhs; rw [hdd_eq, hp_exp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b]
    ring
  have hev2 : deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫) =ᶠ[nhds t]
      fun s ↦ 2⁻¹ * deriv (deriv (fun r ↦ dist (γ r) p ^ 2 - 0 ^ 2)) s := by
    filter_upwards [hev_inner.deriv] with s hs; rw [hs, deriv_const_mul_uncond]
  have hd_inner3 :
      deriv (deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫)) t =
        ⟪deriv (deriv (deriv γ)) t, γ t - p⟫ + 3 * ⟪deriv (deriv γ) t, deriv γ t⟫ := by
    rw [hev2.deriv_eq, deriv_const_mul_uncond, sq_dist_sub_sq_deriv3_eq p 0 hγ]; ring
  have hdd_inner :
      ⟪deriv (deriv γ) t, deriv γ t⟫ = ‖deriv γ t‖ * deriv (fun s ↦ ‖deriv γ s‖) t := by
    conv_lhs => rw [hdd_eq, hd_eq]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hf.inner_t_t,
      hf.inner_n_t]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [hd_inner3, hdd_inner, hdiff_p, inner_neg_right]
  conv_lhs => lhs; rw [hddd_eq, hp_exp]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hf.inner_t_t, hf.inner_t_n, hf.inner_t_b, hf.inner_n_t, hf.inner_n_n, hf.inner_n_b,
    hf.inner_b_t, hf.inner_b_n, hf.inner_b_b]
  ring

/-- **Third-order contact of the osculating sphere**: at a $C^3$ point $t$ with
$\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, the squared-distance discrepancy
$g(s) = d(\gamma(s), c_{\mathrm{sph}}(t))^2 - R(t)^2$ satisfies
$g(t) = g'(t) = g''(t) = g'''(t) = 0$. -/
theorem osculatingSphere_thirdOrderContact {γ : ℝ → ℝ³} {t : ℝ}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    let g : ℝ → ℝ := fun s ↦
      dist (γ s) (osculatingSphereCenter γ t) ^ 2 - osculatingSphereRadius γ t ^ 2
    g t = 0 ∧ deriv g t = 0 ∧ deriv (deriv g) t = 0 ∧ deriv (deriv (deriv g)) t = 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  let c := osculatingSphereCenter γ t
  let R := osculatingSphereRadius γ t
  have hsub : c - γ t = (frenetCurvature γ t)⁻¹ • principalNormal γ t -
      (curveArcDeriv (frenetCurvature γ) γ t /
        (frenetTorsion γ t * frenetCurvature γ t ^ 2)) • curveBinormal γ t := by
    dsimp only [c]; rw [osculatingSphereCenter_def]; abel
  have hα : ⟪curveTangent γ t, c - γ t⟫ = 0 := by
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hf.inner_t_n,
      hf.inner_t_b, mul_zero, mul_zero, sub_zero]
  have hβ : ⟪principalNormal γ t, c - γ t⟫ = (frenetCurvature γ t)⁻¹ := by
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hf.inner_n_n,
      hf.inner_n_b, mul_one, mul_zero, sub_zero]
  have hδ : ⟪curveBinormal γ t, c - γ t⟫ =
      -(curveArcDeriv (frenetCurvature γ) γ t /
        (frenetTorsion γ t * frenetCurvature γ t ^ 2)) := by
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hf.inner_b_n,
      hf.inner_b_b, mul_zero, mul_one, zero_sub]
  obtain ⟨hi1, hi2, hi3⟩ := inner_deriv_expansion_eq c hγ hκ
  have h1_zero : ⟪deriv γ t, γ t - c⟫ = 0 := by rw [hi1, hα, mul_zero, neg_zero]
  have h2_zero : deriv (fun s ↦ ⟪deriv γ s, γ s - c⟫) t = 0 := by
    rw [hi2, hα, hβ, mul_zero, zero_add]; field_simp [hκ.ne']; ring
  have h3_zero : deriv (deriv (fun s ↦ ⟪deriv γ s, γ s - c⟫)) t = 0 := by
    rw [hi3, hα, hβ, hδ]; field_simp [hκ.ne', hτ]; ring
  have hev_g' := sq_dist_sub_sq_deriv_eventuallyEq c R (hγ.of_le (by norm_num))
  have hev_g'' : deriv (deriv (fun s ↦ dist (γ s) c ^ 2 - R ^ 2)) =ᶠ[nhds t]
      fun s ↦ 2 * deriv (fun r ↦ ⟪deriv γ r, γ r - c⟫) s := by
    filter_upwards [hev_g'.deriv] with s hs; rw [hs, deriv_const_mul_uncond]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; rw [dist_eq_norm, norm_sub_rev, ← osculatingSphereRadius_def, sub_self]
  · rw [hev_g'.self_of_nhds]; dsimp only; rw [h1_zero, mul_zero]
  · rw [hev_g'.deriv_eq, deriv_const_mul_uncond, h2_zero, mul_zero]
  · rw [hev_g''.deriv_eq, deriv_const_mul_uncond, h3_zero, mul_zero]

/-- **Uniqueness of the osculating sphere center (inner-product form)**: any point $p \in
\mathbb{R}^3$ satisfying $\langle \gamma'(t), \gamma(t) - p \rangle = 0$ and vanishing first and
second derivatives of $s \mapsto \langle \gamma'(s), \gamma(s) - p \rangle$ at a $C^3$ point $t$
with $\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$ equals `osculatingSphereCenter γ t`. -/
theorem eq_osculatingSphereCenter_of_inner_deriv_eq_zero {γ : ℝ → ℝ³} {t : ℝ} {p : ℝ³}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (h1 : ⟪deriv γ t, γ t - p⟫ = 0)
    (h2 : deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫) t = 0)
    (h3 : deriv (deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫)) t = 0) :
    p = osculatingSphereCenter γ t := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp hκ
  have hf := isRightHandedFrame3_frenetFrame hreg hacc
  obtain ⟨hi1, hi2, hi3⟩ := inner_deriv_expansion_eq p hγ hκ
  have hnv : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hα : ⟪curveTangent γ t, p - γ t⟫ = 0 := by
    rw [hi1, neg_eq_zero, mul_eq_zero] at h1; exact h1.resolve_left hnv
  have hβ : ⟪principalNormal γ t, p - γ t⟫ = (frenetCurvature γ t)⁻¹ := by
    rw [hi2, hα, mul_zero, zero_add, neg_eq_zero, sub_eq_zero] at h2
    have hmul : ‖deriv γ t‖ ^ 2 * frenetCurvature γ t * ⟪principalNormal γ t, p - γ t⟫ =
        ‖deriv γ t‖ ^ 2 * frenetCurvature γ t * (frenetCurvature γ t)⁻¹ := by
      rw [h2]; field_simp [hκ.ne']
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hnv) hκ.ne') hmul
  have hδ : ⟪curveBinormal γ t, p - γ t⟫ =
      -(curveArcDeriv (frenetCurvature γ) γ t /
        (frenetTorsion γ t * frenetCurvature γ t ^ 2)) := by
    rw [hi3, hα, hβ] at h3
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hnv) hκ.ne') hτ)
    have h3' : ‖deriv γ t‖ ^ 3 * frenetCurvature γ t * frenetTorsion γ t *
        ⟪curveBinormal γ t, p - γ t⟫ =
        -(3 * ‖deriv γ t‖ * deriv (fun s ↦ ‖deriv γ s‖) t * frenetCurvature γ t +
          ‖deriv γ t‖ ^ 3 * curveArcDeriv (frenetCurvature γ) γ t) * (frenetCurvature γ t)⁻¹ +
          3 * (‖deriv γ t‖ * deriv (fun s ↦ ‖deriv γ s‖) t) := by linarith [h3]
    rw [h3']; field_simp [hκ.ne', hτ]; ring
  have hp_exp := hf.eq_inner_smul_add (p - γ t)
  rw [hα, hβ, hδ, zero_smul, zero_add] at hp_exp
  calc
    p = γ t + (p - γ t) := by abel
    _ = osculatingSphereCenter γ t := by rw [hp_exp, osculatingSphereCenter_def, neg_smul]; abel

/-- **Uniqueness of the osculating sphere center (contact form)**: if $s \mapsto d(\gamma(s), p)^2
- R^2$ has vanishing first, second, and third derivatives at a $C^3$ point $t$ with
$\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, then $p = c_{\mathrm{sph}}(t)$. -/
theorem eq_osculatingSphereCenter_of_thirdOrderContact {γ : ℝ → ℝ³} {t R : ℝ} {p : ℝ³}
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (h1 : deriv (fun s ↦ dist (γ s) p ^ 2 - R ^ 2) t = 0)
    (h2 : deriv (deriv (fun s ↦ dist (γ s) p ^ 2 - R ^ 2)) t = 0)
    (h3 : deriv (deriv (deriv (fun s ↦ dist (γ s) p ^ 2 - R ^ 2))) t = 0) :
    p = osculatingSphereCenter γ t := by
  have hev := sq_dist_sub_sq_deriv_eventuallyEq p R (hγ.of_le (by norm_num))
  have h1' : ⟪deriv γ t, γ t - p⟫ = 0 := by
    rw [hev.self_of_nhds, mul_eq_zero] at h1; exact h1.resolve_left two_ne_zero
  have h2' : deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫) t = 0 := by
    rw [hev.deriv_eq, deriv_const_mul_uncond, mul_eq_zero] at h2; exact h2.resolve_left two_ne_zero
  have hev2 : deriv (deriv (fun s ↦ dist (γ s) p ^ 2 - R ^ 2)) =ᶠ[nhds t]
      fun s ↦ 2 * deriv (fun r ↦ ⟪deriv γ r, γ r - p⟫) s := by
    filter_upwards [hev.deriv] with s hs; rw [hs, deriv_const_mul_uncond]
  have h3' : deriv (deriv (fun s ↦ ⟪deriv γ s, γ s - p⟫)) t = 0 := by
    rw [hev2.deriv_eq, deriv_const_mul_uncond, mul_eq_zero] at h3; exact h3.resolve_left two_ne_zero
  exact eq_osculatingSphereCenter_of_inner_deriv_eq_zero hγ hκ hτ h1' h2' h3'

/-- **Uniqueness of the osculating sphere**: any sphere $s$ of nonnegative radius having
third-order contact with $\gamma$ at a $C^3$ point $t$ with $\kappa_\gamma(t) > 0$ and
$\tau_\gamma(t) \neq 0$ coincides with `InnerProductGeometry.osculatingSphere γ t`. -/
theorem osculatingSphere_eq_of_thirdOrderContact {γ : ℝ → ℝ³} {t : ℝ}
    {s : EuclideanGeometry.Sphere ℝ³} (hs : 0 ≤ s.radius)
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0)
    (h0 : dist (γ t) s.center ^ 2 - s.radius ^ 2 = 0)
    (h1 : deriv (fun r ↦ dist (γ r) s.center ^ 2 - s.radius ^ 2) t = 0)
    (h2 : deriv (deriv (fun r ↦ dist (γ r) s.center ^ 2 - s.radius ^ 2)) t = 0)
    (h3 : deriv (deriv (deriv (fun r ↦ dist (γ r) s.center ^ 2 - s.radius ^ 2))) t = 0) :
    s = osculatingSphere γ t := by
  have hc := eq_osculatingSphereCenter_of_thirdOrderContact hγ hκ hτ h1 h2 h3
  have hr : s.radius = osculatingSphereRadius γ t := by
    have hsq : s.radius ^ 2 = osculatingSphereRadius γ t ^ 2 := by
      rw [osculatingSphereRadius_def, ← hc, ← norm_sub_rev, ← dist_eq_norm]; linarith [h0]
    exact (sq_eq_sq₀ hs (osculatingSphereRadius_nonneg γ t)).mp hsq
  ext1 <;> [exact hc; exact hr]

/-! ### Rigid-Motion, Dilation, and Inversion Equivariance -/

private lemma frenetTorsion_rigidMotion_uncond {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (c : ℝ³) (hγ : ContDiffAt ℝ 3 γ t) :
    frenetTorsion (fun s ↦ ρ (γ s) + c) t = frenetTorsion γ t := by
  by_cases hreg : deriv γ t = 0
  · have hd : deriv (fun s ↦ ρ (γ s) + c) t = 0 := by
      have hhas : HasDerivAt (fun s ↦ ρ (γ s) + c) (ρ (deriv γ t)) t :=
        (ρ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hγ.differentiableAt (by norm_num)).hasDerivAt).add_const c
      rw [hhas.deriv, hreg, map_zero]
    simp [frenetTorsion_def, hreg, hd]
  · by_cases hacc : curveNormalAccel γ t = 0
    · have hN := principalNormal_rigidMotion ρ.toLinearIsometry c (hγ.of_le (by norm_num))
      have hN0 : principalNormal γ t = 0 := by simp [principalNormal_def, hacc]
      change principalNormal (fun s ↦ ρ (γ s) + c) t = ρ (principalNormal γ t) at hN
      rw [hN0, map_zero] at hN; simp [frenetTorsion_def, hN, hN0]
    · exact frenetTorsion_rigidMotion_of_det_one hdet c hγ hreg hacc

private lemma curveBinormal_smul_at {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 2 γ t) :
    curveBinormal (fun s ↦ a • γ s) t = curveBinormal γ t := by
  have hT : curveTangent (fun s ↦ a • γ s) t = curveTangent γ t := by
    rw [curveTangent_def, curveTangent_def, deriv_smul_at (hγ.differentiableAt (by norm_num)),
      norm_smul, Real.norm_of_nonneg ha.le, _root_.mul_inv_rev, smul_smul,
      mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  rw [curveBinormal_def, curveBinormal_def, hT, principalNormal_smul_at ha hγ]

/-- Orientation-preserving Euclidean rigid motions $x \mapsto \rho(x) + b$ ($\det \rho = 1$)
map the osculating sphere center of a $C^3$ space curve equivariantly. -/
theorem osculatingSphereCenter_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (b : ℝ³) (hγ : ContDiffAt ℝ 3 γ t) :
    osculatingSphereCenter (fun s ↦ ρ (γ s) + b) t = ρ (osculatingSphereCenter γ t) + b := by
  have hκ_ev : frenetCurvature (fun s ↦ ρ (γ s) + b) =ᶠ[nhds t] frenetCurvature γ := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact frenetCurvature_rigidMotion ρ.toLinearIsometry b (hs.of_le (by norm_num))
  have hκ' :
      curveArcDeriv (frenetCurvature (fun s ↦ ρ (γ s) + b)) (fun s ↦ ρ (γ s) + b) t =
        curveArcDeriv (frenetCurvature γ) γ t := by
    rw [curveArcDeriv_congr_of_eventuallyEq hκ_ev EventuallyEq.rfl]
    exact curveArcDeriv_rigidMotion ρ.toLinearIsometry b (hγ.differentiableAt (by norm_num))
  have hN := principalNormal_rigidMotion ρ.toLinearIsometry b (hγ.of_le (by norm_num))
  have hB := curveBinormal_rigidMotion_of_det_one hdet b (hγ.of_le (by norm_num))
  change principalNormal (fun s ↦ ρ (γ s) + b) t = ρ (principalNormal γ t) at hN
  change curveBinormal (fun s ↦ ρ (γ s) + b) t = ρ (curveBinormal γ t) at hB
  rw [osculatingSphereCenter_def, osculatingSphereCenter_def, hκ_ev.self_of_nhds,
    frenetTorsion_rigidMotion_uncond hdet b hγ, hκ', hN, hB, map_sub, map_add, map_smul, map_smul]
  abel

/-- Orientation-preserving Euclidean rigid motions $x \mapsto \rho(x) + b$ ($\det \rho = 1$)
preserve the osculating sphere radius of a $C^3$ space curve. -/
theorem osculatingSphereRadius_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (b : ℝ³) (hγ : ContDiffAt ℝ 3 γ t) :
    osculatingSphereRadius (fun s ↦ ρ (γ s) + b) t = osculatingSphereRadius γ t := by
  rw [osculatingSphereRadius_def, osculatingSphereRadius_def,
    osculatingSphereCenter_rigidMotion_of_det_one hdet b hγ]
  have heq : (ρ (osculatingSphereCenter γ t) + b) - (ρ (γ t) + b) =
      ρ (osculatingSphereCenter γ t - γ t) := by rw [map_sub]; abel
  rw [heq, ρ.norm_map]

/-- Orientation-preserving Euclidean rigid motions $x \mapsto \rho(x) + b$ ($\det \rho = 1$)
map the osculating sphere of a $C^3$ space curve equivariantly. -/
theorem osculatingSphere_rigidMotion_of_det_one {γ : ℝ → ℝ³} {t : ℝ}
    {ρ : ℝ³ ≃ₗᵢ[ℝ] ℝ³} (hdet : ρ.toLinearMap.det = 1) (b : ℝ³) (hγ : ContDiffAt ℝ 3 γ t) :
    osculatingSphere (fun s ↦ ρ (γ s) + b) t =
      ⟨ρ (osculatingSphere γ t).center + b, (osculatingSphere γ t).radius⟩ := by
  ext1
  · exact osculatingSphereCenter_rigidMotion_of_det_one hdet b hγ
  · exact osculatingSphereRadius_rigidMotion_of_det_one hdet b hγ

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) scale the osculating sphere center
of a $C^3$ space curve by $a$. -/
theorem osculatingSphereCenter_smul {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    osculatingSphereCenter (fun s ↦ a • γ s) t = a • osculatingSphereCenter γ t := by
  have hκ_ev :
      frenetCurvature (fun s ↦ a • γ s) =ᶠ[nhds t] fun s ↦ a⁻¹ * frenetCurvature γ s := by
    filter_upwards [hγ.eventually (by simp)] with s hs
    exact frenetCurvature_smul ha (hs.of_le (by norm_num))
  have hκ' :
      curveArcDeriv (frenetCurvature (fun s ↦ a • γ s)) (fun s ↦ a • γ s) t =
        a⁻¹ ^ 2 * curveArcDeriv (frenetCurvature γ) γ t := by
    rw [curveArcDeriv_congr_of_eventuallyEq hκ_ev EventuallyEq.rfl,
      curveArcDeriv_smul ha (hγ.differentiableAt (by norm_num)),
      curveArcDeriv_const_mul a⁻¹ (frenetCurvature γ) γ t, smul_eq_mul, ← mul_assoc, pow_two]
  have hcoeff :
      (a⁻¹ ^ 2 * curveArcDeriv (frenetCurvature γ) γ t) /
          ((a⁻¹ * frenetTorsion γ t) * (a⁻¹ * frenetCurvature γ t) ^ 2) =
        a * (curveArcDeriv (frenetCurvature γ) γ t /
          (frenetTorsion γ t * frenetCurvature γ t ^ 2)) := by
    have hden : (a⁻¹ * frenetTorsion γ t) * (a⁻¹ * frenetCurvature γ t) ^ 2 =
        a⁻¹ ^ 3 * (frenetTorsion γ t * frenetCurvature γ t ^ 2) := by ring
    rw [hden, ← div_mul_div_comm, show a⁻¹ ^ 2 / a⁻¹ ^ 3 = a by field_simp [ha.ne']]
  rw [osculatingSphereCenter_def, osculatingSphereCenter_def, hκ_ev.self_of_nhds,
    frenetTorsion_smul ha hγ, hκ', principalNormal_smul_at ha (hγ.of_le (by norm_num)),
    curveBinormal_smul_at ha (hγ.of_le (by norm_num)), hcoeff, mul_inv, inv_inv, smul_sub,
    smul_add, smul_smul, smul_smul]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) scale the osculating sphere radius
of a $C^3$ space curve by $a$. -/
theorem osculatingSphereRadius_smul {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    osculatingSphereRadius (fun s ↦ a • γ s) t = a * osculatingSphereRadius γ t := by
  rw [osculatingSphereRadius_def, osculatingSphereRadius_def, osculatingSphereCenter_smul ha hγ,
    ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]

/-- Positive ambient dilations $x \mapsto a \cdot x$ ($a > 0$) transform the osculating sphere of
a $C^3$ space curve by $(c, R) \mapsto (a \cdot c, a R)$. -/
theorem osculatingSphere_smul {γ : ℝ → ℝ³} {a t : ℝ} (ha : 0 < a)
    (hγ : ContDiffAt ℝ 3 γ t) :
    osculatingSphere (fun s ↦ a • γ s) t =
      ⟨a • (osculatingSphere γ t).center, a * (osculatingSphere γ t).radius⟩ := by
  ext1
  · exact osculatingSphereCenter_smul ha hγ
  · exact osculatingSphereRadius_smul ha hγ

private lemma thirdOrderContact_mul {F φ g : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 φ t) (hg : ContDiffAt ℝ 3 g t)
    (hF : F =ᶠ[nhds t] fun s ↦ φ s * g s)
    (hg0 : g t = 0) (hg1 : deriv g t = 0) (hg2 : deriv (deriv g) t = 0)
    (hg3 : deriv (deriv (deriv g)) t = 0) :
    F t = 0 ∧ deriv F t = 0 ∧ deriv (deriv F) t = 0 ∧ deriv (deriv (deriv F)) t = 0 := by
  let f1 : ℝ → ℝ := fun s ↦ deriv φ s * g s + φ s * deriv g s
  let f2 : ℝ → ℝ :=
    fun s ↦ deriv (deriv φ) s * g s + 2 * (deriv φ s * deriv g s) + φ s * deriv (deriv g) s
  have hf1_eq : deriv F =ᶠ[nhds t] f1 := by
    refine hF.deriv.trans ?_
    filter_upwards [hφ.eventually (by simp), hg.eventually (by simp)] with s hφs hgs
    exact ((hφs.differentiableAt (by norm_num)).hasDerivAt.mul
      (hgs.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hf2_eq : deriv (deriv F) =ᶠ[nhds t] f2 := by
    refine hf1_eq.deriv.trans ?_
    have hφ1 := hφ.derivWithin (m := 2) (by norm_num)
    have hg1' := hg.derivWithin (m := 2) (by norm_num)
    filter_upwards [hφ.eventually (by simp), hg.eventually (by simp),
      hφ1.eventually (by simp), hg1'.eventually (by simp)] with s hφs hgs hφ1s hg1s
    have ha := (hφs.differentiableAt (by norm_num)).hasDerivAt
    have hb := (hgs.differentiableAt (by norm_num)).hasDerivAt
    have ha1 := (hφ1s.differentiableAt (by norm_num)).hasDerivAt
    have hb1 := (hg1s.differentiableAt (by norm_num)).hasDerivAt
    refine ((ha1.mul hb).add (ha.mul hb1)).congr_deriv ?_ |>.deriv; ring
  refine ⟨hF.eq_of_nhds.trans (by simp [hg0]), ?_, ?_, ?_⟩
  · rw [hf1_eq.eq_of_nhds]; simp [f1, hg0, hg1]
  · rw [hf2_eq.eq_of_nhds]; simp [f2, hg0, hg1, hg2]
  · have ha := (hφ.differentiableAt (by norm_num)).hasDerivAt
    have hb := (hg.differentiableAt (by norm_num)).hasDerivAt
    have ha1 := ((hφ.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hb1 := ((hg.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have ha2 := (((hφ.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hb2 := (((hg.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hhas : HasDerivAt f2 0 t := by
      refine (((ha2.mul hb).add ((ha1.mul hb1).const_mul 2)).add (ha.mul hb2)).congr_deriv ?_
      simp [hg0, hg1, hg2, hg3]
    exact hf2_eq.deriv_eq.trans hhas.deriv

private lemma thirdOrderContact_inversion {γ : ℝ → ℝ³} {t : ℝ} {p₀ : ℝ³} {ρ : ℝ}
    {s : EuclideanGeometry.Sphere ℝ³}
    (hp₀_curve : p₀ ≠ γ t) (hs_pow : s.power p₀ ≠ 0) (hγ : ContDiffAt ℝ 3 γ t)
    (h0 : dist (γ t) s.center ^ 2 - s.radius ^ 2 = 0)
    (h1 : deriv (fun r ↦ dist (γ r) s.center ^ 2 - s.radius ^ 2) t = 0)
    (h2 : deriv (deriv (fun r ↦ dist (γ r) s.center ^ 2 - s.radius ^ 2)) t = 0)
    (h3 : deriv (deriv (deriv (fun r ↦ dist (γ r) s.center ^ 2 - s.radius ^ 2))) t = 0) :
    let γ' : ℝ → ℝ³ := EuclideanGeometry.inversion p₀ ρ ∘ γ
    let s' : EuclideanGeometry.Sphere ℝ³ := s.inversionImage p₀ ρ
    let g' : ℝ → ℝ := fun r ↦ dist (γ' r) s'.center ^ 2 - s'.radius ^ 2
    ContDiffAt ℝ 3 γ' t ∧
      g' t = 0 ∧ deriv g' t = 0 ∧ deriv (deriv g') t = 0 ∧ deriv (deriv (deriv g')) t = 0 := by
  let γ' : ℝ → ℝ³ := EuclideanGeometry.inversion p₀ ρ ∘ γ
  let s' : EuclideanGeometry.Sphere ℝ³ := s.inversionImage p₀ ρ
  let φ : ℝ → ℝ := fun r ↦ ρ ^ 4 / (s.power p₀ * ⟪γ r - p₀, γ r - p₀⟫)
  let g : ℝ → ℝ := fun r ↦ dist (γ r) s.center ^ 2 - s.radius ^ 2
  let g' : ℝ → ℝ := fun r ↦ dist (γ' r) s'.center ^ 2 - s'.radius ^ 2
  have hγ_inv : ContDiffAt ℝ 3 γ' t :=
    (EuclideanGeometry.contDiffAt_inversion hp₀_curve.symm).comp t hγ
  have hφ_cd : ContDiffAt ℝ 3 φ t := by
    have hsub : ContDiffAt ℝ 3 (fun r ↦ γ r - p₀) t := hγ.sub contDiffAt_const
    have hden : s.power p₀ * ⟪γ t - p₀, γ t - p₀⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
      exact mul_ne_zero hs_pow (pow_ne_zero 2 (dist_ne_zero.mpr hp₀_curve.symm))
    exact contDiffAt_const.div (contDiffAt_const.mul (hsub.inner ℝ hsub)) hden
  have hg_cd : ContDiffAt ℝ 3 g t := by
    have heq : g = fun r ↦ ⟪γ r - s.center, γ r - s.center⟫ - s.radius ^ 2 :=
      funext fun r ↦ by dsimp only [g]; rw [dist_eq_norm, real_inner_self_eq_norm_sq]
    rw [heq]
    have hsub : ContDiffAt ℝ 3 (fun r ↦ γ r - s.center) t := hγ.sub contDiffAt_const
    exact (hsub.inner ℝ hsub).sub contDiffAt_const
  have hcongr : g' =ᶠ[nhds t] fun r ↦ φ r * g r := by
    filter_upwards [(hγ.differentiableAt (by norm_num)).continuousAt.eventually_ne
      hp₀_curve.symm] with r hr
    have heq : ⟪γ r - p₀, γ r - p₀⟫ = dist (γ r) p₀ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
    dsimp only [g', γ', φ, g, s']
    rw [Function.comp_apply, EuclideanGeometry.inversion_sq_dist_sub_sq_radius_eq ρ hr hs_pow, heq]
  exact ⟨hγ_inv, thirdOrderContact_mul hφ_cd hg_cd hcongr h0 h1 h2 h3⟩

/-- Sphere inversion away from the osculating sphere preserves positivity of Frenet curvature:
if $\rho \neq 0$, $p_0 \notin S_\gamma(t)$, $\gamma$ is $C^3$ at $t$, $\kappa_\gamma(t) > 0$, and
$\tau_\gamma(t) \neq 0$, then $\kappa_{I \circ \gamma}(t) > 0$. -/
theorem frenetCurvature_inversion_pos {γ : ℝ → ℝ³} {t : ℝ} {p₀ : ℝ³} {ρ : ℝ}
    (hρ : ρ ≠ 0) (hp₀_sphere : p₀ ∉ osculatingSphere γ t)
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    0 < frenetCurvature (EuclideanGeometry.inversion p₀ ρ ∘ γ) t := by
  let s := osculatingSphere γ t
  let s' := s.inversionImage p₀ ρ
  let γ' := EuclideanGeometry.inversion p₀ ρ ∘ γ
  have hp₀_curve : p₀ ≠ γ t := fun h ↦ hp₀_sphere (h ▸ mem_osculatingSphere γ t)
  have hs_pow : s.power p₀ ≠ 0 := fun hp ↦
    hp₀_sphere ((s.power_eq_zero_iff_mem_sphere (osculatingSphereRadius_nonneg γ t)).mp hp)
  obtain ⟨hg0, hg1, hg2, hg3⟩ := osculatingSphere_thirdOrderContact hγ hκ hτ
  obtain ⟨hγ_inv, _, hg'1, hg'2, _⟩ :=
    thirdOrderContact_inversion (ρ := ρ) hp₀_curve hs_pow hγ hg0 hg1 hg2 hg3
  have hreg : deriv γ t ≠ 0 := (frenetCurvature_pos_iff.mp hκ).1
  have hcomp : deriv γ' t = fderiv ℝ (EuclideanGeometry.inversion p₀ ρ) (γ t) (deriv γ t) := by
    have hf := EuclideanGeometry.hasFDerivAt_inversion (c := p₀) (R := ρ) hp₀_curve.symm
    have hderiv := (hf.comp_hasDerivAt t (hγ.differentiableAt (by norm_num)).hasDerivAt).deriv
    rw [hderiv, EuclideanGeometry.fderiv_inversion]
  have hnorm_sq' : ‖deriv γ' t‖ ^ 2 = (ρ / dist (γ t) p₀) ^ 4 * ‖deriv γ t‖ ^ 2 := by
    rw [hcomp, ← real_inner_self_eq_norm_sq, EuclideanGeometry.inner_fderiv_inversion,
      real_inner_self_eq_norm_sq]
  have hnorm_sq_ne : ‖deriv γ' t‖ ^ 2 ≠ 0 := by
    rw [hnorm_sq']
    exact mul_ne_zero (pow_ne_zero 4 (div_ne_zero hρ (dist_ne_zero.mpr hp₀_curve.symm)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg))
  have hreg' : deriv γ' t ≠ 0 := fun h0 ↦ hnorm_sq_ne (by simp [h0])
  rw [(sq_dist_sub_sq_deriv_eventuallyEq s'.center s'.radius
    (hγ_inv.of_le (by norm_num))).self_of_nhds, mul_eq_zero] at hg'1
  have h1' : ⟪deriv γ' t, γ' t - s'.center⟫ = 0 := hg'1.resolve_left two_ne_zero
  rw [sq_dist_sub_sq_deriv2_eq s'.center s'.radius (hγ_inv.of_le (by norm_num)),
    mul_eq_zero] at hg'2
  have h2' : ⟪deriv (deriv γ') t, γ' t - s'.center⟫ + ‖deriv γ' t‖ ^ 2 = 0 :=
    hg'2.resolve_left two_ne_zero
  have hacc' : curveNormalAccel γ' t ≠ 0 := by
    intro h0
    have hinn : ⟪curveNormalAccel γ' t, γ' t - s'.center⟫ = -‖deriv γ' t‖ ^ 2 := by
      rw [curveNormalAccel_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h1',
        mul_zero, mul_zero, sub_zero]
      linarith [h2']
    rw [h0, inner_zero_left] at hinn
    exact hnorm_sq_ne (by linarith)
  exact frenetCurvature_pos_iff.mpr ⟨hreg', hacc'⟩

private lemma thirdOrderContact_sub_inner {γ : ℝ → ℝ³} {g : ℝ → ℝ} {t : ℝ} {v : ℝ³}
    (hγ : ContDiffAt ℝ 3 γ t) (hg : ContDiffAt ℝ 3 g t)
    (hg0 : g t = 0) (hg1 : deriv g t = 0)
    (hg2 : deriv (deriv g) t = 0) (hg3 : deriv (deriv (deriv g)) t = 0)
    (hv1 : ⟪deriv γ t, v⟫ = 0) (hv2 : ⟪deriv (deriv γ) t, v⟫ = 0)
    (hv3 : ⟪deriv (deriv (deriv γ)) t, v⟫ = 0) :
    let h : ℝ → ℝ := fun r ↦ g r - ⟪γ r - γ t, v⟫
    h t = 0 ∧ deriv h t = 0 ∧ deriv (deriv h) t = 0 ∧ deriv (deriv (deriv h)) t = 0 := by
  let f : ℝ → ℝ := fun r ↦ ⟪γ r - γ t, v⟫
  have hf_cd : ContDiffAt ℝ 3 f t := (hγ.sub contDiffAt_const).inner ℝ contDiffAt_const
  have hfd1 : deriv f =ᶠ[nhds t] fun r ↦ ⟪deriv γ r, v⟫ := by
    filter_upwards [hγ.eventually (by simp)] with r hr
    have hd := (hr.differentiableAt (by norm_num)).hasDerivAt
    exact (((hd.sub_const (γ t)).inner ℝ (hasDerivAt_const r v)).congr_deriv (by simp)).deriv
  have hfd2 : deriv (deriv f) =ᶠ[nhds t] fun r ↦ ⟪deriv (deriv γ) r, v⟫ := by
    refine hfd1.deriv.trans ?_
    have hd1 := hγ.derivWithin (m := 2) (by norm_num)
    filter_upwards [hd1.eventually (by simp)] with r hr
    have hd := (hr.differentiableAt (by norm_num)).hasDerivAt
    exact ((hd.inner ℝ (hasDerivAt_const r v)).congr_deriv (by simp)).deriv
  have hfd3_t : deriv (deriv (deriv f)) t = 0 := by
    have hd1 := hγ.derivWithin (m := 2) (by norm_num)
    have hd2 := hd1.derivWithin (m := 1) (by norm_num)
    have hhas : HasDerivAt (fun r ↦ ⟪deriv (deriv γ) r, v⟫) 0 t :=
      ((hd2.differentiableAt one_ne_zero).hasDerivAt.inner ℝ
        (hasDerivAt_const t v)).congr_deriv (by simp [hv3])
    exact hfd2.deriv_eq.trans hhas.deriv
  have hd1 : deriv (fun r ↦ g r - f r) =ᶠ[nhds t] fun r ↦ deriv g r - deriv f r := by
    filter_upwards [hg.eventually (by simp), hf_cd.eventually (by simp)] with r hgr hfr
    exact ((hgr.differentiableAt (by norm_num)).hasDerivAt.sub
      (hfr.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun r ↦ g r - f r)) =ᶠ[nhds t]
      fun r ↦ deriv (deriv g) r - deriv (deriv f) r := by
    refine hd1.deriv.trans ?_
    have hg1' := hg.derivWithin (m := 2) (by norm_num)
    have hf1' := hf_cd.derivWithin (m := 2) (by norm_num)
    filter_upwards [hg1'.eventually (by simp), hf1'.eventually (by simp)] with r hgr hfr
    exact ((hgr.differentiableAt (by norm_num)).hasDerivAt.sub
      (hfr.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd3_t : deriv (deriv (deriv (fun r ↦ g r - f r))) t = 0 := by
    have hg2' := (hg.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    have hf2' := (hf_cd.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    have hhas : HasDerivAt (fun r ↦ deriv (deriv g) r - deriv (deriv f) r) 0 t :=
      ((hg2'.differentiableAt one_ne_zero).hasDerivAt.sub
        (hf2'.differentiableAt one_ne_zero).hasDerivAt).congr_deriv (by simp [hg3, hfd3_t])
    exact hd2.deriv_eq.trans hhas.deriv
  refine ⟨by simp [hg0], ?_, ?_, hd3_t⟩
  · rw [hd1.self_of_nhds]; dsimp only; rw [hfd1.self_of_nhds]; dsimp only; rw [hg1, hv1, sub_zero]
  · rw [hd2.self_of_nhds]; dsimp only; rw [hfd2.self_of_nhds]; dsimp only; rw [hg2, hv2, sub_zero]

/-- Sphere inversion away from the osculating sphere preserves nonvanishing of Frenet torsion:
if $\rho \neq 0$, $p_0 \notin S_\gamma(t)$, $\gamma$ is $C^3$ at $t$, $\kappa_\gamma(t) > 0$, and
$\tau_\gamma(t) \neq 0$, then $\tau_{I \circ \gamma}(t) \neq 0$. -/
theorem frenetTorsion_inversion_ne_zero {γ : ℝ → ℝ³} {t : ℝ} {p₀ : ℝ³} {ρ : ℝ}
    (hρ : ρ ≠ 0) (hp₀_sphere : p₀ ∉ osculatingSphere γ t)
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    frenetTorsion (EuclideanGeometry.inversion p₀ ρ ∘ γ) t ≠ 0 := by
  intro hτ_zero
  let s := osculatingSphere γ t
  let s' := s.inversionImage p₀ ρ
  let γ' := EuclideanGeometry.inversion p₀ ρ ∘ γ
  have hp₀_curve : p₀ ≠ γ t := fun h ↦ hp₀_sphere (h ▸ mem_osculatingSphere γ t)
  have hs_pow : s.power p₀ ≠ 0 := fun hp ↦
    hp₀_sphere ((s.power_eq_zero_iff_mem_sphere (osculatingSphereRadius_nonneg γ t)).mp hp)
  obtain ⟨hg0, hg1, hg2, hg3⟩ := osculatingSphere_thirdOrderContact hγ hκ hτ
  obtain ⟨hγ_inv, hg'0, hg'1, hg'2, hg'3⟩ :=
    thirdOrderContact_inversion (ρ := ρ) hp₀_curve hs_pow hγ hg0 hg1 hg2 hg3
  have hκ_inv : 0 < frenetCurvature γ' t := frenetCurvature_inversion_pos hρ hp₀_sphere hγ hκ hτ
  obtain ⟨hreg', hacc'⟩ := frenetCurvature_pos_iff.mp hκ_inv
  have hf' := isRightHandedFrame3_frenetFrame hreg' hacc'
  let B' := curveBinormal γ' t
  have h1B : ⟪deriv γ' t, B'⟫ = 0 := by
    have hd1 : deriv γ' t = ‖deriv γ' t‖ • curveTangent γ' t := by
      rw [curveTangent_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hreg'), one_smul]
    rw [hd1, real_inner_smul_left, hf'.inner_t_b, mul_zero]
  have h2B : ⟪deriv (deriv γ') t, B'⟫ = 0 := by
    rw [deriv_deriv_frenet_eq (hγ_inv.of_le (by norm_num)) hreg', inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hf'.inner_t_b, hf'.inner_n_b, mul_zero,
      mul_zero, add_zero]
  have h3B : ⟪deriv (deriv (deriv γ')) t, B'⟫ = 0 := by
    rw [deriv3_frenet_eq hγ_inv hκ_inv, hτ_zero, mul_zero, zero_smul, add_zero, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hf'.inner_t_b, hf'.inner_n_b, mul_zero,
      mul_zero, add_zero]
  have hs'_pow : s'.power p₀ ≠ 0 := by
    dsimp only [s']; rw [EuclideanGeometry.Sphere.power_inversionImage_center]
    exact div_ne_zero (pow_ne_zero 4 hρ) hs_pow
  let μ : ℝ := if s'.power p₀ - 2 * ⟪p₀ - γ' t, B'⟫ = 0 then 2 else 1
  have hμ_ne : μ ≠ 0 := by dsimp [μ]; split_ifs <;> norm_num
  have hs''_pow_val : s'.power p₀ - 2 * μ * ⟪p₀ - γ' t, B'⟫ ≠ 0 := by
    by_cases h0 : s'.power p₀ - 2 * ⟪p₀ - γ' t, B'⟫ = 0
    · simp only [μ, h0, ↓reduceIte]; intro h1; apply hs'_pow; linarith
    · simp [μ, h0]
  let c'' : ℝ³ := s'.center + μ • B'
  let R'' : ℝ := ‖γ' t - c''‖
  let s'' : EuclideanGeometry.Sphere ℝ³ := ⟨c'', R''⟩
  have hsq_id : ∀ x : ℝ³, dist x c'' ^ 2 - R'' ^ 2 =
      (dist x s'.center ^ 2 - s'.radius ^ 2) - ⟪x - γ' t, (2 * μ) • B'⟫ := by
    intro x
    have hnorm_t : ‖γ' t - s'.center‖ ^ 2 = s'.radius ^ 2 := by
      have ht0 : dist (γ' t) s'.center ^ 2 - s'.radius ^ 2 = 0 := hg'0
      rw [← dist_eq_norm]; linarith
    have hdx : ‖(x - s'.center) - μ • B'‖ ^ 2 =
        dist x s'.center ^ 2 - 2 * μ * ⟪x - s'.center, B'⟫ + μ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hf'.norm_b, mul_one, ← dist_eq_norm,
        real_inner_smul_right, sq_abs]
      ring
    have hdt : R'' ^ 2 = s'.radius ^ 2 - 2 * μ * ⟪γ' t - s'.center, B'⟫ + μ ^ 2 := by
      rw [show R'' = ‖(γ' t - s'.center) - μ • B'‖ by dsimp [R'', c'']; abel_nf,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hf'.norm_b, mul_one, hnorm_t,
        real_inner_smul_right, sq_abs]
      ring
    rw [dist_eq_norm, show x - c'' = (x - s'.center) - μ • B' by dsimp [c'']; abel, hdx, hdt,
      real_inner_smul_right, show x - γ' t = (x - s'.center) - (γ' t - s'.center) by abel]
    simp only [inner_sub_left]; ring
  have hs''_pow : s''.power p₀ ≠ 0 := by
    rw [EuclideanGeometry.Sphere.power]; dsimp only [s'']; rw [hsq_id p₀, real_inner_smul_right]
    change s'.power p₀ - 2 * μ * ⟪p₀ - γ' t, B'⟫ ≠ 0
    exact hs''_pow_val
  have hg'_cd : ContDiffAt ℝ 3 (fun r ↦ dist (γ' r) s'.center ^ 2 - s'.radius ^ 2) t := by
    have heq : (fun r ↦ dist (γ' r) s'.center ^ 2 - s'.radius ^ 2) =
        fun r ↦ ⟪γ' r - s'.center, γ' r - s'.center⟫ - s'.radius ^ 2 :=
      funext fun r ↦ by rw [dist_eq_norm, real_inner_self_eq_norm_sq]
    rw [heq]
    have hsub : ContDiffAt ℝ 3 (fun r ↦ γ' r - s'.center) t := hγ_inv.sub contDiffAt_const
    exact (hsub.inner ℝ hsub).sub contDiffAt_const
  obtain ⟨hg''0, hg''1, hg''2, hg''3⟩ :=
    thirdOrderContact_sub_inner hγ_inv hg'_cd hg'0 hg'1 hg'2 hg'3
      (v := (2 * μ) • B') (by rw [real_inner_smul_right, h1B, mul_zero])
    (by rw [real_inner_smul_right, h2B, mul_zero]) (by rw [real_inner_smul_right, h3B, mul_zero])
  have hcongr_g'' : (fun r ↦ dist (γ' r) c'' ^ 2 - R'' ^ 2) =
      fun r ↦ (dist (γ' r) s'.center ^ 2 - s'.radius ^ 2) - ⟪γ' r - γ' t, (2 * μ) • B'⟫ :=
    funext fun r ↦ hsq_id (γ' r)
  rw [← hcongr_g''] at hg''0 hg''1 hg''2 hg''3
  have hp₀_curve' : p₀ ≠ γ' t := by
    intro hp; exact hp₀_curve ((EuclideanGeometry.inversion_eq_center hρ).mp hp.symm).symm
  obtain ⟨_, hs2_0, hs2_1, hs2_2, hs2_3⟩ :=
    thirdOrderContact_inversion (ρ := ρ) hp₀_curve' hs''_pow hγ_inv hg''0 hg''1 hg''2 hg''3
  have hinv_inv : EuclideanGeometry.inversion p₀ ρ ∘ γ' = γ :=
    funext fun r ↦ EuclideanGeometry.inversion_inversion p₀ hρ (γ r)
  rw [hinv_inv] at hs2_0 hs2_1 hs2_2 hs2_3
  have hs2_nonneg : 0 ≤ (s''.inversionImage p₀ ρ).radius := by
    have hR'' : 0 ≤ s''.radius := norm_nonneg _
    rw [EuclideanGeometry.Sphere.inversionImage_radius]; positivity
  have hs2_eq : s''.inversionImage p₀ ρ = s :=
    osculatingSphere_eq_of_thirdOrderContact hs2_nonneg hγ hκ hτ hs2_0 hs2_1 hs2_2 hs2_3
  have hs''_eq : s'' = s' := by
    calc s'' = (s''.inversionImage p₀ ρ).inversionImage p₀ ρ :=
          (EuclideanGeometry.Sphere.inversionImage_inversionImage s'' p₀ hρ hs''_pow).symm
      _ = s' := by rw [hs2_eq]
  have hc_eq : s'.center + μ • B' = s'.center := congrArg EuclideanGeometry.Sphere.center hs''_eq
  have hμB : μ • B' = 0 := by rwa [add_eq_left] at hc_eq
  have hnorm0 : ‖μ • B'‖ = 0 := by rw [hμB, norm_zero]
  rw [norm_smul, Real.norm_eq_abs, hf'.norm_b, mul_one, abs_eq_zero] at hnorm0
  exact hμ_ne hnorm0

/-- **Inversion equivariance of the osculating sphere**: for an inversion
$I = \mathrm{inversion}(p_0, \rho)$ with $\rho \neq 0$ and
$p_0 \notin \mathrm{osculatingSphere}(\gamma, t)$, if $\gamma$ is $C^3$ at $t$ with
$\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$, then
`osculatingSphere (EuclideanGeometry.inversion p₀ ρ ∘ γ) t =
  (osculatingSphere γ t).inversionImage p₀ ρ`. -/
theorem osculatingSphere_inversion {γ : ℝ → ℝ³} {t : ℝ} {p₀ : ℝ³} {ρ : ℝ}
    (hρ : ρ ≠ 0) (hp₀_sphere : p₀ ∉ osculatingSphere γ t)
    (hγ : ContDiffAt ℝ 3 γ t) (hκ : 0 < frenetCurvature γ t) (hτ : frenetTorsion γ t ≠ 0) :
    osculatingSphere (EuclideanGeometry.inversion p₀ ρ ∘ γ) t =
      (osculatingSphere γ t).inversionImage p₀ ρ := by
  let s := osculatingSphere γ t
  let s' := s.inversionImage p₀ ρ
  have hp₀_curve : p₀ ≠ γ t := fun h ↦ hp₀_sphere (h ▸ mem_osculatingSphere γ t)
  have hs_nonneg : 0 ≤ s.radius := osculatingSphereRadius_nonneg γ t
  have hs_pow : s.power p₀ ≠ 0 := fun hp ↦
    hp₀_sphere ((s.power_eq_zero_iff_mem_sphere hs_nonneg).mp hp)
  have hs'_nonneg : 0 ≤ s'.radius := by
    dsimp only [s']; rw [EuclideanGeometry.Sphere.inversionImage_radius]; positivity
  obtain ⟨hg0, hg1, hg2, hg3⟩ := osculatingSphere_thirdOrderContact hγ hκ hτ
  obtain ⟨hγ_inv, hg'0, hg'1, hg'2, hg'3⟩ :=
    thirdOrderContact_inversion (ρ := ρ) hp₀_curve hs_pow hγ hg0 hg1 hg2 hg3
  have hκ_inv : 0 < frenetCurvature (EuclideanGeometry.inversion p₀ ρ ∘ γ) t :=
    frenetCurvature_inversion_pos hρ hp₀_sphere hγ hκ hτ
  have hτ_inv : frenetTorsion (EuclideanGeometry.inversion p₀ ρ ∘ γ) t ≠ 0 :=
    frenetTorsion_inversion_ne_zero hρ hp₀_sphere hγ hκ hτ
  exact (osculatingSphere_eq_of_thirdOrderContact hs'_nonneg hγ_inv hκ_inv hτ_inv
    hg'0 hg'1 hg'2 hg'3).symm

end OsculatingSphere

section Witnesses

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ toLp 2 ![f₀ s, f₁ s, f₂ s]) (toLp 2 ![d₀, d₁, d₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![d₀, d₁, d₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![d₀, d₁, d₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private lemma deriv_circularHelix_at (r h t : ℝ) :
    deriv (circularHelix r h) t = toLp 2 ![-r * Real.sin t, r * Real.cos t, h] := by
  rw [funext (circularHelix_def r h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (((Real.hasDerivAt_sin t).const_mul r).congr_deriv (by ring))
    (((hasDerivAt_id' t).const_mul h).congr_deriv (by ring))).deriv

private lemma deriv2_circularHelix_at (r h t : ℝ) :
    deriv (deriv (circularHelix r h)) t = toLp 2 ![-r * Real.cos t, -r * Real.sin t, 0] := by
  rw [funext (deriv_circularHelix_at r h)]
  exact (hasDerivAt_vec3 (((Real.hasDerivAt_sin t).const_mul (-r)).congr_deriv (by ring))
    (((Real.hasDerivAt_cos t).const_mul r).congr_deriv (by ring))
    (hasDerivAt_const t h)).deriv

/-- For $r > 0$, the osculating circle radius of the circular helix `circularHelix r h` is the
constant $(r^2 + h^2) / r$. -/
@[simp, grind =]
theorem osculatingCircleRadius_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    osculatingCircleRadius (circularHelix r h) t = (r ^ 2 + h ^ 2) / r := by
  rw [osculatingCircleRadius_def, frenetCurvature_circularHelix hr, inv_div]

/-- For $r > 0$, the osculating circle center of `circularHelix r h` at $t$ is
$(-(h^2 / r) \cos t, -(h^2 / r) \sin t, h t)$. -/
theorem osculatingCircleCenter_circularHelix {r : ℝ} (hr : 0 < r) (h t : ℝ) :
    osculatingCircleCenter (circularHelix r h) t =
      toLp 2 ![-(h ^ 2 / r) * Real.cos t, -(h ^ 2 / r) * Real.sin t, h * t] := by
  have hinner : ⟪deriv (deriv (circularHelix r h)) t, deriv (circularHelix r h) t⟫ = 0 := by
    rw [deriv_circularHelix_at, deriv2_circularHelix_at, EuclideanSpace.inner_eq_star_dotProduct]
    simp; ring
  have hna : curveNormalAccel (circularHelix r h) t =
      toLp 2 ![-r * Real.cos t, -r * Real.sin t, 0] := by
    rw [curveNormalAccel_def, hinner, zero_smul, smul_zero, sub_zero, deriv2_circularHelix_at]
  have hnna : ‖curveNormalAccel (circularHelix r h) t‖ = r := by
    refine (sq_eq_sq₀ (norm_nonneg _) hr.le).mp ?_
    rw [hna, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  have hN : principalNormal (circularHelix r h) t = toLp 2 ![-Real.cos t, -Real.sin t, 0] := by
    rw [principalNormal_def, hnna, hna]; ext i; fin_cases i <;> simp [hr.ne']
  rw [osculatingCircleCenter_def, frenetCurvature_circularHelix hr, inv_div, hN]
  ext i; fin_cases i <;> simp <;> field_simp [hr.ne'] <;> ring

/-- For $r > 0$ and $h \neq 0$, the osculating sphere center of the circular helix
`circularHelix r h` coincides with its osculating circle center. -/
theorem osculatingSphereCenter_circularHelix {r : ℝ} (hr : 0 < r) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    osculatingSphereCenter (circularHelix r h) t =
      osculatingCircleCenter (circularHelix r h) t := by
  have hκ : 0 < frenetCurvature (circularHelix r h) t := by
    rw [frenetCurvature_circularHelix hr]; exact div_pos hr (by positivity)
  have hτ : frenetTorsion (circularHelix r h) t ≠ 0 := by
    rw [frenetTorsion_circularHelix hr]; exact div_ne_zero hh (by positivity)
  refine (osculatingSphereCenter_eq_osculatingCircleCenter_iff hκ hτ).mpr ?_
  rw [funext (frenetCurvature_circularHelix hr h), curveArcDeriv_const]

/-- For $r > 0$ and $h \neq 0$, the osculating sphere radius of the circular helix
`circularHelix r h` is the constant $(r^2 + h^2) / r$. -/
@[simp, grind =]
theorem osculatingSphereRadius_circularHelix {r : ℝ} (hr : 0 < r) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    osculatingSphereRadius (circularHelix r h) t = (r ^ 2 + h ^ 2) / r := by
  rw [osculatingSphereRadius_def, osculatingSphereCenter_circularHelix hr hh t,
    osculatingCircleCenter_circularHelix hr h t]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, circularHelix_apply_zero, circularHelix_apply_one,
    circularHelix_apply_two, neg_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs]
  have heq : (-(h ^ 2 / r * Real.cos t) - r * Real.cos t) ^ 2 +
      (-(h ^ 2 / r * Real.sin t) - r * Real.sin t) ^ 2 =
      ((r ^ 2 + h ^ 2) / r) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
    field_simp [hr.ne']; ring
  rw [heq, Real.sin_sq_add_cos_sq, mul_one]

/-- For $r > 0$ and $h \neq 0$, the osculating sphere of `circularHelix r h` at $t$ has center
`osculatingCircleCenter (circularHelix r h) t` and radius $(r^2 + h^2) / r$. -/
theorem osculatingSphere_circularHelix {r : ℝ} (hr : 0 < r) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    osculatingSphere (circularHelix r h) t =
      ⟨osculatingCircleCenter (circularHelix r h) t, (r ^ 2 + h ^ 2) / r⟩ := by
  ext1
  · exact osculatingSphereCenter_circularHelix hr hh t
  · exact osculatingSphereRadius_circularHelix hr hh t

private lemma deriv_twistedCubicCurve_at (t : ℝ) :
    deriv twistedCubicCurve t = toLp 2 ![1, t, t ^ 2] := by
  rw [funext twistedCubicCurve_def]
  exact (hasDerivAt_vec3 (hasDerivAt_id' t)
    (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
    (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring))).deriv

private lemma deriv2_twistedCubicCurve_at (t : ℝ) :
    deriv (deriv twistedCubicCurve) t = toLp 2 ![0, 1, 2 * t] := by
  rw [funext deriv_twistedCubicCurve_at]
  exact (hasDerivAt_vec3 (hasDerivAt_const t (1 : ℝ)) (hasDerivAt_id' t)
    ((hasDerivAt_pow 2 t).congr_deriv (by ring))).deriv

private lemma deriv3_twistedCubicCurve_at (t : ℝ) :
    deriv (deriv (deriv twistedCubicCurve)) t = toLp 2 ![0, 0, 2] := by
  rw [funext deriv2_twistedCubicCurve_at]
  exact (hasDerivAt_vec3 (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_const t (1 : ℝ))
    (((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring))).deriv

private lemma frenetCurvature_sq_twistedCubicCurve (t : ℝ) :
    frenetCurvature twistedCubicCurve t ^ 2 =
      (1 + 4 * t ^ 2 + t ^ 4) / (1 + t ^ 2 + t ^ 4) ^ 3 := by
  have hnv : ‖deriv twistedCubicCurve t‖ ^ 2 = 1 + t ^ 2 + t ^ 4 := by
    rw [deriv_twistedCubicCurve_at, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; ring
  have hcross : toLp 2 (ofLp (deriv twistedCubicCurve t) ⨯₃
      ofLp (deriv (deriv twistedCubicCurve) t)) = toLp 2 ![t ^ 2, -2 * t, 1] := by
    rw [deriv_twistedCubicCurve_at, deriv2_twistedCubicCurve_at]; ext i
    fin_cases i <;>
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ofLp_toLp, cross_apply,
        Matrix.cons_val]; ring
  have hnw : ‖toLp 2 (ofLp (deriv twistedCubicCurve t) ⨯₃
      ofLp (deriv (deriv twistedCubicCurve) t))‖ ^ 2 = 1 + 4 * t ^ 2 + t ^ 4 := by
    rw [hcross, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]; ring
  rw [frenetCurvature_eq_norm_crossProduct_div, div_pow, hnw, ← pow_mul, mul_comm 3 2, pow_mul, hnv]

private lemma frenetTorsion_twistedCubicCurve_one_ne_zero :
    frenetTorsion twistedCubicCurve 1 ≠ 0 := by
  obtain ⟨hreg, hacc⟩ := frenetCurvature_pos_iff.mp (frenetCurvature_twistedCubicCurve_pos 1)
  rw [frenetTorsion_eq_inner_crossProduct_div contDiff_twistedCubicCurve.contDiffAt hreg hacc,
    deriv_twistedCubicCurve_at, deriv2_twistedCubicCurve_at, deriv3_twistedCubicCurve_at,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, cross_apply]; norm_num

/-- On the twisted cubic $\eta(t) = (t, t^2 / 2, t^3 / 3)$, the arc-length derivative of the
Frenet curvature is nonzero at $t = 1$. -/
theorem curveArcDeriv_frenetCurvature_twistedCubicCurve_one_ne_zero :
    curveArcDeriv (frenetCurvature twistedCubicCurve) twistedCubicCurve 1 ≠ 0 := by
  have hκ_pos := frenetCurvature_twistedCubicCurve_pos 1
  have hdiff := differentiableAt_frenetCurvature contDiff_twistedCubicCurve.contDiffAt hκ_pos
  have hnum_has : HasDerivAt (fun s : ℝ ↦ 1 + 4 * s ^ 2 + s ^ 4) 12 1 := by
    have h1 := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add
      ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 4)).add (hasDerivAt_pow 4 (1 : ℝ))
    convert h1 using 1; norm_num
  have hden_base : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2 + s ^ 4) 6 1 := by
    have h1 := ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add
      (hasDerivAt_pow 2 (1 : ℝ))).add (hasDerivAt_pow 4 (1 : ℝ))
    convert h1 using 1; norm_num
  have hrat :
      HasDerivAt (fun s : ℝ ↦ (1 + 4 * s ^ 2 + s ^ 4) / (1 + s ^ 2 + s ^ 4) ^ 3) (-8 / 9) 1 := by
    have hden_has : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2 + s ^ 4) ^ 3) 162 1 := by
      have h1 := hden_base.pow 3; convert h1 using 1; norm_num
    have h1 := hnum_has.div hden_has (by norm_num); convert h1 using 1; norm_num
  have hsq_deriv : deriv (fun s ↦ frenetCurvature twistedCubicCurve s ^ 2) 1 =
      2 * frenetCurvature twistedCubicCurve 1 * deriv (frenetCurvature twistedCubicCurve) 1 := by
    have h1 := hdiff.hasDerivAt.pow 2
    change HasDerivAt (fun s ↦ frenetCurvature twistedCubicCurve s ^ 2) _ 1 at h1
    simpa [pow_one, mul_comm] using h1.deriv
  have hκ_deriv_ne : deriv (frenetCurvature twistedCubicCurve) 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, funext frenetCurvature_sq_twistedCubicCurve, hrat.deriv] at hsq_deriv
    norm_num at hsq_deriv
  rw [curveArcDeriv_def, smul_eq_mul, mul_ne_zero_iff]
  exact ⟨inv_ne_zero (norm_ne_zero_iff.mpr (frenetCurvature_pos_iff.mp hκ_pos).1), hκ_deriv_ne⟩

/-- At $t = 1$ on the twisted cubic $\eta(t) = (t, t^2 / 2, t^3 / 3)$, the osculating sphere center
is distinct from the osculating circle center. -/
theorem osculatingSphereCenter_twistedCubicCurve_one_ne_osculatingCircleCenter :
    osculatingSphereCenter twistedCubicCurve 1 ≠
      osculatingCircleCenter twistedCubicCurve 1 := by
  intro heq
  exact curveArcDeriv_frenetCurvature_twistedCubicCurve_one_ne_zero
    ((osculatingSphereCenter_eq_osculatingCircleCenter_iff
      (frenetCurvature_twistedCubicCurve_pos 1)
      frenetTorsion_twistedCubicCurve_one_ne_zero).mp heq)

/-- At $t = 1$ on the twisted cubic $\eta(t) = (t, t^2 / 2, t^3 / 3)$, the osculating circle
radius is strictly smaller than the osculating sphere radius. -/
theorem osculatingCircleRadius_twistedCubicCurve_one_lt_osculatingSphereRadius :
    osculatingCircleRadius twistedCubicCurve 1 <
      osculatingSphereRadius twistedCubicCurve 1 :=
  (osculatingCircleRadius_lt_osculatingSphereRadius_iff
    (frenetCurvature_twistedCubicCurve_pos 1) frenetTorsion_twistedCubicCurve_one_ne_zero).mpr
    curveArcDeriv_frenetCurvature_twistedCubicCurve_one_ne_zero

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 3)`: there exists a $C^3$ space curve and
parameter $t$ with $\kappa_\gamma(t) > 0$ and $\tau_\gamma(t) \neq 0$ whose osculating sphere
center is distinct from its osculating circle center and whose osculating circle radius is strictly
less than its osculating sphere radius. -/
theorem exists_osculatingSphereCenter_ne_osculatingCircleCenter :
    ∃ (γ : ℝ → ℝ³) (t : ℝ),
      ContDiff ℝ 3 γ ∧ 0 < frenetCurvature γ t ∧ frenetTorsion γ t ≠ 0 ∧
        osculatingSphereCenter γ t ≠ osculatingCircleCenter γ t ∧
        osculatingCircleRadius γ t < osculatingSphereRadius γ t :=
  ⟨twistedCubicCurve, 1, contDiff_twistedCubicCurve,
    frenetCurvature_twistedCubicCurve_pos 1, frenetTorsion_twistedCubicCurve_one_ne_zero,
    osculatingSphereCenter_twistedCubicCurve_one_ne_osculatingCircleCenter,
    osculatingCircleRadius_twistedCubicCurve_one_lt_osculatingSphereRadius⟩

end Witnesses

end InnerProductGeometry
