module

public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.Slerp
public import PaperLib.Geometry.Sphere.Triangle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Order.Field

/-!
# Cagnoli's Formula, Spherical Thales Criterion, and Maximum-Area Spherical Triangles

This module develops Cagnoli's half-excess formula, the spherical Thales midpoint criterion, and
the monotonicity and maximization of spherical triangle area (excess) as a function of the included
angle at fixed adjacent side lengths on the unit $2$-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`:

- **Cagnoli's cotangent half-excess formula**: for any nondegenerate spherical triangle $PQR$ on
  $S^2$ with adjacent sides $a = \angle(P, R)$, $b = \angle(R, Q)$, included spherical angle
  $\gamma = \angle_R(P, Q)$, and spherical excess $E$,
  $$\cot(E / 2) = \frac{1 + \tan(a/2)\tan(b/2)\cos\gamma}{\tan(a/2)\tan(b/2)\sin\gamma}.$$
- **Spherical Thales criterion**: on the unit sphere of any real inner product space, the sign of
  $\tan(a/2)\tan(b/2) + \cos\gamma$ is determined by comparing the inner products of $P$ and $R$
  with the geodesic midpoint `Metric.slerp P Q (1 / 2)`.
- **Monotonicity and unique maximization at fixed adjacent sides**: for fixed side lengths
  $a, b \in (0, \pi)$, the spherical excess $E$ is strictly increasing in $\gamma \in (0, \pi)$
  whenever $a + b \ge \pi$. When $a + b < \pi$, $E$ is strictly increasing on
  $(0, \gamma_*]$ and strictly decreasing on $[\gamma_*, \pi)$, attaining its unique global
  maximum $2 \arccos(-\tan(a/2)\tan(b/2)) - \pi$ at the critical angle
  $\gamma_* = \arccos(-\tan(a/2)\tan(b/2))$.

## Main declarations

- `PaperLib.InnerProductGeometry.sphericalTriangleExcess_eq_sphericalExcess`
- `PaperLib.InnerProductGeometry.abs_tripleProd_eq_sin_mul_sin_mul_sin_sphericalAngle`
- `PaperLib.InnerProductGeometry.cot_half_sphericalTriangleExcess_eq`
- `PaperLib.InnerProductGeometry.one_add_inner_sub_inner_eq_mul_tan_add_cos`
- `PaperLib.InnerProductGeometry.inner_slerp_half_gt_iff_cos_sphericalAngle_lt`
- `PaperLib.InnerProductGeometry.angle_add_lt_pi_of_inner_slerp_half_lt`
- `PaperLib.InnerProductGeometry.continuousAt_sphericalTriangleExcess`
- `PaperLib.InnerProductGeometry.sphericalTriangleExcess_lt_of_sphericalAngle_lt_of_cos_ge`
- `PaperLib.InnerProductGeometry.sphericalTriangleExcess_lt_of_sphericalAngle_lt_of_angle_add_ge_pi`
- `PaperLib.InnerProductGeometry.sphericalTriangleExcess_gt_of_sphericalAngle_lt_of_cos_le`
- `PaperLib.InnerProductGeometry.sphericalTriangleExcess_le_max_of_angle_add_lt_pi`
- `PaperLib.InnerProductGeometry.sphericalTriangleExcess_eq_max_iff_of_angle_add_lt_pi`
- `PaperLib.InnerProductGeometry.exists_sphericalTriangle_of_sides_and_angle`
- `PaperLib.InnerProductGeometry.exists_max_sphericalTriangleExcess`

All proofs depend only on standard Lean axioms.
-/

public section

noncomputable section

open scoped RealInnerProductSpace
open Real Set Filter Topology

open InnerProductGeometry

namespace PaperLib.InnerProductGeometry

/-! ### Auxiliary spherical geometry helpers -/

section BasicHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma norm_coe_sphere (x : Metric.sphere (0 : E) 1) : ‖(x : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

private lemma inner_self_sphere (x : Metric.sphere (0 : E) 1) : ⟪(x : E), (x : E)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_sphere, one_pow]

private lemma inner_eq_cos_angle_sphere (x y : Metric.sphere (0 : E) 1) :
    ⟪(x : E), (y : E)⟫ = Real.cos (InnerProductGeometry.angle (x : E) (y : E)) := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (x : E) (y : E)
  rw [norm_coe_sphere, norm_coe_sphere, mul_one, mul_one] at h; exact h.symm

private lemma ne_and_ne_neg_of_li3 {A B C : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    (A ≠ B ∧ A ≠ -B) ∧ (B ≠ C ∧ B ≠ -C) ∧ (C ≠ A ∧ C ≠ -A) := by
  have hpair : ∀ (i j : Fin 3), i ≠ j →
      (![A.1, B.1, C.1] i ≠ ![A.1, B.1, C.1] j) ∧
      (![A.1, B.1, C.1] i ≠ -(![A.1, B.1, C.1] j)) := fun i j hij ↦
    ⟨fun heq ↦ hij (hli.injective heq), fun hneg ↦ by
      have hcomb := Fintype.linearIndependent_iff.mp hli
        (fun k ↦ if k = i then (1 : ℝ) else if k = j then 1 else 0)
      have hsum : ∑ k : Fin 3, (if k = i then (1 : ℝ) else if k = j then 1 else 0) •
          ![A.1, B.1, C.1] k = 0 := by
        rw [Finset.sum_eq_add i j hij (fun k _ hki ↦ by simp [hki.1, hki.2]) (by simp) (by simp)]
        simp [hij.symm, hneg]
      simpa using hcomb hsum i⟩
  have h01 := hpair 0 1 (by decide); have h12 := hpair 1 2 (by decide)
  have h20 := hpair 2 0 (by decide)
  exact ⟨⟨fun h ↦ h01.1 (congrArg Subtype.val h), fun h ↦ h01.2 (congrArg Subtype.val h)⟩,
    ⟨fun h ↦ h12.1 (congrArg Subtype.val h), fun h ↦ h12.2 (congrArg Subtype.val h)⟩,
    ⟨fun h ↦ h20.1 (congrArg Subtype.val h), fun h ↦ h20.2 (congrArg Subtype.val h)⟩⟩

private lemma angle_mem_Ioo_of_ne_of_ne_neg {x y : Metric.sphere (0 : E) 1}
    (hne : x ≠ y) (hneg : x ≠ -y) :
    InnerProductGeometry.angle (x : E) (y : E) ∈ Ioo 0 Real.pi := by
  have hcos : Real.cos (InnerProductGeometry.angle (x : E) (y : E)) = ⟪(x : E), (y : E)⟫ :=
    (inner_eq_cos_angle_sphere x y).symm
  refine ⟨lt_of_le_of_ne (angle_nonneg _ _) fun h0 ↦ ?_,
    lt_of_le_of_ne (angle_le_pi _ _) fun hpi ↦ ?_⟩
  · rw [← h0, Real.cos_zero] at hcos
    exact hne ((Metric.inner_unitSphere_eq_one_iff x y).mp hcos.symm)
  · rw [hpi, Real.cos_pi] at hcos
    exact hneg ((Metric.inner_unitSphere_eq_neg_one_iff x y).mp hcos.symm)

private lemma side_angles_mem_Ioo {P Q R : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    InnerProductGeometry.angle P.1 R.1 ∈ Ioo 0 Real.pi ∧
    InnerProductGeometry.angle R.1 Q.1 ∈ Ioo 0 Real.pi ∧
    InnerProductGeometry.angle P.1 Q.1 ∈ Ioo 0 Real.pi := by
  obtain ⟨⟨hPQ, hPQn⟩, ⟨hQR, hQRn⟩, ⟨hRP, hRPn⟩⟩ := ne_and_ne_neg_of_li3 hli
  exact ⟨angle_mem_Ioo_of_ne_of_ne_neg (Ne.symm hRP) (fun h ↦ hRPn (neg_eq_iff_eq_neg.mp h.symm)),
    angle_mem_Ioo_of_ne_of_ne_neg (Ne.symm hQR) (fun h ↦ hQRn (neg_eq_iff_eq_neg.mp h.symm)),
    angle_mem_Ioo_of_ne_of_ne_neg hPQ hPQn⟩

private lemma law_of_cosines_sphere {P Q R : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    ⟪(P : E), (Q : E)⟫ =
      Real.cos (InnerProductGeometry.angle P.1 R.1) *
        Real.cos (InnerProductGeometry.angle R.1 Q.1) +
      Real.sin (InnerProductGeometry.angle P.1 R.1) *
        Real.sin (InnerProductGeometry.angle R.1 Q.1) *
        Real.cos (sphericalAngle P R Q) := by
  have h3 := (spherical_law_of_cosines P.1 Q.1 R.1 (norm_coe_sphere P) (norm_coe_sphere Q)
    (norm_coe_sphere R) hli (angle Q.1 R.1) (angle P.1 R.1) (angle P.1 Q.1)
    (sphericalAngle Q P R) (sphericalAngle P Q R) (sphericalAngle P R Q) rfl rfl rfl
    (sphericalAngle_def Q P R) (sphericalAngle_def P Q R) (sphericalAngle_def P R Q)).2.2.1
  rw [← inner_eq_cos_angle_sphere P Q, angle_comm Q.1 R.1] at h3; linarith

private lemma half_angle_identities (x : ℝ) :
    1 + Real.cos x = 2 * Real.cos (x / 2) ^ 2 ∧
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 ∧
    Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
  have hc := Real.cos_two_mul (x / 2); have hs := Real.sin_two_mul (x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hc hs
  exact ⟨by linarith [Real.sin_sq_add_cos_sq (x / 2)],
    by linarith [Real.sin_sq_add_cos_sq (x / 2)], hs⟩

private lemma strictAntiOn_cot_Ioo : StrictAntiOn Real.cot (Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    div_lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
      (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  have hsin_diff : 0 < Real.sin (y - x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1, hy.2])
  rw [Real.sin_sub] at hsin_diff; linarith

end BasicHelpers

/-! ### Cagnoli's cotangent half-excess formula and spherical Thales criterion -/

section CagnoliThales

/-- `sphericalTriangleExcess` agrees with `sphericalExcess` on the unit sphere of any real inner
product space. -/
theorem sphericalTriangleExcess_eq_sphericalExcess {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P Q R : Metric.sphere (0 : E) 1) :
    sphericalTriangleExcess P Q R = sphericalExcess P Q R := by
  rw [sphericalTriangleExcess_apply, sphericalExcess_def,
    sphericalAngle_comm Q P R, sphericalAngle_comm R Q P, sphericalAngle_comm P R Q]; ring

/-- The absolute scalar triple product of three linearly independent unit vectors on $S^2$ equals
$\sin a \sin b \sin \gamma$, where $a = \angle(P, R)$, $b = \angle(R, Q)$, and
$\gamma = \angle_R(P, Q)$. -/
theorem abs_tripleProd_eq_sin_mul_sin_mul_sin_sphericalAngle
    {P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    |EuclideanSpace.tripleProd P.1 Q.1 R.1| =
      Real.sin (InnerProductGeometry.angle P.1 R.1) *
      Real.sin (InnerProductGeometry.angle R.1 Q.1) *
      Real.sin (sphericalAngle P R Q) := by
  set a := InnerProductGeometry.angle P.1 R.1
  set b := InnerProductGeometry.angle R.1 Q.1; set γ := sphericalAngle P R Q
  have hsq : |EuclideanSpace.tripleProd P.1 Q.1 R.1| ^ 2 =
      (Real.sin a * Real.sin b * Real.sin γ) ^ 2 := by
    rw [sq_abs, EuclideanSpace.tripleProd_sq_of_norm_one
      (norm_coe_sphere P) (norm_coe_sphere Q) (norm_coe_sphere R),
      show ⟪Q.1, R.1⟫ = Real.cos b by rw [real_inner_comm]; exact inner_eq_cos_angle_sphere R Q,
      show ⟪R.1, P.1⟫ = Real.cos a by rw [real_inner_comm]; exact inner_eq_cos_angle_sphere P R,
      law_of_cosines_sphere hli]
    nlinarith [sq_nonneg (Real.sin a * Real.sin b), Real.sin_sq_add_cos_sq a,
      Real.sin_sq_add_cos_sq b, Real.sin_sq_add_cos_sq γ]
  have h3 : 0 ≤ Real.sin γ := by
    rw [show γ = _ from sphericalAngle_def P R Q]; exact sin_angle_nonneg _ _
  have hrhs : 0 ≤ Real.sin a * Real.sin b * Real.sin γ :=
    mul_nonneg (mul_nonneg (sin_angle_nonneg _ _) (sin_angle_nonneg _ _)) h3
  nlinarith [abs_nonneg (EuclideanSpace.tripleProd P.1 Q.1 R.1), hrhs, hsq]

private lemma sin_sphericalExcess_div_two_eq_abs
    {P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    Real.sin (sphericalExcess P Q R / 2) =
      |EuclideanSpace.tripleProd P.1 Q.1 R.1| /
        (4 * (Real.cos (InnerProductGeometry.angle Q.1 R.1 / 2) *
          Real.cos (InnerProductGeometry.angle R.1 P.1 / 2) *
          Real.cos (InnerProductGeometry.angle P.1 Q.1 / 2))) := by
  rcases lt_or_gt_of_ne (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli) with
    hneg | hpos
  · have h := sin_sphericalExcess_div_two (by
      rw [EuclideanSpace.tripleProd_swap_last]; linarith :
      0 < EuclideanSpace.tripleProd P.1 R.1 Q.1)
    have hex : sphericalExcess P R Q = sphericalExcess P Q R := by
      rw [← sphericalTriangleExcess_eq_sphericalExcess,
        ← sphericalTriangleExcess_eq_sphericalExcess,
        sphericalTriangleExcess_apply, sphericalTriangleExcess_apply,
        sphericalAngle_comm P R Q, sphericalAngle_comm R Q P, sphericalAngle_comm Q P R]; ring
    rw [hex, EuclideanSpace.tripleProd_swap_last, angle_comm R.1 Q.1, angle_comm Q.1 P.1,
      angle_comm P.1 R.1] at h
    rw [h, abs_of_neg hneg]; congr 1; ring
  · rw [sin_sphericalExcess_div_two hpos, abs_of_pos hpos]

/-- **Cagnoli's cotangent half-excess formula** for a nondegenerate spherical triangle $PQR$ on
$S^2$:
$$\cot\left(\frac{E}{2}\right) =
  \frac{1 + \tan(a/2)\tan(b/2)\cos\gamma}{\tan(a/2)\tan(b/2)\sin\gamma},$$
where $a = \angle(P, R)$, $b = \angle(R, Q)$, $\gamma = \angle_R(P, Q)$, and $E$ is the spherical
triangle excess. -/
theorem cot_half_sphericalTriangleExcess_eq
    {P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    Real.cot (sphericalTriangleExcess P Q R / 2) =
      (1 + Real.tan (InnerProductGeometry.angle P.1 R.1 / 2) *
           Real.tan (InnerProductGeometry.angle R.1 Q.1 / 2) *
           Real.cos (sphericalAngle P R Q)) /
      (Real.tan (InnerProductGeometry.angle P.1 R.1 / 2) *
       Real.tan (InnerProductGeometry.angle R.1 Q.1 / 2) *
       Real.sin (sphericalAngle P R Q)) := by
  rw [sphericalTriangleExcess_eq_sphericalExcess, Real.cot_eq_cos_div_sin,
    cos_sphericalExcess_div_two hli, sin_sphericalExcess_div_two_eq_abs hli]
  obtain ⟨ha, hb, hc⟩ := side_angles_mem_Ioo hli
  set a := InnerProductGeometry.angle P.1 R.1
  set b := InnerProductGeometry.angle R.1 Q.1; set γ := sphericalAngle P R Q
  have hca2 : 0 < Real.cos (a / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩
  have hcb2 : 0 < Real.cos (b / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩
  have hcc2 : 0 < Real.cos (InnerProductGeometry.angle P.1 Q.1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2]⟩
  have h4g : 4 * (Real.cos (InnerProductGeometry.angle Q.1 R.1 / 2) *
      Real.cos (InnerProductGeometry.angle R.1 P.1 / 2) *
      Real.cos (InnerProductGeometry.angle P.1 Q.1 / 2)) ≠ 0 := by
    rw [angle_comm Q.1 R.1, angle_comm R.1 P.1]; positivity
  rw [div_div_div_cancel_right₀ h4g, abs_tripleProd_eq_sin_mul_sin_mul_sin_sphericalAngle hli,
    show ⟪Q.1, R.1⟫ = Real.cos b by rw [real_inner_comm]; exact inner_eq_cos_angle_sphere R Q,
    show ⟪R.1, P.1⟫ = Real.cos a by rw [real_inner_comm]; exact inner_eq_cos_angle_sphere P R,
    law_of_cosines_sphere hli]
  change (1 + Real.cos b + Real.cos a +
      (Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos γ)) /
      (Real.sin a * Real.sin b * Real.sin γ) =
    (1 + Real.tan (a / 2) * Real.tan (b / 2) * Real.cos γ) /
      (Real.tan (a / 2) * Real.tan (b / 2) * Real.sin γ)
  have hnum : 1 + Real.cos b + Real.cos a +
      (Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos γ) =
      (1 + Real.cos a) * (1 + Real.cos b) + Real.sin a * Real.sin b * Real.cos γ := by ring
  obtain ⟨h1ca, _, hsa⟩ := half_angle_identities a
  obtain ⟨h1cb, _, hsb⟩ := half_angle_identities b
  have hδ_pos : 0 < Real.sin a * Real.sin b * Real.sin γ := by
    rw [← abs_tripleProd_eq_sin_mul_sin_mul_sin_sphericalAngle hli]
    exact abs_pos.mpr (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli)
  have hsin_ab : 0 < Real.sin a * Real.sin b :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  have hsin_γ_pos : 0 < Real.sin γ := by nlinarith
  have hsa2 : 0 < Real.sin (a / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos])
  have hsb2 : 0 < Real.sin (b / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2, Real.pi_pos])
  rw [hnum, h1ca, h1cb, hsa, hsb, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp

/-- Algebraic identity expressing $1 + \langle P, Q \rangle - \langle P, R \rangle -
\langle R, Q \rangle$ as $\sin a \sin b (\tan(a/2)\tan(b/2) + \cos \gamma)$ for any three
linearly independent unit vectors $P, Q, R$ in a real inner product space. -/
theorem one_add_inner_sub_inner_eq_mul_tan_add_cos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q R : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    1 + ⟪(P : E), (Q : E)⟫ - ⟪(P : E), (R : E)⟫ - ⟪(R : E), (Q : E)⟫ =
      Real.sin (InnerProductGeometry.angle P.1 R.1) *
      Real.sin (InnerProductGeometry.angle R.1 Q.1) *
      (Real.tan (InnerProductGeometry.angle P.1 R.1 / 2) *
       Real.tan (InnerProductGeometry.angle R.1 Q.1 / 2) +
       Real.cos (sphericalAngle P R Q)) := by
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli
  set a := InnerProductGeometry.angle P.1 R.1
  set b := InnerProductGeometry.angle R.1 Q.1; set γ := sphericalAngle P R Q
  have hca2 : 0 < Real.cos (a / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩
  have hcb2 : 0 < Real.cos (b / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩
  rw [law_of_cosines_sphere hli, inner_eq_cos_angle_sphere P R, inner_eq_cos_angle_sphere R Q]
  obtain ⟨_, h1ca, hsa⟩ := half_angle_identities a
  obtain ⟨_, h1cb, hsb⟩ := half_angle_identities b
  have hstep : 1 + (Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos γ) -
      Real.cos a - Real.cos b =
      (1 - Real.cos a) * (1 - Real.cos b) + Real.sin a * Real.sin b * Real.cos γ := by ring
  rw [hstep, h1ca, h1cb, hsa, hsb, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp

/-- **Spherical Thales characterization**: for three linearly independent unit vectors $P, Q, R$,
the geodesic midpoint $M = \mathrm{slerp}(P, Q, 1/2)$ lies strictly closer to $R$ than to $P$ if
and only if $\cos \angle_R(P, Q) < -\tan(\angle(P, R)/2)\tan(\angle(R, Q)/2)$. -/
theorem inner_slerp_half_gt_iff_cos_sphericalAngle_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q R : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    ⟪(Metric.slerp P Q (1 / 2) : E), (P : E)⟫ <
      ⟪(Metric.slerp P Q (1 / 2) : E), (R : E)⟫ ↔
      Real.cos (sphericalAngle P R Q) <
        -(Real.tan (InnerProductGeometry.angle P.1 R.1 / 2) *
          Real.tan (InnerProductGeometry.angle R.1 Q.1 / 2)) := by
  have hne : P ≠ -Q := (ne_and_ne_neg_of_li3 hli).1.2
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli
  have hnorm_pos : 0 < ‖(P : E) + (Q : E)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hne (Subtype.ext (eq_neg_of_add_eq_zero_left h0))
  rw [Metric.coe_slerp_half_eq_inv_norm_smul hne, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, mul_lt_mul_iff_right₀ (inv_pos.mpr hnorm_pos),
    inner_add_left, inner_add_left, inner_self_sphere P, real_inner_comm P.1 Q.1,
    real_inner_comm R.1 Q.1]
  have hdiff := one_add_inner_sub_inner_eq_mul_tan_add_cos hli
  have hsin_pos : 0 < Real.sin (InnerProductGeometry.angle P.1 R.1) *
      Real.sin (InnerProductGeometry.angle R.1 Q.1) :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  constructor <;> intro hlt <;> nlinarith [hdiff, hsin_pos]

/-- Whenever the geodesic midpoint $M = \mathrm{slerp}(P, Q, 1/2)$ lies strictly closer to $R$
than to $P$, the sum of adjacent side lengths satisfies $\angle(P, R) + \angle(R, Q) < \pi$. -/
theorem angle_add_lt_pi_of_inner_slerp_half_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P Q R : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1])
    (hgt : ⟪(Metric.slerp P Q (1 / 2) : E), (P : E)⟫ <
      ⟪(Metric.slerp P Q (1 / 2) : E), (R : E)⟫) :
    InnerProductGeometry.angle P.1 R.1 + InnerProductGeometry.angle R.1 Q.1 < Real.pi := by
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli
  have hcos_lt := (inner_slerp_half_gt_iff_cos_sphericalAngle_lt hli).mp hgt
  have htb_pos : 0 < Real.tan (InnerProductGeometry.angle R.1 Q.1 / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2])
  have hta_lt : Real.tan (InnerProductGeometry.angle P.1 R.1 / 2) <
      Real.tan (Real.pi / 2 - InnerProductGeometry.angle R.1 Q.1 / 2) := by
    rw [Real.tan_pi_div_two_sub, ← one_div, lt_div_iff₀ htb_pos]
    linarith [Real.neg_one_le_cos (sphericalAngle P R Q)]
  by_contra hge; push Not at hge
  linarith [Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [hb.2, Real.pi_pos], by linarith [hb.1]⟩
    ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩ (by linarith :
      Real.pi / 2 - InnerProductGeometry.angle R.1 Q.1 / 2 ≤
        InnerProductGeometry.angle P.1 R.1 / 2)]

end CagnoliThales

/-! ### Continuity of spherical triangle excess -/

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_proj_pos_of_ne_of_ne_neg {X Y : Metric.sphere (0 : E) 1}
    (hne : X ≠ Y) (hneg : X ≠ -Y) : 0 < ‖(X : E) - ⟪(Y : E), (X : E)⟫ • (Y : E)‖ := by
  have hlt : ⟪(Y : E), (X : E)⟫ < 1 := lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc Y X).2
    (mt (Metric.inner_unitSphere_eq_one_iff Y X).mp (Ne.symm hne))
  have hgt : -1 < ⟪(Y : E), (X : E)⟫ := lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc Y X).1
    (Ne.symm (mt (Metric.inner_unitSphere_eq_neg_one_iff Y X).mp
      fun h ↦ hneg (neg_eq_iff_eq_neg.mp h.symm)))
  have hsq : ‖(X : E) - ⟪(Y : E), (X : E)⟫ • (Y : E)‖ ^ 2 = 1 - ⟪(Y : E), (X : E)⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_coe_sphere X, norm_coe_sphere Y,
      mul_one, sq_abs, inner_smul_right, real_inner_comm (X : E) (Y : E)]; ring
  have hpos : 0 < ‖(X : E) - ⟪(Y : E), (X : E)⟫ • (Y : E)‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg ((X : E) - ⟪(Y : E), (X : E)⟫ • (Y : E))]

private lemma continuousAt_sphericalAngle_comp {X : Type*} [TopologicalSpace X]
    {f g h : X → Metric.sphere (0 : E) 1}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {x₀ : X} (hfg : f x₀ ≠ g x₀) (hfgn : f x₀ ≠ -(g x₀))
    (hhg : h x₀ ≠ g x₀) (hhgn : h x₀ ≠ -(g x₀)) :
    ContinuousAt (fun x ↦ sphericalAngle (f x) (g x) (h x)) x₀ := by
  have hfc : Continuous (fun x ↦ (f x : E)) := continuous_subtype_val.comp hf
  have hgc : Continuous (fun x ↦ (g x : E)) := continuous_subtype_val.comp hg
  have hhc : Continuous (fun x ↦ (h x : E)) := continuous_subtype_val.comp hh
  let u : X → E := fun x ↦ (f x : E) - ⟪(g x : E), (f x : E)⟫ • (g x : E)
  let v : X → E := fun x ↦ (h x : E) - ⟪(g x : E), (h x : E)⟫ • (g x : E)
  have hu : Continuous u := hfc.sub ((hgc.inner hfc).smul hgc)
  have hv : Continuous v := hhc.sub ((hgc.inner hhc).smul hgc)
  have hden : ‖u x₀‖ * ‖v x₀‖ ≠ 0 :=
    mul_ne_zero (norm_proj_pos_of_ne_of_ne_neg hfg hfgn).ne'
      (norm_proj_pos_of_ne_of_ne_neg hhg hhgn).ne'
  have hcont : ContinuousAt (fun x ↦ Real.arccos (⟪u x, v x⟫ / (‖u x‖ * ‖v x‖))) x₀ :=
    Real.continuous_arccos.continuousAt.comp
      ((hu.inner hv).continuousAt.div (hu.norm.mul hv.norm).continuousAt hden)
  refine hcont.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [sphericalAngle_def, InnerProductGeometry.angle]

/-- `sphericalTriangleExcess` is continuous at every nondegenerate (linearly independent) triple of
unit vectors in a real inner product space. -/
theorem continuousAt_sphericalTriangleExcess
    {P₀ Q₀ R₀ : Metric.sphere (0 : E) 1}
    (hli : LinearIndependent ℝ ![P₀.1, Q₀.1, R₀.1]) :
    ContinuousAt
      (fun t : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
        sphericalTriangleExcess t.1 t.2.1 t.2.2) (P₀, Q₀, R₀) := by
  obtain ⟨⟨hPQ, hPQn⟩, ⟨hQR, hQRn⟩, ⟨hRP, hRPn⟩⟩ := ne_and_ne_neg_of_li3 hli
  have hQPn : Q₀ ≠ -P₀ := fun h ↦ hPQn (neg_eq_iff_eq_neg.mp h.symm)
  have hRQn : R₀ ≠ -Q₀ := fun h ↦ hQRn (neg_eq_iff_eq_neg.mp h.symm)
  have hPRn : P₀ ≠ -R₀ := fun h ↦ hRPn (neg_eq_iff_eq_neg.mp h.symm)
  have hc1 : Continuous (fun t : Metric.sphere (0 : E) 1 ×
      Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦ t.1) := continuous_fst
  have hc2 : Continuous (fun t : Metric.sphere (0 : E) 1 ×
      Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦ t.2.1) :=
    continuous_fst.comp continuous_snd
  have hc3 : Continuous (fun t : Metric.sphere (0 : E) 1 ×
      Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦ t.2.2) :=
    continuous_snd.comp continuous_snd
  have h1 := continuousAt_sphericalAngle_comp hc1 hc2 hc3 (x₀ := (P₀, Q₀, R₀))
    hPQ hPQn (Ne.symm hQR) hRQn
  have h2 := continuousAt_sphericalAngle_comp hc2 hc3 hc1 (x₀ := (P₀, Q₀, R₀))
    hQR hQRn (Ne.symm hRP) hPRn
  have h3 := continuousAt_sphericalAngle_comp hc3 hc1 hc2 (x₀ := (P₀, Q₀, R₀))
    hRP hRPn (Ne.symm hPQ) hQPn
  have hsum := ((h1.add h2).add h3).sub (continuousAt_const (y := Real.pi))
  refine hsum.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply, Pi.add_apply, sphericalTriangleExcess_apply]

end Continuity

/-! ### Monotonicity and maximization of spherical triangle excess at fixed side lengths -/

section MonotonicityMaximization

private lemma sphericalAngle_mem_Ioo_of_li3
    {P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    sphericalAngle P R Q ∈ Ioo 0 Real.pi := by
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli
  have hsin_ab : 0 < Real.sin (InnerProductGeometry.angle P.1 R.1) *
      Real.sin (InnerProductGeometry.angle R.1 Q.1) :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  have hsin_prod : 0 < Real.sin (InnerProductGeometry.angle P.1 R.1) *
      Real.sin (InnerProductGeometry.angle R.1 Q.1) * Real.sin (sphericalAngle P R Q) := by
    rw [← abs_tripleProd_eq_sin_mul_sin_mul_sin_sphericalAngle hli]
    exact abs_pos.mpr (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli)
  have hsin_γ : 0 < Real.sin (sphericalAngle P R Q) := by nlinarith
  have hnn : 0 ≤ sphericalAngle P R Q := by rw [sphericalAngle_def]; exact angle_nonneg _ _
  have hle : sphericalAngle P R Q ≤ Real.pi := by rw [sphericalAngle_def]; exact angle_le_pi _ _
  refine ⟨lt_of_le_of_ne hnn fun h0 ↦ ?_, lt_of_le_of_ne hle fun hpi ↦ ?_⟩
  · rw [← h0, Real.sin_zero] at hsin_γ; linarith
  · rw [hpi, Real.sin_pi] at hsin_γ; linarith

private lemma cot_half_excess_sub_eq {k γ₁ γ₂ : ℝ} (hk : 0 < k)
    (hγ₁ : γ₁ ∈ Ioo 0 Real.pi) (hγ₂ : γ₂ ∈ Ioo 0 Real.pi) :
    (1 + k * Real.cos γ₁) / (k * Real.sin γ₁) - (1 + k * Real.cos γ₂) / (k * Real.sin γ₂) =
      2 * Real.sin ((γ₂ - γ₁) / 2) *
        (Real.cos ((γ₁ + γ₂) / 2) + k * Real.cos ((γ₂ - γ₁) / 2)) /
        (k * Real.sin γ₁ * Real.sin γ₂) := by
  have hs₁ : 0 < Real.sin γ₁ := Real.sin_pos_of_pos_of_lt_pi hγ₁.1 hγ₁.2
  have hs₂ : 0 < Real.sin γ₂ := Real.sin_pos_of_pos_of_lt_pi hγ₂.1 hγ₂.2
  have h1 : Real.sin γ₂ - Real.sin γ₁ =
      2 * Real.sin ((γ₂ - γ₁) / 2) * Real.cos ((γ₁ + γ₂) / 2) := by
    have ha := Real.sin_add ((γ₁ + γ₂) / 2) ((γ₂ - γ₁) / 2)
    have hb := Real.sin_sub ((γ₁ + γ₂) / 2) ((γ₂ - γ₁) / 2)
    rw [show (γ₁ + γ₂) / 2 + (γ₂ - γ₁) / 2 = γ₂ by ring] at ha
    rw [show (γ₁ + γ₂) / 2 - (γ₂ - γ₁) / 2 = γ₁ by ring] at hb; linarith
  have h2 : Real.cos γ₁ * Real.sin γ₂ - Real.cos γ₂ * Real.sin γ₁ =
      2 * Real.sin ((γ₂ - γ₁) / 2) * Real.cos ((γ₂ - γ₁) / 2) := by
    have hs := Real.sin_sub γ₂ γ₁
    have h2m := Real.sin_two_mul ((γ₂ - γ₁) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2m; linarith
  rw [div_sub_div _ _ (by positivity) (by positivity),
    show (1 + k * Real.cos γ₁) * (k * Real.sin γ₂) - k * Real.sin γ₁ * (1 + k * Real.cos γ₂) =
      k * (2 * Real.sin ((γ₂ - γ₁) / 2) *
        (Real.cos ((γ₁ + γ₂) / 2) + k * Real.cos ((γ₂ - γ₁) / 2))) by
      linear_combination k * (h1 + k * h2),
    show k * Real.sin γ₁ * (k * Real.sin γ₂) = k * (k * Real.sin γ₁ * Real.sin γ₂) by ring,
    mul_div_mul_left _ _ hk.ne']

private lemma tan_mul_tan_lt_one_of_add_lt_pi {a b : ℝ}
    (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : a + b < Real.pi) :
    Real.tan (a / 2) * Real.tan (b / 2) < 1 := by
  have htb : 0 < Real.tan (b / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2])
  have hlt : Real.tan (a / 2) < Real.tan (Real.pi / 2 - b / 2) :=
    Real.strictMonoOn_tan ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩
      ⟨by linarith [hb.2, Real.pi_pos], by linarith [hb.1]⟩ (by linarith)
  rw [Real.tan_pi_div_two_sub, ← one_div, lt_div_iff₀ htb] at hlt; exact hlt

private lemma one_le_tan_mul_tan_of_pi_le_add {a b : ℝ}
    (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : Real.pi ≤ a + b) :
    1 ≤ Real.tan (a / 2) * Real.tan (b / 2) := by
  have htb : 0 < Real.tan (b / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2])
  have hle : Real.tan (Real.pi / 2 - b / 2) ≤ Real.tan (a / 2) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hb.2, Real.pi_pos], by linarith [hb.1]⟩
      ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩ (by linarith)
  rw [Real.tan_pi_div_two_sub, ← one_div, div_le_iff₀ htb] at hle; linarith

private lemma sphericalTriangleExcess_div_two_mem_Ioo
    {P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) :
    sphericalTriangleExcess P Q R / 2 ∈ Ioo 0 Real.pi := by
  rw [sphericalTriangleExcess_eq_sphericalExcess]
  exact ⟨half_pos (sphericalExcess_pos hli), by linarith [sphericalExcess_lt_two_pi hli]⟩

/-- **Increasing branch of spherical triangle excess in the included angle**: for two nondegenerate
spherical triangles on $S^2$ with equal adjacent sides $a = \angle(P_1, R_1) = \angle(P_2, R_2)$
and $b = \angle(R_1, Q_1) = \angle(R_2, Q_2)$, if $\gamma_1 < \gamma_2$ and
$-\tan(a/2)\tan(b/2) \le \cos \gamma_2$, then
$E_\triangle(P_1, Q_1, R_1) < E_\triangle(P_2, Q_2, R_2)$. -/
theorem sphericalTriangleExcess_lt_of_sphericalAngle_lt_of_cos_ge
    {P₁ Q₁ R₁ P₂ Q₂ R₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli₁ : LinearIndependent ℝ ![P₁.1, Q₁.1, R₁.1])
    (hli₂ : LinearIndependent ℝ ![P₂.1, Q₂.1, R₂.1])
    (ha_eq : InnerProductGeometry.angle P₁.1 R₁.1 = InnerProductGeometry.angle P₂.1 R₂.1)
    (hb_eq : InnerProductGeometry.angle R₁.1 Q₁.1 = InnerProductGeometry.angle R₂.1 Q₂.1)
    (hγ_lt : sphericalAngle P₁ R₁ Q₁ < sphericalAngle P₂ R₂ Q₂)
    (hcos_ge : -(Real.tan (InnerProductGeometry.angle P₁.1 R₁.1 / 2) *
        Real.tan (InnerProductGeometry.angle R₁.1 Q₁.1 / 2)) ≤
      Real.cos (sphericalAngle P₂ R₂ Q₂)) :
    sphericalTriangleExcess P₁ Q₁ R₁ < sphericalTriangleExcess P₂ Q₂ R₂ := by
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli₁
  set a := InnerProductGeometry.angle P₁.1 R₁.1; set b := InnerProductGeometry.angle R₁.1 Q₁.1
  set γ₁ := sphericalAngle P₁ R₁ Q₁; set γ₂ := sphericalAngle P₂ R₂ Q₂
  set k := Real.tan (a / 2) * Real.tan (b / 2)
  have hk : 0 < k := mul_pos
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [ha.2]))
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2]))
  have hγ₁ := sphericalAngle_mem_Ioo_of_li3 hli₁
  have hγ₂ := sphericalAngle_mem_Ioo_of_li3 hli₂
  have hsin_h : 0 < Real.sin ((γ₂ - γ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hγ₁.1, hγ₂.2])
  have hcos_h : 0 < Real.cos ((γ₂ - γ₁) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hγ₁.1, hγ₂.2]⟩
  have hsin_2 : 0 < Real.sin γ₂ := Real.sin_pos_of_pos_of_lt_pi hγ₂.1 hγ₂.2
  have hfactor : 0 < Real.cos ((γ₁ + γ₂) / 2) + k * Real.cos ((γ₂ - γ₁) / 2) := by
    have hcs := Real.cos_sub γ₂ ((γ₂ - γ₁) / 2)
    rw [show γ₂ - (γ₂ - γ₁) / 2 = (γ₁ + γ₂) / 2 by ring] at hcs
    have hck : 0 ≤ Real.cos γ₂ + k := by linarith
    nlinarith [mul_nonneg hck hcos_h.le, mul_pos hsin_2 hsin_h]
  have hcot₁ := cot_half_sphericalTriangleExcess_eq hli₁
  have hcot₂ := cot_half_sphericalTriangleExcess_eq hli₂
  rw [← ha_eq, ← hb_eq] at hcot₂
  have hcot_lt : Real.cot (sphericalTriangleExcess P₂ Q₂ R₂ / 2) <
      Real.cot (sphericalTriangleExcess P₁ Q₁ R₁ / 2) := by
    have hdiff := cot_half_excess_sub_eq hk hγ₁ hγ₂
    have hden : 0 < k * Real.sin γ₁ * Real.sin γ₂ :=
      mul_pos (mul_pos hk (Real.sin_pos_of_pos_of_lt_pi hγ₁.1 hγ₁.2)) hsin_2
    have hpos : 0 < (1 + k * Real.cos γ₁) / (k * Real.sin γ₁) -
        (1 + k * Real.cos γ₂) / (k * Real.sin γ₂) := by
      rw [hdiff]; exact div_pos (by positivity) hden
    rw [hcot₁, hcot₂]; linarith
  by_contra hle; push Not at hle
  linarith [strictAntiOn_cot_Ioo.antitoneOn (sphericalTriangleExcess_div_two_mem_Ioo hli₂)
    (sphericalTriangleExcess_div_two_mem_Ioo hli₁) (by linarith)]

/-- When the sum of the two fixed adjacent side lengths satisfies $a + b \ge \pi$, the spherical
triangle excess on $S^2$ is strictly increasing in the included angle $\gamma \in (0, \pi)$. -/
theorem sphericalTriangleExcess_lt_of_sphericalAngle_lt_of_angle_add_ge_pi
    {P₁ Q₁ R₁ P₂ Q₂ R₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli₁ : LinearIndependent ℝ ![P₁.1, Q₁.1, R₁.1])
    (hli₂ : LinearIndependent ℝ ![P₂.1, Q₂.1, R₂.1])
    (ha_eq : InnerProductGeometry.angle P₁.1 R₁.1 = InnerProductGeometry.angle P₂.1 R₂.1)
    (hb_eq : InnerProductGeometry.angle R₁.1 Q₁.1 = InnerProductGeometry.angle R₂.1 Q₂.1)
    (hab : Real.pi ≤ InnerProductGeometry.angle P₁.1 R₁.1 + InnerProductGeometry.angle R₁.1 Q₁.1)
    (hγ_lt : sphericalAngle P₁ R₁ Q₁ < sphericalAngle P₂ R₂ Q₂) :
    sphericalTriangleExcess P₁ Q₁ R₁ < sphericalTriangleExcess P₂ Q₂ R₂ := by
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli₁
  have hk1 := one_le_tan_mul_tan_of_pi_le_add ha hb hab
  exact sphericalTriangleExcess_lt_of_sphericalAngle_lt_of_cos_ge hli₁ hli₂ ha_eq hb_eq hγ_lt
    (by linarith [Real.neg_one_le_cos (sphericalAngle P₂ R₂ Q₂)])

/-- **Decreasing branch of spherical triangle excess in the included angle**: for two nondegenerate
spherical triangles on $S^2$ with equal adjacent sides $a = \angle(P_1, R_1) = \angle(P_2, R_2)$
and $b = \angle(R_1, Q_1) = \angle(R_2, Q_2)$, if $\gamma_1 < \gamma_2$ and
$\cos \gamma_1 \le -\tan(a/2)\tan(b/2)$, then
$E_\triangle(P_2, Q_2, R_2) < E_\triangle(P_1, Q_1, R_1)$. -/
theorem sphericalTriangleExcess_gt_of_sphericalAngle_lt_of_cos_le
    {P₁ Q₁ R₁ P₂ Q₂ R₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli₁ : LinearIndependent ℝ ![P₁.1, Q₁.1, R₁.1])
    (hli₂ : LinearIndependent ℝ ![P₂.1, Q₂.1, R₂.1])
    (ha_eq : InnerProductGeometry.angle P₁.1 R₁.1 = InnerProductGeometry.angle P₂.1 R₂.1)
    (hb_eq : InnerProductGeometry.angle R₁.1 Q₁.1 = InnerProductGeometry.angle R₂.1 Q₂.1)
    (hγ_lt : sphericalAngle P₁ R₁ Q₁ < sphericalAngle P₂ R₂ Q₂)
    (hcos_le : Real.cos (sphericalAngle P₁ R₁ Q₁) ≤
      -(Real.tan (InnerProductGeometry.angle P₁.1 R₁.1 / 2) *
        Real.tan (InnerProductGeometry.angle R₁.1 Q₁.1 / 2))) :
    sphericalTriangleExcess P₂ Q₂ R₂ < sphericalTriangleExcess P₁ Q₁ R₁ := by
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli₁
  set a := InnerProductGeometry.angle P₁.1 R₁.1; set b := InnerProductGeometry.angle R₁.1 Q₁.1
  set γ₁ := sphericalAngle P₁ R₁ Q₁; set γ₂ := sphericalAngle P₂ R₂ Q₂
  set k := Real.tan (a / 2) * Real.tan (b / 2)
  have hk : 0 < k := mul_pos
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [ha.2]))
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2]))
  have hγ₁ := sphericalAngle_mem_Ioo_of_li3 hli₁
  have hγ₂ := sphericalAngle_mem_Ioo_of_li3 hli₂
  have hsin_h : 0 < Real.sin ((γ₂ - γ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hγ₁.1, hγ₂.2])
  have hcos_h : 0 < Real.cos ((γ₂ - γ₁) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [hγ₁.1, hγ₂.2]⟩
  have hsin_1 : 0 < Real.sin γ₁ := Real.sin_pos_of_pos_of_lt_pi hγ₁.1 hγ₁.2
  have hfactor : Real.cos ((γ₁ + γ₂) / 2) + k * Real.cos ((γ₂ - γ₁) / 2) < 0 := by
    have hca := Real.cos_add γ₁ ((γ₂ - γ₁) / 2)
    rw [show γ₁ + (γ₂ - γ₁) / 2 = (γ₁ + γ₂) / 2 by ring] at hca
    have hck : Real.cos γ₁ + k ≤ 0 := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hck hcos_h.le, mul_pos hsin_1 hsin_h]
  have hcot₁ := cot_half_sphericalTriangleExcess_eq hli₁
  have hcot₂ := cot_half_sphericalTriangleExcess_eq hli₂
  rw [← ha_eq, ← hb_eq] at hcot₂
  have hcot_lt : Real.cot (sphericalTriangleExcess P₁ Q₁ R₁ / 2) <
      Real.cot (sphericalTriangleExcess P₂ Q₂ R₂ / 2) := by
    have hdiff := cot_half_excess_sub_eq hk hγ₁ hγ₂
    have hden : 0 < k * Real.sin γ₁ * Real.sin γ₂ :=
      mul_pos (mul_pos hk hsin_1) (Real.sin_pos_of_pos_of_lt_pi hγ₂.1 hγ₂.2)
    have hneg : (1 + k * Real.cos γ₁) / (k * Real.sin γ₁) -
        (1 + k * Real.cos γ₂) / (k * Real.sin γ₂) < 0 := by
      rw [hdiff]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hfactor) hden
    rw [hcot₁, hcot₂]; linarith
  by_contra hle; push Not at hle
  linarith [strictAntiOn_cot_Ioo.antitoneOn (sphericalTriangleExcess_div_two_mem_Ioo hli₁)
    (sphericalTriangleExcess_div_two_mem_Ioo hli₂) (by linarith)]

private lemma cot_half_excess_sub_max {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hγ : γ ∈ Ioo 0 Real.pi) :
    let γ_star := Real.arccos (-k)
    γ_star ∈ Ioo (Real.pi / 2) Real.pi ∧
    Real.cot (γ_star - Real.pi / 2) = Real.sin γ_star / k ∧
    (1 + k * Real.cos γ) / (k * Real.sin γ) - Real.cot (γ_star - Real.pi / 2) =
      (1 - Real.cos (γ - γ_star)) / (k * Real.sin γ) := by
  set γ_star := Real.arccos (-k)
  have hcos_star : Real.cos γ_star = -k := Real.cos_arccos (by linarith) (by linarith)
  have hstar_gt : Real.pi / 2 < γ_star := by
    rw [show Real.pi / 2 = Real.arccos 0 from Real.arccos_zero.symm]
    exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
  have hstar_lt : γ_star < Real.pi := by
    rw [show Real.pi = Real.arccos (-1) from Real.arccos_neg_one.symm]
    exact Real.arccos_lt_arccos (le_refl _) (by linarith) (by linarith)
  have hcot_star : Real.cot (γ_star - Real.pi / 2) = Real.sin γ_star / k := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hcos_star]
    field_simp
  refine ⟨⟨hstar_gt, hstar_lt⟩, hcot_star, ?_⟩
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
  rw [hcot_star, Real.cos_sub, hcos_star]; field_simp; ring

/-- **Maximum-area inequality for spherical triangles with fixed adjacent sides**: for any
nondegenerate spherical triangle $PQR$ on $S^2$ with adjacent sides $a = \angle(P, R)$,
$b = \angle(R, Q)$ satisfying $a + b < \pi$,
$$E_\triangle(P, Q, R) \le 2 \arccos(-\tan(a/2)\tan(b/2)) - \pi.$$ -/
theorem sphericalTriangleExcess_le_max_of_angle_add_lt_pi
    {P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1])
    (hab : InnerProductGeometry.angle P.1 R.1 + InnerProductGeometry.angle R.1 Q.1 < Real.pi) :
    sphericalTriangleExcess P Q R ≤
      2 * Real.arccos (-(Real.tan (InnerProductGeometry.angle P.1 R.1 / 2) *
        Real.tan (InnerProductGeometry.angle R.1 Q.1 / 2))) - Real.pi := by
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli
  set a := InnerProductGeometry.angle P.1 R.1; set b := InnerProductGeometry.angle R.1 Q.1
  set γ := sphericalAngle P R Q; set k := Real.tan (a / 2) * Real.tan (b / 2)
  set γ_star := Real.arccos (-k)
  have hk0 : 0 < k := mul_pos
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [ha.2]))
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2]))
  have hk1 : k < 1 := tan_mul_tan_lt_one_of_add_lt_pi ha hb hab
  have hγ := sphericalAngle_mem_Ioo_of_li3 hli
  obtain ⟨hstar_mem, _, hdiff⟩ := cot_half_excess_sub_max hk0 hk1 hγ
  have hcot_le : Real.cot (γ_star - Real.pi / 2) ≤
      Real.cot (sphericalTriangleExcess P Q R / 2) := by
    rw [cot_half_sphericalTriangleExcess_eq hli]
    have hnn : 0 ≤ (1 - Real.cos (γ - γ_star)) / (k * Real.sin γ) :=
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
        (mul_nonneg hk0.le (Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2).le)
    linarith [hdiff]
  by_contra hgt; push Not at hgt
  have hstrict : Real.cot (sphericalTriangleExcess P Q R / 2) <
      Real.cot (γ_star - Real.pi / 2) := strictAntiOn_cot_Ioo
    ⟨by linarith [hstar_mem.1], by linarith [hstar_mem.2, Real.pi_pos]⟩
    (sphericalTriangleExcess_div_two_mem_Ioo hli) (by linarith)
  linarith

/-- **Unique maximizer characterization**: under the hypotheses of
`sphericalTriangleExcess_le_max_of_angle_add_lt_pi`, equality
$E_\triangle(P, Q, R) = 2 \arccos(-\tan(a/2)\tan(b/2)) - \pi$ holds if and only if
$\cos \angle_R(P, Q) = -\tan(a/2)\tan(b/2)$. -/
theorem sphericalTriangleExcess_eq_max_iff_of_angle_add_lt_pi
    {P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1])
    (hab : InnerProductGeometry.angle P.1 R.1 + InnerProductGeometry.angle R.1 Q.1 < Real.pi) :
    sphericalTriangleExcess P Q R =
      2 * Real.arccos (-(Real.tan (InnerProductGeometry.angle P.1 R.1 / 2) *
        Real.tan (InnerProductGeometry.angle R.1 Q.1 / 2))) - Real.pi ↔
      Real.cos (sphericalAngle P R Q) =
        -(Real.tan (InnerProductGeometry.angle P.1 R.1 / 2) *
          Real.tan (InnerProductGeometry.angle R.1 Q.1 / 2)) := by
  obtain ⟨ha, hb, _⟩ := side_angles_mem_Ioo hli
  set a := InnerProductGeometry.angle P.1 R.1; set b := InnerProductGeometry.angle R.1 Q.1
  set γ := sphericalAngle P R Q; set k := Real.tan (a / 2) * Real.tan (b / 2)
  set γ_star := Real.arccos (-k)
  have hk0 : 0 < k := mul_pos
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [ha.2]))
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2]))
  have hk1 : k < 1 := tan_mul_tan_lt_one_of_add_lt_pi ha hb hab
  have hγ := sphericalAngle_mem_Ioo_of_li3 hli
  obtain ⟨hstar_mem, _, hdiff⟩ := cot_half_excess_sub_max hk0 hk1 hγ
  have hcos_star : Real.cos γ_star = -k := Real.cos_arccos (by linarith) (by linarith)
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
  constructor
  · intro heq
    have hcot_eq : Real.cot (sphericalTriangleExcess P Q R / 2) =
        Real.cot (γ_star - Real.pi / 2) := by
      congr 1; linarith
    rw [cot_half_sphericalTriangleExcess_eq hli] at hcot_eq
    have hzero : (1 - Real.cos (γ - γ_star)) / (k * Real.sin γ) = 0 := by linarith [hdiff]
    have hcos1 : Real.cos (γ - γ_star) = 1 := by
      have hnum := (div_eq_zero_iff.mp hzero).resolve_right (mul_pos hk0 hsinγ).ne'
      linarith
    have habs_lt : |γ - γ_star| < Real.pi := abs_lt.mpr ⟨by linarith [hγ.1, hstar_mem.2],
      by linarith [hγ.2, hstar_mem.1, Real.pi_pos]⟩
    have hγ_eq : γ = γ_star := sub_eq_zero.mp (abs_eq_zero.mp (Real.strictAntiOn_cos.injOn
      ⟨abs_nonneg _, habs_lt.le⟩ ⟨le_refl 0, Real.pi_pos.le⟩ (by rw [Real.cos_abs, hcos1,
        Real.cos_zero])))
    rw [hγ_eq, hcos_star]
  · intro hcos_eq
    have hγ_eq : γ = γ_star := Real.strictAntiOn_cos.injOn ⟨hγ.1.le, hγ.2.le⟩
      ⟨by linarith [hstar_mem.1, Real.pi_pos], hstar_mem.2.le⟩ (hcos_eq.trans hcos_star.symm)
    have hcot_eq : Real.cot (sphericalTriangleExcess P Q R / 2) =
        Real.cot (γ_star - Real.pi / 2) := by
      rw [cot_half_sphericalTriangleExcess_eq hli]
      have h0 : (1 - Real.cos (γ - γ_star)) / (k * Real.sin γ) = 0 := by
        rw [hγ_eq, sub_self, Real.cos_zero, sub_self, zero_div]
      linarith [hdiff]
    have hhalf := strictAntiOn_cot_Ioo.injOn (sphericalTriangleExcess_div_two_mem_Ioo hli)
      ⟨by linarith [hstar_mem.1], by linarith [hstar_mem.2, Real.pi_pos]⟩ hcot_eq
    linarith

/-- **SAS realization of a spherical triangle on $S^2$**: for any side lengths $a, b \in (0, \pi)$
and included angle $\gamma \in (0, \pi)$, there exist linearly independent unit vectors
$P, Q, R \in S^2 \subset \mathbb{R}^3$ with $\angle(P, R) = a$, $\angle(R, Q) = b$, and
$\angle_R(P, Q) = \gamma$. -/
theorem exists_sphericalTriangle_of_sides_and_angle {a b γ : ℝ}
    (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hγ : γ ∈ Ioo 0 Real.pi) :
    ∃ P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![P.1, Q.1, R.1] ∧
      InnerProductGeometry.angle P.1 R.1 = a ∧
      InnerProductGeometry.angle R.1 Q.1 = b ∧
      sphericalAngle P R Q = γ := by
  have hsphere : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      WithLp.toLp 2 ![x, y, z] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro x y z h; rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, h]
  have hdot : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ,
      ⟪WithLp.toLp 2 ![x₁, y₁, z₁], WithLp.toLp 2 ![x₂, y₂, z₂]⟫ =
        x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := fun _ _ _ _ _ _ ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
  let pV : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.sin a, 0, Real.cos a]
  let qV : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![Real.sin b * Real.cos γ, Real.sin b * Real.sin γ, Real.cos b]
  let rV : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨pV, hsphere _ _ _ (by nlinarith [Real.sin_sq_add_cos_sq a])⟩
  let Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨qV, hsphere _ _ _ (by
      nlinarith [Real.sin_sq_add_cos_sq b, Real.sin_sq_add_cos_sq γ, sq_nonneg (Real.sin b)])⟩
  let R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨rV, hsphere _ _ _ (by norm_num)⟩
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
  have hli : LinearIndependent ℝ ![P.1, Q.1, R.1] := by
    rw [← EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent,
      EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]
    have hdet : ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
        (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 0 0 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 1 1 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 2 2 -
        ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
          (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 0 0 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 1 2 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 2 1 -
        ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
          (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 0 1 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 1 0 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 2 2 +
        ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
          (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 0 1 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 1 2 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 2 0 +
        ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
          (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 0 2 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 1 0 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 2 1 -
        ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
          (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 0 2 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 1 1 *
          ![(↑P : EuclideanSpace ℝ (Fin 3)).ofLp, (↑Q : EuclideanSpace ℝ (Fin 3)).ofLp,
            (↑R : EuclideanSpace ℝ (Fin 3)).ofLp] 2 0 =
        Real.sin a * Real.sin b * Real.sin γ := by
      simp [P, Q, R, pV, qV, rV]; ring
    rw [Matrix.of_apply] at *; exact hdet ▸ (mul_pos (mul_pos hsa hsb) hsγ).ne'
  have hPR : ⟪P.1, R.1⟫ = Real.cos a := by simp only [P, R, pV, rV, hdot]; ring
  have hRQ : ⟪R.1, Q.1⟫ = Real.cos b := by simp only [R, Q, rV, qV, hdot]; ring
  have ha_eq : InnerProductGeometry.angle P.1 R.1 = a := by
    have h := congrArg Real.arccos ((inner_eq_cos_angle_sphere P R).symm.trans hPR)
    rwa [Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _),
      Real.arccos_cos ha.1.le ha.2.le] at h
  have hb_eq : InnerProductGeometry.angle R.1 Q.1 = b := by
    have h := congrArg Real.arccos ((inner_eq_cos_angle_sphere R Q).symm.trans hRQ)
    rwa [Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _),
      Real.arccos_cos hb.1.le hb.2.le] at h
  have hγ_eq : sphericalAngle P R Q = γ := by
    rw [sphericalAngle_def]
    have hRP : ⟪R.1, P.1⟫ = Real.cos a := by rw [real_inner_comm]; exact hPR
    have huP : P.1 - ⟪R.1, P.1⟫ • R.1 = WithLp.toLp 2 ![Real.sin a, 0, 0] := by
      ext i; fin_cases i <;> simp [P, R, pV, rV, hRP]
    have huQ : Q.1 - ⟪R.1, Q.1⟫ • R.1 =
        WithLp.toLp 2 ![Real.sin b * Real.cos γ, Real.sin b * Real.sin γ, 0] := by
      ext i; fin_cases i <;> simp [Q, R, qV, rV, hRQ]
    rw [huP, huQ, InnerProductGeometry.angle, hdot]
    have hn1 : ‖WithLp.toLp 2 ![Real.sin a, 0, 0]‖ = Real.sin a := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, Real.sqrt_sq hsa.le]
    have hn2 : ‖WithLp.toLp 2 ![Real.sin b * Real.cos γ, Real.sin b * Real.sin γ, 0]‖ =
        Real.sin b := by
      rw [EuclideanSpace.norm_eq]
      have hsq : (Real.sin b * Real.cos γ) ^ 2 + (Real.sin b * Real.sin γ) ^ 2 =
          Real.sin b ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq γ, sq_nonneg (Real.sin b)]
      simp [Fin.sum_univ_three, hsq, Real.sqrt_sq hsb.le]
    rw [hn1, hn2, show Real.sin a * (Real.sin b * Real.cos γ) + 0 * (Real.sin b * Real.sin γ) +
        0 * 0 = Real.sin a * Real.sin b * Real.cos γ by ring,
      mul_div_cancel_left₀ _ (mul_pos hsa hsb).ne', Real.arccos_cos hγ.1.le hγ.2.le]
  exact ⟨P, Q, R, hli, ha_eq, hb_eq, hγ_eq⟩

/-- **Existence of the maximum-area spherical triangle with fixed adjacent sides**: for any
$a, b \in (0, \pi)$ with $a + b < \pi$, there exists a nondegenerate spherical triangle $PQR$ on
$S^2$ with $\angle(P, R) = a$, $\angle(R, Q) = b$, included angle
$\angle_R(P, Q) = \arccos(-\tan(a/2)\tan(b/2))$, and spherical excess attaining the sharp maximum
$2 \arccos(-\tan(a/2)\tan(b/2)) - \pi$. -/
theorem exists_max_sphericalTriangleExcess {a b : ℝ}
    (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : a + b < Real.pi) :
    ∃ P Q R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      LinearIndependent ℝ ![P.1, Q.1, R.1] ∧
      InnerProductGeometry.angle P.1 R.1 = a ∧
      InnerProductGeometry.angle R.1 Q.1 = b ∧
      sphericalAngle P R Q = Real.arccos (-(Real.tan (a / 2) * Real.tan (b / 2))) ∧
      sphericalTriangleExcess P Q R =
        2 * Real.arccos (-(Real.tan (a / 2) * Real.tan (b / 2))) - Real.pi := by
  set k := Real.tan (a / 2) * Real.tan (b / 2)
  have hk0 : 0 < k := mul_pos
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [ha.2]))
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hb.1]) (by linarith [hb.2]))
  have hk1 : k < 1 := tan_mul_tan_lt_one_of_add_lt_pi ha hb hab
  have hγ_mem : Real.arccos (-k) ∈ Ioo 0 Real.pi := by
    have hgt : Real.pi / 2 < Real.arccos (-k) := by
      rw [show Real.pi / 2 = Real.arccos 0 from Real.arccos_zero.symm]
      exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)
    have hlt : Real.arccos (-k) < Real.pi := by
      rw [show Real.pi = Real.arccos (-1) from Real.arccos_neg_one.symm]
      exact Real.arccos_lt_arccos (le_refl _) (by linarith) (by linarith)
    exact ⟨by linarith [Real.pi_pos], hlt⟩
  obtain ⟨P, Q, R, hli, ha_eq, hb_eq, hγ_eq⟩ :=
    exists_sphericalTriangle_of_sides_and_angle ha hb hγ_mem
  have hex := (sphericalTriangleExcess_eq_max_iff_of_angle_add_lt_pi hli
    (by rw [ha_eq, hb_eq]; exact hab)).mpr (by
      rw [ha_eq, hb_eq, hγ_eq, Real.cos_arccos (by linarith) (by linarith)])
  rw [ha_eq, hb_eq] at hex
  exact ⟨P, Q, R, hli, ha_eq, hb_eq, hγ_eq, hex⟩

end MonotonicityMaximization

end PaperLib.InnerProductGeometry

end
