module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicMorse
public import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal

import Mathlib.Analysis.Convex.Segment

/-!
# The Beltrami–Klein Disk Model of the Hyperbolic Plane

This file constructs the Beltrami–Klein disk model `kleinHomeomorph : ℍ ≃ₜ Metric.ball (0 : ℂ) 1`,
establishes that hyperbolic geodesics, segments, rays, half-planes, and balls correspond to
Euclidean straight chords, segments, rays, open half-disks, and convex sets, and constructs the
closed-disk boundary extension of any bounded-displacement self-homeomorphism of `ℍ`.

## Main declarations

- **Beltrami–Klein disk homeomorphism**:
  - `poincareToKlein : Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1`,
    `poincareToKlein_eq_self_of_norm_eq_one`, `poincareToKlein_mem_ball_iff`
  - `kleinHomeomorph : ℍ ≃ₜ Metric.ball (0 : ℂ) 1`, `kleinHomeomorph_re`, `kleinHomeomorph_im`
- **Euclidean straightness and convexity in the Klein disk**:
  - `exists_pos_cross2_kleinHomeomorph_eq_neg_sideForm`,
    `mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos`,
    `mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg`,
    `mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero`
  - `image_kleinHomeomorph_range_geodesicLine`, `image_kleinHomeomorph_geodesicSegment`,
    `image_kleinHomeomorph_geodesicRay`, `image_kleinHomeomorph_geodesicRay_Ici`
  - `image_kleinHomeomorph_leftHalfPlane`, `image_kleinHomeomorph_rightHalfPlane`
  - `convex_image_kleinHomeomorph_closedBall`, `convex_image_kleinHomeomorph_ball`
- **Bounded-displacement ideal boundary extension**:
  - `exists_bound_dist_of_equivariant_cocompact`
  - `kleinClosedExtension`, `kleinClosedExtension_apply_ball`, `kleinClosedExtension_apply_sphere`
-/

public section

noncomputable section

open Filter Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

/-! ### 1. Beltrami–Klein Disk Homeomorphism -/

section PoincareToKlein

/-- Radial Poincaré-to-Klein projection `w ↦ (2 / (1 + ‖w‖²)) • w` on `ℂ`. -/
def poincareToKleinFun (w : ℂ) : ℂ := (2 / (1 + ‖w‖ ^ 2)) • w

/-- Unfolding lemma for `poincareToKleinFun`. -/
theorem poincareToKleinFun_def (w : ℂ) :
    poincareToKleinFun w = (2 / (1 + ‖w‖ ^ 2)) • w := (rfl)

/-- Inverse Klein-to-Poincaré projection `u ↦ (1 / (1 + √(1 - ‖u‖²))) • u` on `ℂ`. -/
def kleinToPoincareFun (u : ℂ) : ℂ := (1 / (1 + Real.sqrt (1 - ‖u‖ ^ 2))) • u

/-- Unfolding lemma for `kleinToPoincareFun`. -/
theorem kleinToPoincareFun_def (u : ℂ) :
    kleinToPoincareFun u = (1 / (1 + Real.sqrt (1 - ‖u‖ ^ 2))) • u := (rfl)

private lemma norm_poincareToKleinFun (w : ℂ) :
    ‖poincareToKleinFun w‖ = 2 * ‖w‖ / (1 + ‖w‖ ^ 2) := by
  have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
  rw [poincareToKleinFun_def, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div]

private lemma norm_poincareToKleinFun_le_one (w : ℂ) : ‖poincareToKleinFun w‖ ≤ 1 := by
  rw [norm_poincareToKleinFun, div_le_one (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2)]
  nlinarith [sq_nonneg (1 - ‖w‖)]

private lemma norm_poincareToKleinFun_lt_one_iff {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖poincareToKleinFun w‖ < 1 ↔ ‖w‖ < 1 := by
  rw [norm_poincareToKleinFun, div_lt_one (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2)]
  exact ⟨fun h ↦ lt_of_le_of_ne hw fun h1 ↦ by rw [h1] at h; norm_num at h,
    fun h ↦ by nlinarith [sq_pos_of_pos (sub_pos.mpr h)]⟩

private lemma norm_kleinToPoincareFun (u : ℂ) :
    ‖kleinToPoincareFun u‖ = ‖u‖ / (1 + Real.sqrt (1 - ‖u‖ ^ 2)) := by
  have hden : 0 < 1 + Real.sqrt (1 - ‖u‖ ^ 2) := by positivity
  rw [kleinToPoincareFun_def, norm_smul, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_eq_div]

private lemma norm_kleinToPoincareFun_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖kleinToPoincareFun u‖ ≤ 1 := by
  rw [norm_kleinToPoincareFun, div_le_one (by positivity : (0 : ℝ) < 1 + Real.sqrt (1 - ‖u‖ ^ 2))]
  linarith [Real.sqrt_nonneg (1 - ‖u‖ ^ 2)]

private lemma kleinToPoincareFun_poincareToKleinFun {w : ℂ} (hw : ‖w‖ ≤ 1) :
    kleinToPoincareFun (poincareToKleinFun w) = w := by
  have hden : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have hsub : 1 - ‖poincareToKleinFun w‖ ^ 2 = ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) ^ 2 := by
    rw [norm_poincareToKleinFun]; field_simp [hden.ne']; ring
  have hnn : 0 ≤ (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) :=
    div_nonneg (by nlinarith [norm_nonneg w]) hden.le
  rw [kleinToPoincareFun_def, hsub, Real.sqrt_sq hnn, poincareToKleinFun_def, smul_smul]
  have hsum : 1 + (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = 2 / (1 + ‖w‖ ^ 2) := by
    field_simp [hden.ne']; ring
  rw [hsum, one_div, inv_mul_cancel₀ (div_ne_zero two_ne_zero hden.ne'), one_smul]

private lemma poincareToKleinFun_kleinToPoincareFun {u : ℂ} (hu : ‖u‖ ≤ 1) :
    poincareToKleinFun (kleinToPoincareFun u) = u := by
  have h1u : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  set s := Real.sqrt (1 - ‖u‖ ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt h1u
  have h1s : 0 < 1 + s := by linarith
  rw [poincareToKleinFun_def, norm_kleinToPoincareFun, kleinToPoincareFun_def, smul_smul]
  have hsq : 1 + (‖u‖ / (1 + s)) ^ 2 = 2 / (1 + s) := by
    field_simp [h1s.ne']; linarith [hs2]
  rw [hsq, show 2 / (2 / (1 + s)) * (1 / (1 + s)) = 1 by field_simp [h1s.ne'], one_smul]

/-- **Poincaré-to-Klein disk homeomorphism**: `k(w) = (2 / (1 + ‖w‖²)) • w` is a self-homeomorphism
of `closedBall (0 : ℂ) 1` fixing the boundary circle pointwise. -/
def poincareToKlein : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun w := ⟨poincareToKleinFun w, mem_closedBall_zero_iff.mpr (norm_poincareToKleinFun_le_one w)⟩
  invFun u := ⟨kleinToPoincareFun u,
    mem_closedBall_zero_iff.mpr (norm_kleinToPoincareFun_le_one (mem_closedBall_zero_iff.mp u.2))⟩
  left_inv w :=
    Subtype.ext (kleinToPoincareFun_poincareToKleinFun (mem_closedBall_zero_iff.mp w.2))
  right_inv u :=
    Subtype.ext (poincareToKleinFun_kleinToPoincareFun (mem_closedBall_zero_iff.mp u.2))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hden : Continuous (fun w : closedBall (0 : ℂ) 1 ↦ (1 : ℝ) + ‖(w : ℂ)‖ ^ 2) :=
      continuous_const.add ((continuous_norm.comp continuous_subtype_val).pow 2)
    exact (continuous_const.div hden fun w ↦ by positivity).smul continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hden : Continuous (fun u : closedBall (0 : ℂ) 1 ↦
        (1 : ℝ) + Real.sqrt (1 - ‖(u : ℂ)‖ ^ 2)) :=
      continuous_const.add (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)))
    exact (continuous_const.div hden fun u ↦ by positivity).smul continuous_subtype_val

/-- Forward formula of `poincareToKlein`. -/
@[simp]
theorem poincareToKlein_apply (w : closedBall (0 : ℂ) 1) :
    (poincareToKlein w : ℂ) = poincareToKleinFun w := (rfl)

/-- Inverse formula of `poincareToKlein`. -/
@[simp]
theorem poincareToKlein_symm_apply (u : closedBall (0 : ℂ) 1) :
    (poincareToKlein.symm u : ℂ) = kleinToPoincareFun u := (rfl)

/-- Norm formula for `poincareToKlein`. -/
theorem norm_poincareToKlein (w : closedBall (0 : ℂ) 1) :
    ‖(poincareToKlein w : ℂ)‖ = 2 * ‖(w : ℂ)‖ / (1 + ‖(w : ℂ)‖ ^ 2) :=
  norm_poincareToKleinFun w

/-- `poincareToKlein` is the identity on the unit sphere `sphere (0 : ℂ) 1`. -/
theorem poincareToKlein_eq_self_of_norm_eq_one {w : closedBall (0 : ℂ) 1}
    (hw : ‖(w : ℂ)‖ = 1) : poincareToKlein w = w := by
  apply Subtype.ext
  rw [poincareToKlein_apply, poincareToKleinFun_def, hw]
  norm_num

/-- `poincareToKlein` preserves the open unit ball `ball (0 : ℂ) 1`. -/
theorem poincareToKlein_mem_ball_iff (w : closedBall (0 : ℂ) 1) :
    (poincareToKlein w : ℂ) ∈ ball (0 : ℂ) 1 ↔ (w : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, poincareToKlein_apply]
  exact norm_poincareToKleinFun_lt_one_iff (mem_closedBall_zero_iff.mp w.2)

/-- Open-ball restriction of `poincareToKlein`. -/
def poincareToKleinBall : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 where
  toFun w := ⟨poincareToKleinFun w, mem_ball_zero_iff.mpr
    ((norm_poincareToKleinFun_lt_one_iff (mem_ball_zero_iff.mp w.2).le).mpr
      (mem_ball_zero_iff.mp w.2))⟩
  invFun u := ⟨kleinToPoincareFun u, by
    have h := (poincareToKlein_mem_ball_iff
      (poincareToKlein.symm ⟨u, ball_subset_closedBall u.2⟩))
    rw [poincareToKlein.apply_symm_apply] at h; exact h.mp u.2⟩
  left_inv w := Subtype.ext (kleinToPoincareFun_poincareToKleinFun (mem_ball_zero_iff.mp w.2).le)
  right_inv u := Subtype.ext (poincareToKleinFun_kleinToPoincareFun (mem_ball_zero_iff.mp u.2).le)
  continuous_toFun := (continuous_subtype_val.comp (poincareToKlein.continuous.comp
    (continuous_subtype_val.subtype_mk fun w ↦ ball_subset_closedBall w.2))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp (poincareToKlein.symm.continuous.comp
    (continuous_subtype_val.subtype_mk fun u ↦ ball_subset_closedBall u.2))).subtype_mk fun u ↦ by
      have h := poincareToKlein_mem_ball_iff
        (poincareToKlein.symm ⟨u, ball_subset_closedBall u.2⟩)
      rw [poincareToKlein.apply_symm_apply] at h; exact h.mp u.2

private def unitDiscHomeomorphBall : Complex.UnitDisc ≃ₜ ball (0 : ℂ) 1 where
  toFun w := ⟨(w : ℂ), mem_ball_zero_iff.mpr w.norm_lt_one⟩
  invFun u := .mk u (mem_ball_zero_iff.mp u.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Complex.UnitDisc.continuous_coe.subtype_mk _
  continuous_invFun := Complex.UnitDisc.isEmbedding_coe.continuous_iff.mpr continuous_subtype_val

/-- **Beltrami–Klein disk homeomorphism**: `ℍ ≃ₜ ball (0 : ℂ) 1` obtained by composing the
Poincaré disc coordinate `discCoordinateHomeomorph I` with `poincareToKlein`. -/
def kleinHomeomorph : ℍ ≃ₜ ball (0 : ℂ) 1 :=
  ((discCoordinateHomeomorph UpperHalfPlane.I).trans unitDiscHomeomorphBall).trans
    poincareToKleinBall

/-- Forward formula of `kleinHomeomorph`:
`kleinHomeomorph z = poincareToKleinFun (discCoordinate I z)`. -/
theorem kleinHomeomorph_apply (z : ℍ) :
    (kleinHomeomorph z : ℂ) = poincareToKleinFun (discCoordinate UpperHalfPlane.I z) := by
  change poincareToKleinFun (discCoordinateHomeomorph UpperHalfPlane.I z : ℂ) = _
  rw [coe_discCoordinateHomeomorph_apply]

/-- Explicit projective formula for `kleinHomeomorph z` in terms of `z.re` and `Complex.normSq z`:
`((|z|² - 1) / (|z|² + 1), -2 * Re z / (|z|² + 1))`. -/
theorem kleinHomeomorph_eq_mk (z : ℍ) :
    (kleinHomeomorph z : ℂ) =
      ⟨(Complex.normSq (z : ℂ) - 1) / (Complex.normSq (z : ℂ) + 1),
        (-2 * z.re) / (Complex.normSq (z : ℂ) + 1)⟩ := by
  have hden_ne : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hns_pos : 0 < Complex.normSq ((z : ℂ) + Complex.I) := Complex.normSq_pos.mpr hden_ne
  have hnz_pos : 0 < Complex.normSq (z : ℂ) + 1 := by linarith [Complex.normSq_nonneg (z : ℂ)]
  have hnorm_sum : 1 + ‖((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)‖ ^ 2 =
      2 * (Complex.normSq (z : ℂ) + 1) / Complex.normSq ((z : ℂ) + Complex.I) := by
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    field_simp [hns_pos.ne']
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, add_zero, sub_zero]
    ring
  rw [kleinHomeomorph_apply, poincareToKleinFun_def, discCoordinate_I_eq, hnorm_sum,
    show 2 / (2 * (Complex.normSq (z : ℂ) + 1) / Complex.normSq ((z : ℂ) + Complex.I)) =
      Complex.normSq ((z : ℂ) + Complex.I) / (Complex.normSq (z : ℂ) + 1) by
        field_simp [hns_pos.ne', hnz_pos.ne']]
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.div_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, add_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rw [show Complex.normSq (z : ℂ) = z.re * z.re + z.im * z.im from Complex.normSq_apply (z : ℂ)]
    field_simp [hns_pos.ne', hnz_pos.ne']; ring
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.div_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, sub_zero, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rw [show Complex.normSq (z : ℂ) = z.re * z.re + z.im * z.im from Complex.normSq_apply (z : ℂ)]
    field_simp [hns_pos.ne', hnz_pos.ne']; ring

/-- Real part of `kleinHomeomorph z`. -/
theorem kleinHomeomorph_re (z : ℍ) :
    (kleinHomeomorph z : ℂ).re = (Complex.normSq (z : ℂ) - 1) / (Complex.normSq (z : ℂ) + 1) := by
  rw [kleinHomeomorph_eq_mk]

/-- Imaginary part of `kleinHomeomorph z`. -/
theorem kleinHomeomorph_im (z : ℍ) :
    (kleinHomeomorph z : ℂ).im = (-2 * z.re) / (Complex.normSq (z : ℂ) + 1) := by
  rw [kleinHomeomorph_eq_mk]

/-- `kleinHomeomorph` sends `I` to `0`. -/
@[simp]
theorem kleinHomeomorph_I : (kleinHomeomorph UpperHalfPlane.I : ℂ) = 0 := by
  rw [kleinHomeomorph_eq_mk]
  apply Complex.ext <;> simp [Complex.normSq_apply]

end PoincareToKlein

/-! ### 2. Hyperbolic Geodesics, Segments, Rays, Half-Planes, and Balls in the Klein Disk -/

section KleinGeometry

private lemma boundaryCayley_div_re_im {p q : ℝ} (hq : q ≠ 0) :
    (TauCeti.boundaryCayley (p / q) : ℂ) =
      ⟨(p ^ 2 - q ^ 2) / (p ^ 2 + q ^ 2), (-2 * p * q) / (p ^ 2 + q ^ 2)⟩ := by
  have hden : 0 < p ^ 2 + q ^ 2 := by positivity
  have hns : Complex.normSq (((p / q : ℝ) : ℂ) + Complex.I) = (p ^ 2 + q ^ 2) / q ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, add_zero, zero_add]
    field_simp [hq]
  rw [TauCeti.coe_boundaryCayley]
  apply Complex.ext
  · rw [Complex.div_re, hns]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, sub_zero, zero_sub, zero_add]
    field_simp [hq, hden.ne']; ring
  · rw [Complex.div_im, hns]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, sub_zero, zero_sub, zero_add]
    field_simp [hq, hden.ne']; ring

private lemma cayleyBoundary_pslMk_infty_re_im (A : SL(2, ℝ)) :
    (cayleyBoundary ((A : PSL(2, ℝ)) • (∞ : OnePoint ℝ)) : ℂ) =
      ⟨(A 0 0 ^ 2 - A 1 0 ^ 2) / (A 0 0 ^ 2 + A 1 0 ^ 2),
        (-2 * A 0 0 * A 1 0) / (A 0 0 ^ 2 + A 1 0 ^ 2)⟩ := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  by_cases hc : A 1 0 = 0
  · have ha : A 0 0 ≠ 0 := fun h0 ↦ by rw [h0, hc] at hdet; norm_num at hdet
    simp only [hc, ↓reduceIte, cayleyBoundary_infty, Circle.coe_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, add_zero, mul_zero, zero_div]
    apply Complex.ext <;> simp [div_self (pow_ne_zero 2 ha)]
  · simp only [hc, ↓reduceIte, cayleyBoundary_coe]; exact boundaryCayley_div_re_im hc

private lemma cayleyBoundary_pslMk_zero_re_im (A : SL(2, ℝ)) :
    (cayleyBoundary ((A : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ)) : ℂ) =
      ⟨(A 0 1 ^ 2 - A 1 1 ^ 2) / (A 0 1 ^ 2 + A 1 1 ^ 2),
        (-2 * A 0 1 * A 1 1) / (A 0 1 ^ 2 + A 1 1 ^ 2)⟩ := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, mul_zero, zero_add]
  by_cases hd : A 1 1 = 0
  · have hb : A 0 1 ≠ 0 := fun h0 ↦ by rw [h0, hd] at hdet; norm_num at hdet
    simp only [hd, ↓reduceIte, cayleyBoundary_infty, Circle.coe_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, add_zero, mul_zero, zero_div]
    apply Complex.ext <;> simp [div_self (pow_ne_zero 2 hb)]
  · simp only [hd, ↓reduceIte, cayleyBoundary_coe]; exact boundaryCayley_div_re_im hd

/-- **Exact cross-product / side-form identity in the Klein disk**: for every `g : PSL(2, ℝ)` and
`z : ℍ`, `cross2 (e₁ - e₀) (kleinHomeomorph z - e₀)` is a strictly negative multiple of
`sideForm g z`, where `e₀ = cayleyBoundary (g • 0)` and `e₁ = cayleyBoundary (g • ∞)`. -/
theorem exists_pos_cross2_kleinHomeomorph_eq_neg_sideForm (g : PSL(2, ℝ)) (z : ℍ) :
    ∃ κ : ℝ, 0 < κ ∧
      TauCeti.cross2
        ((cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) -
          (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
        ((kleinHomeomorph z : ℂ) -
          (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) =
        -(κ * sideForm g z) := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  have h1 : 0 < A 0 0 ^ 2 + A 1 0 ^ 2 := by
    by_contra h; push Not at h
    have ha : A 0 0 = 0 := by nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 1 0)]
    have hc : A 1 0 = 0 := by nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 1 0)]
    rw [ha, hc] at hdet; norm_num at hdet
  have h2 : 0 < A 0 1 ^ 2 + A 1 1 ^ 2 := by
    by_contra h; push Not at h
    have hb : A 0 1 = 0 := by nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 1 1)]
    have hd : A 1 1 = 0 := by nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 1 1)]
    rw [hb, hd] at hdet; norm_num at hdet
  have h3 : 0 < Complex.normSq (z : ℂ) + 1 := by linarith [Complex.normSq_nonneg (z : ℂ)]
  refine ⟨4 / ((A 0 0 ^ 2 + A 1 0 ^ 2) * (A 0 1 ^ 2 + A 1 1 ^ 2) * (Complex.normSq (z : ℂ) + 1)),
    by positivity, ?_⟩
  rw [TauCeti.cross2_def, Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im,
    cayleyBoundary_pslMk_infty_re_im, cayleyBoundary_pslMk_zero_re_im, kleinHomeomorph_re,
    kleinHomeomorph_im, sideForm_mk, UpperHalfPlane.coe_re]
  dsimp only
  field_simp [h1.ne', h2.ne', h3.ne']
  have hpoly :
      ((A 0 0 ^ 2 - A 1 0 ^ 2) * (A 0 1 ^ 2 + A 1 1 ^ 2) -
          (A 0 1 ^ 2 - A 1 1 ^ 2) * (A 0 0 ^ 2 + A 1 0 ^ 2)) *
        (-2 * z.re * (A 0 1 ^ 2 + A 1 1 ^ 2) -
          -2 * A 0 1 * A 1 1 * (Complex.normSq (z : ℂ) + 1)) -
      (-2 * A 0 0 * A 1 0 * (A 0 1 ^ 2 + A 1 1 ^ 2) -
          -2 * A 0 1 * A 1 1 * (A 0 0 ^ 2 + A 1 0 ^ 2)) *
        ((Complex.normSq (z : ℂ) - 1) * (A 0 1 ^ 2 + A 1 1 ^ 2) -
          (A 0 1 ^ 2 - A 1 1 ^ 2) * (Complex.normSq (z : ℂ) + 1)) =
      -(4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 0 1 ^ 2 + A 1 1 ^ 2) *
        (-(A 1 0 * A 1 1) * Complex.normSq (z : ℂ) +
          (A 0 0 * A 1 1 + A 0 1 * A 1 0) * z.re - A 0 0 * A 0 1)) := by ring
  linear_combination hpoly -
    4 * (A 0 1 ^ 2 + A 1 1 ^ 2) *
      (-(A 1 0 * A 1 1) * Complex.normSq (z : ℂ) +
        (A 0 0 * A 1 1 + A 0 1 * A 1 0) * z.re - A 0 0 * A 0 1) * hdet

/-- A point `z ∈ ℍ` lies in `leftHalfPlane g` iff its Klein image lies on the positive `cross2`
side of the chord from `cayleyBoundary (g • 0)` to `cayleyBoundary (g • ∞)`. -/
theorem mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos (g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ leftHalfPlane g ↔
      0 < TauCeti.cross2
        ((cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) -
          (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
        ((kleinHomeomorph z : ℂ) -
          (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) := by
  obtain ⟨κ, hκ, hcr⟩ := exists_pos_cross2_kleinHomeomorph_eq_neg_sideForm g z
  rw [mem_leftHalfPlane_iff_sideForm_neg, hcr, Left.neg_pos_iff, mul_neg_iff]
  exact ⟨fun h ↦ Or.inl ⟨hκ, h⟩, fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 hκ.not_gt)⟩

/-- A point `z ∈ ℍ` lies in `rightHalfPlane g` iff its Klein image lies on the negative `cross2`
side of the chord from `cayleyBoundary (g • 0)` to `cayleyBoundary (g • ∞)`. -/
theorem mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg (g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ rightHalfPlane g ↔
      TauCeti.cross2
        ((cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) -
          (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
        ((kleinHomeomorph z : ℂ) -
          (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) < 0 := by
  obtain ⟨κ, hκ, hcr⟩ := exists_pos_cross2_kleinHomeomorph_eq_neg_sideForm g z
  rw [mem_rightHalfPlane_iff_sideForm_pos, hcr, neg_lt_zero, mul_pos_iff_of_pos_left hκ]

/-- A point `z ∈ ℍ` lies on `geodesicLine g` iff its Klein image is collinear with the boundary
endpoints `cayleyBoundary (g • 0)` and `cayleyBoundary (g • ∞)`. -/
theorem mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero (g : PSL(2, ℝ)) (z : ℍ) :
    z ∈ Set.range (geodesicLine g) ↔
      TauCeti.cross2
        ((cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) -
          (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
        ((kleinHomeomorph z : ℂ) -
          (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) = 0 := by
  obtain ⟨κ, hκ, hcr⟩ := exists_pos_cross2_kleinHomeomorph_eq_neg_sideForm g z
  rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hcr, neg_eq_zero, mul_eq_zero,
    or_iff_right hκ.ne']

private lemma norm_sq_chord_param {e₀ e₁ : ℂ} (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (t : ℝ) :
    ‖e₀ + t • (e₁ - e₀)‖ ^ 2 = 1 - t * (1 - t) * ‖e₁ - e₀‖ ^ 2 := by
  have h0' : Complex.normSq e₀ = 1 := by rw [Complex.normSq_eq_norm_sq, h0]; norm_num
  have h1' : Complex.normSq e₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h1]; norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at h0' h1' ⊢
  linear_combination (1 - t) * h0' + t * h1'

private lemma eq_chord_param_of_cross2_eq_zero {e₀ e₁ u : ℂ} (hne : e₀ ≠ e₁)
    (hcr : TauCeti.cross2 (e₁ - e₀) (u - e₀) = 0) :
    u = e₀ + (((u - e₀).re * (e₁ - e₀).re + (u - e₀).im * (e₁ - e₀).im) /
      Complex.normSq (e₁ - e₀)) • (e₁ - e₀) := by
  have hd_ns : 0 < Complex.normSq (e₁ - e₀) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm)
  set t := ((u - e₀).re * (e₁ - e₀).re + (u - e₀).im * (e₁ - e₀).im) / Complex.normSq (e₁ - e₀)
  have hre : (u - e₀).re = t * (e₁ - e₀).re := by
    dsimp [t]; rw [div_mul_eq_mul_div, eq_div_iff hd_ns.ne', Complex.normSq_apply]
    simp only [TauCeti.cross2_def, Complex.sub_re, Complex.sub_im] at hcr ⊢
    linear_combination -(e₁.im - e₀.im) * hcr
  have him : (u - e₀).im = t * (e₁ - e₀).im := by
    dsimp [t]; rw [div_mul_eq_mul_div, eq_div_iff hd_ns.ne', Complex.normSq_apply]
    simp only [TauCeti.cross2_def, Complex.sub_re, Complex.sub_im] at hcr ⊢
    linear_combination (e₁.re - e₀.re) * hcr
  apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [show (u - e₀).re = u.re - e₀.re from rfl]
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    linarith [show (u - e₀).im = u.im - e₀.im from rfl]

private lemma mem_openSegment_iff_cross2_eq_zero_of_norm_eq_one {e₀ e₁ u : ℂ}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (hne : e₀ ≠ e₁) (hu : ‖u‖ < 1) :
    u ∈ openSegment ℝ e₀ e₁ ↔ TauCeti.cross2 (e₁ - e₀) (u - e₀) = 0 := by
  constructor
  · rintro ⟨a, b, -, -, hab, rfl⟩
    rw [show a • e₀ + b • e₁ - e₀ = b • (e₁ - e₀) by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel]
    simp only [TauCeti.cross2_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
  · intro hcr
    set t := ((u - e₀).re * (e₁ - e₀).re + (u - e₀).im * (e₁ - e₀).im) / Complex.normSq (e₁ - e₀)
    have hu_eq : u = e₀ + t • (e₁ - e₀) := eq_chord_param_of_cross2_eq_zero hne hcr
    have hnorm := norm_sq_chord_param h0 h1 t
    rw [← hu_eq] at hnorm
    have hdn : 0 < ‖e₁ - e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    have hprod : 0 < t * (1 - t) := by nlinarith [norm_nonneg u]
    refine ⟨1 - t, t, sub_pos.mpr (by nlinarith), by nlinarith, sub_add_cancel 1 t, ?_⟩
    rw [hu_eq, sub_smul, one_smul, smul_sub]; ring

/-- **Hyperbolic geodesics are Euclidean straight chords in the Klein disk**: for every
`g : PSL(2, ℝ)`, `kleinHomeomorph` maps `Set.range (geodesicLine g)` onto the open Euclidean chord
between `cayleyBoundary (g • 0)` and `cayleyBoundary (g • ∞)`. -/
theorem image_kleinHomeomorph_range_geodesicLine (g : PSL(2, ℝ)) :
    (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' Set.range (geodesicLine g) =
      openSegment ℝ (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
        (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) := by
  set e₀ : ℂ := (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
  set e₁ : ℂ := (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)
  have hne : e₀ ≠ e₁ := fun h ↦ OnePoint.coe_ne_infty 0
    (by simpa using congrArg (g⁻¹ • ·) (cayleyBoundary.injective (Circle.coe_injective h)))
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_openSegment_iff_cross2_eq_zero_of_norm_eq_one (by simp [e₀]) (by simp [e₁]) hne
      (mem_ball_zero_iff.mp (kleinHomeomorph z).2)).mpr
      ((mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero g z).mp hz)
  · intro hu
    have hu_ball : u ∈ ball (0 : ℂ) 1 := by
      rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
      rw [mem_ball_zero_iff]
      have hsq := norm_sq_chord_param (e₀ := e₀) (e₁ := e₁) (by simp [e₀]) (by simp [e₁]) b
      have heq : a • e₀ + b • e₁ = e₀ + b • (e₁ - e₀) := by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      have hdn : 0 < ‖e₁ - e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
      have hsq_lt : ‖e₀ + b • (e₁ - e₀)‖ ^ 2 < 1 := by
        rw [hsq, show 1 - b = a by linarith]; nlinarith [mul_pos hb ha]
      nlinarith [norm_nonneg (e₀ + b • (e₁ - e₀))]
    refine ⟨kleinHomeomorph.symm ⟨u, hu_ball⟩, ?_,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u, hu_ball⟩)⟩
    rw [mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u, hu_ball⟩)]
    exact (mem_openSegment_iff_cross2_eq_zero_of_norm_eq_one (by simp [e₀]) (by simp [e₁]) hne
      (mem_ball_zero_iff.mp hu_ball)).mp hu

/-- **Left hyperbolic half-planes are Euclidean open half-disks in the Klein disk**. -/
theorem image_kleinHomeomorph_leftHalfPlane (g : PSL(2, ℝ)) :
    (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' leftHalfPlane g =
      {u ∈ ball (0 : ℂ) 1 |
        0 < TauCeti.cross2
          ((cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) -
            (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
          (u - (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ))} := by
  ext u
  refine ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨(kleinHomeomorph z).2,
      (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos g z).mp hz⟩,
    fun ⟨hu, hpos⟩ ↦ ⟨kleinHomeomorph.symm ⟨u, hu⟩, ?_,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u, hu⟩)⟩⟩
  rwa [mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos,
    congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u, hu⟩)]

/-- **Right hyperbolic half-planes are Euclidean open half-disks in the Klein disk**. -/
theorem image_kleinHomeomorph_rightHalfPlane (g : PSL(2, ℝ)) :
    (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' rightHalfPlane g =
      {u ∈ ball (0 : ℂ) 1 |
        TauCeti.cross2
          ((cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) -
            (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ))
          (u - (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) < 0} := by
  ext u
  refine ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨(kleinHomeomorph z).2,
      (mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg g z).mp hz⟩,
    fun ⟨hu, hneg⟩ ↦ ⟨kleinHomeomorph.symm ⟨u, hu⟩, ?_,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u, hu⟩)⟩⟩
  rwa [mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg,
    congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u, hu⟩)]

/-- Forward ideal limit of `kleinHomeomorph (geodesicLine g t)` as `t → +∞`. -/
theorem tendsto_kleinHomeomorph_geodesicLine_atTop (g : PSL(2, ℝ)) :
    Tendsto (fun t : ℝ ↦ (kleinHomeomorph (geodesicLine g t) : ℂ)) atTop
      (𝓝 (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)) := by
  have h1 : Tendsto (fun t : ℝ ↦ discCoordinate UpperHalfPlane.I (geodesicLine (1 : PSL(2, ℝ)) t))
      atTop (𝓝 (cayleyBoundary (∞ : OnePoint ℝ) : ℂ)) := by
    have he : Tendsto (fun s : ℝ ↦ Real.exp (-2 * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    have hform : (fun s : ℝ ↦ Real.tanh s) =
        fun s ↦ (1 - Real.exp (-2 * s)) / (1 + Real.exp (-2 * s)) := by
      funext s; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
      rw [show Real.exp (-s) = Real.exp s * Real.exp (-2 * s) by
        rw [← Real.exp_add]; congr 1; ring]
      field_simp [hpos]
    have htanh : Tendsto (fun t : ℝ ↦ Real.tanh (t / 2)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun s : ℝ ↦ Real.tanh s) atTop (𝓝 1) := by
        rw [hform]
        have h := (tendsto_const_nhds (x := (1 : ℝ)).sub he).div
          (tendsto_const_nhds (x := (1 : ℝ)).add he) (by norm_num : (1 : ℝ) + 0 ≠ 0)
        refine (h.congr fun _ ↦ rfl).trans ?_
        norm_num
      exact hlim.comp (tendsto_id.atTop_div_const zero_lt_two)
    simpa only [Function.comp_def, discCoordinate_I_geodesicLine_one, cayleyBoundary_infty,
      Circle.coe_one, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp htanh
  have hg : Tendsto (fun t : ℝ ↦ discCoordinate UpperHalfPlane.I (geodesicLine g t)) atTop
      (𝓝 (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)) := by
    simpa only [smul_geodesicLine, mul_one] using tendsto_discCoordinate_I_smul g h1
  have hpk : Continuous poincareToKleinFun := by
    have hden : Continuous (fun w : ℂ ↦ (1 : ℝ) + ‖w‖ ^ 2) :=
      continuous_const.add (continuous_norm.pow 2)
    exact (continuous_const.div hden fun _ ↦ by positivity).smul continuous_id
  have hfix : poincareToKleinFun (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) =
      (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) := by
    rw [poincareToKleinFun_def, Circle.norm_coe]; norm_num
  simpa only [Function.comp_def, kleinHomeomorph_apply, hfix] using hpk.continuousAt.tendsto.comp hg

/-- Backward ideal limit of `kleinHomeomorph (geodesicLine g t)` as `t → -∞`. -/
theorem tendsto_kleinHomeomorph_geodesicLine_atBot (g : PSL(2, ℝ)) :
    Tendsto (fun t : ℝ ↦ (kleinHomeomorph (geodesicLine g t) : ℂ)) atBot
      (𝓝 (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)) := by
  have h := (tendsto_kleinHomeomorph_geodesicLine_atTop (g * pslS)).comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, geodesicLine_mul_pslS, neg_neg, mul_smul, pslS_smul_infty] using h

private lemma chord_param_strictMono (g : PSL(2, ℝ)) :
    let e₀ : ℂ := (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
    let e₁ : ℂ := (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)
    let τ : ℝ → ℝ := fun s ↦
      (((kleinHomeomorph (geodesicLine g s) : ℂ) - e₀).re * (e₁ - e₀).re +
        ((kleinHomeomorph (geodesicLine g s) : ℂ) - e₀).im * (e₁ - e₀).im) /
      Complex.normSq (e₁ - e₀)
    StrictMono τ ∧
      (∀ s, (kleinHomeomorph (geodesicLine g s) : ℂ) = e₀ + τ s • (e₁ - e₀)) ∧
      (∀ s, τ s < 1) ∧ Tendsto τ atTop (𝓝 1) := by
  intro e₀ e₁ τ
  have hne : e₀ ≠ e₁ := fun h ↦ OnePoint.coe_ne_infty 0
    (by simpa using congrArg (g⁻¹ • ·) (cayleyBoundary.injective (Circle.coe_injective h)))
  have hd_ns : 0 < Complex.normSq (e₁ - e₀) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hformula : ∀ s : ℝ, (kleinHomeomorph (geodesicLine g s) : ℂ) = e₀ + τ s • (e₁ - e₀) :=
    fun s ↦ eq_chord_param_of_cross2_eq_zero hne
      ((mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero g _).mp ⟨s, rfl⟩)
  have hlt1 : ∀ s : ℝ, τ s < 1 := fun s ↦ by
    have hnorm := norm_sq_chord_param (e₀ := e₀) (e₁ := e₁) (by simp [e₀]) (by simp [e₁]) (τ s)
    rw [← hformula s] at hnorm
    have hball : ‖(kleinHomeomorph (geodesicLine g s) : ℂ)‖ < 1 :=
      mem_ball_zero_iff.mp (kleinHomeomorph _).2
    have hdn : 0 < ‖e₁ - e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    have hprod : 0 < τ s * (1 - τ s) := by
      nlinarith [norm_nonneg (kleinHomeomorph (geodesicLine g s) : ℂ)]
    nlinarith
  have hproj_cont : Continuous (fun u : ℂ ↦
      ((u - e₀).re * (e₁ - e₀).re + (u - e₀).im * (e₁ - e₀).im) / Complex.normSq (e₁ - e₀)) := by
    fun_prop
  have hτ_cont : Continuous τ := hproj_cont.comp (continuous_subtype_val.comp
    (kleinHomeomorph.continuous.comp (isometry_geodesicLine g).continuous))
  have hτ_inj : Function.Injective τ := fun s₁ s₂ hs ↦ geodesicLine_injective g <|
    kleinHomeomorph.injective <| Subtype.ext (by rw [hformula s₁, hformula s₂, hs])
  have htop : Tendsto τ atTop (𝓝 1) := by
    have h1 := hproj_cont.continuousAt.tendsto.comp (tendsto_kleinHomeomorph_geodesicLine_atTop g)
    have hval : ((e₁ - e₀).re * (e₁ - e₀).re + (e₁ - e₀).im * (e₁ - e₀).im) /
        Complex.normSq (e₁ - e₀) = 1 := by
      rw [← Complex.normSq_apply, div_self hd_ns.ne']
    rw [← hval]
    exact h1
  have hmono : StrictMono τ := fun s₁ s₂ hlt ↦ by
    by_contra hge
    have hlt' : τ s₂ < τ s₁ := lt_of_le_of_ne (not_lt.mp hge) (hτ_inj.ne hlt.ne')
    obtain ⟨s₃, hs₃, hs₂₃⟩ := (((tendsto_order.mp htop).1 (τ s₁) (hlt1 s₁)).and
      (eventually_gt_atTop s₂)).exists
    obtain ⟨s', hs', hs'eq⟩ := intermediate_value_Icc hs₂₃.le hτ_cont.continuousOn
      ⟨hlt'.le, hs₃.le⟩
    exact absurd (hτ_inj hs'eq) (by linarith [hs'.1])
  exact ⟨hmono, hformula, hlt1, htop⟩

/-- **Hyperbolic geodesic segments are Euclidean segments in the Klein disk**. -/
theorem image_kleinHomeomorph_geodesicSegment (z₁ z₂ : ℍ) :
    (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' geodesicSegment z₁ z₂ =
      segment ℝ (kleinHomeomorph z₁ : ℂ) (kleinHomeomorph z₂ : ℂ) := by
  by_cases h : z₁ = z₂
  · subst h; rw [geodesicSegment_self, Set.image_singleton, segment_same]
  · set g := geodesicBetween z₁ z₂
    set d := dist z₁ z₂
    obtain ⟨hmono, hform, -, -⟩ := chord_param_strictMono g
    set e₀ : ℂ := (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
    set e₁ : ℂ := (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)
    set τ : ℝ → ℝ := fun s ↦
      (((kleinHomeomorph (geodesicLine g s) : ℂ) - e₀).re * (e₁ - e₀).re +
        ((kleinHomeomorph (geodesicLine g s) : ℂ) - e₀).im * (e₁ - e₀).im) /
      Complex.normSq (e₁ - e₀)
    have hτ_cont : Continuous τ := by
      have : Continuous (fun s : ℝ ↦ (kleinHomeomorph (geodesicLine g s) : ℂ)) :=
        continuous_subtype_val.comp
          (kleinHomeomorph.continuous.comp (isometry_geodesicLine g).continuous)
      fun_prop
    have hz1 : geodesicLine g 0 = z₁ := geodesicLine_geodesicBetween_zero z₁ z₂
    have hz2 : geodesicLine g d = z₂ := geodesicLine_geodesicBetween_dist z₁ z₂
    have hseg_def : geodesicSegment z₁ z₂ = geodesicLine g '' Icc 0 d := by
      ext z; simp only [mem_geodesicSegment_iff, Set.mem_image]
      exact ⟨fun ⟨s, hs, hsz⟩ ↦ ⟨s, hs, hsz⟩, fun ⟨s, hs, hsz⟩ ↦ ⟨s, hs, hsz⟩⟩
    have hτ_im : τ '' Icc 0 d = Icc (τ 0) (τ d) := Subset.antisymm
      (by rintro _ ⟨s, ⟨hs0, hsd⟩, rfl⟩; exact ⟨hmono.monotone hs0, hmono.monotone hsd⟩)
      (intermediate_value_Icc dist_nonneg hτ_cont.continuousOn)
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hseg_def ▸ hz
      have hτs : τ s ∈ Icc (τ 0) (τ d) := hτ_im ▸ ⟨s, hs, rfl⟩
      have h0d : 0 < τ d - τ 0 := sub_pos.mpr (hmono (dist_pos.mpr h))
      set lam := (τ s - τ 0) / (τ d - τ 0)
      refine ⟨1 - lam, lam, sub_nonneg.mpr ((div_le_one h0d).mpr (by linarith [hτs.2])),
        div_nonneg (sub_nonneg.mpr hτs.1) h0d.le, sub_add_cancel 1 lam, ?_⟩
      dsimp only
      rw [← hz1, ← hz2, hform 0, hform d, hform s]
      have hcomb : (1 - lam) * τ 0 + lam * τ d = τ s := by
        dsimp [lam]; field_simp [h0d.ne']; ring
      calc (1 - lam) • (e₀ + τ 0 • (e₁ - e₀)) + lam • (e₀ + τ d • (e₁ - e₀))
          = ((1 - lam) + lam) • e₀ + ((1 - lam) * τ 0 + lam * τ d) • (e₁ - e₀) := by
              rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
        _ = e₀ + τ s • (e₁ - e₀) := by rw [sub_add_cancel, one_smul, hcomb]
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have h0d : τ 0 ≤ τ d := hmono.monotone dist_nonneg
      have hval : a * τ 0 + b * τ d ∈ τ '' Icc 0 d := by
        rw [hτ_im]
        refine ⟨?_, ?_⟩
        · have h1 : a * τ 0 + b * τ d - τ 0 = b * (τ d - τ 0) := by linear_combination τ 0 * hab
          linarith [mul_nonneg hb (sub_nonneg.mpr h0d)]
        · have h2 : τ d - (a * τ 0 + b * τ d) = a * (τ d - τ 0) := by linear_combination -τ d * hab
          linarith [mul_nonneg ha (sub_nonneg.mpr h0d)]
      obtain ⟨s, hs, hτs⟩ := hval
      refine ⟨geodesicLine g s, hseg_def ▸ ⟨s, hs, rfl⟩, ?_⟩
      dsimp only
      rw [← hz1, ← hz2, hform 0, hform d, hform s]
      calc e₀ + τ s • (e₁ - e₀)
          = (a + b) • e₀ + (a * τ 0 + b * τ d) • (e₁ - e₀) := by rw [hab, one_smul, hτs]
        _ = a • (e₀ + τ 0 • (e₁ - e₀)) + b • (e₀ + τ d • (e₁ - e₀)) := by
              rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel

/-- **Hyperbolic open rays are Euclidean open segments to the ideal endpoint in the Klein disk**. -/
theorem image_kleinHomeomorph_geodesicRay (g : PSL(2, ℝ)) :
    (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' (geodesicLine g '' Ioi 0) =
      openSegment ℝ (kleinHomeomorph (geodesicLine g 0) : ℂ)
        (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ) := by
  obtain ⟨hmono, hform, hlt1, htop⟩ := chord_param_strictMono g
  set e₀ : ℂ := (cayleyBoundary (g • ((0 : ℝ) : OnePoint ℝ)) : ℂ)
  set e₁ : ℂ := (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)
  set τ : ℝ → ℝ := fun s ↦
    (((kleinHomeomorph (geodesicLine g s) : ℂ) - e₀).re * (e₁ - e₀).re +
      ((kleinHomeomorph (geodesicLine g s) : ℂ) - e₀).im * (e₁ - e₀).im) /
    Complex.normSq (e₁ - e₀)
  have hτ_cont : Continuous τ := by
    have : Continuous (fun s : ℝ ↦ (kleinHomeomorph (geodesicLine g s) : ℂ)) :=
      continuous_subtype_val.comp
        (kleinHomeomorph.continuous.comp (isometry_geodesicLine g).continuous)
    fun_prop
  have hτ_im : τ '' Ioi 0 = Ioo (τ 0) 1 := Subset.antisymm
    (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hmono hs, hlt1 s⟩)
    fun y ⟨hy0, hy1⟩ ↦ by
      obtain ⟨M, hM, hMpos⟩ :=
        (((tendsto_order.mp htop).1 y hy1).and (eventually_gt_atTop 0)).exists
      obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hMpos.le hτ_cont.continuousOn ⟨hy0.le, hM.le⟩
      exact ⟨s, lt_of_le_of_ne hs.1 (fun h0 ↦ by subst h0; linarith), hsy⟩
  have h0lt1 : 0 < 1 - τ 0 := sub_pos.mpr (hlt1 0)
  ext u
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hτs : τ s ∈ Ioo (τ 0) 1 := hτ_im ▸ ⟨s, hs, rfl⟩
    set lam := (τ s - τ 0) / (1 - τ 0)
    refine ⟨1 - lam, lam, sub_pos.mpr ((div_lt_one h0lt1).mpr (by linarith [hτs.2])),
      div_pos (sub_pos.mpr hτs.1) h0lt1, sub_add_cancel 1 lam, ?_⟩
    dsimp only
    rw [hform 0, hform s]
    have hcomb : (1 - lam) * τ 0 + lam = τ s := by dsimp [lam]; field_simp [h0lt1.ne']; ring
    calc (1 - lam) • (e₀ + τ 0 • (e₁ - e₀)) + lam • e₁
        = (1 - lam) • (e₀ + τ 0 • (e₁ - e₀)) + lam • (e₀ + (1 : ℝ) • (e₁ - e₀)) := by
            rw [one_smul, add_sub_cancel]
      _ = ((1 - lam) + lam) • e₀ + ((1 - lam) * τ 0 + lam) • (e₁ - e₀) := by
            rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul, mul_one]; abel
      _ = e₀ + τ s • (e₁ - e₀) := by rw [sub_add_cancel, one_smul, hcomb]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have hval : a * τ 0 + b ∈ τ '' Ioi 0 := hτ_im ▸ ⟨by nlinarith, by nlinarith⟩
    obtain ⟨s, hs, hτs⟩ := hval
    refine ⟨geodesicLine g s, ⟨s, hs, rfl⟩, ?_⟩
    dsimp only
    rw [hform 0, hform s]
    calc e₀ + τ s • (e₁ - e₀)
        = (a + b) • e₀ + (a * τ 0 + b * 1) • (e₁ - e₀) := by rw [hab, one_smul, mul_one, hτs]
      _ = a • (e₀ + τ 0 • (e₁ - e₀)) + b • (e₀ + (1 : ℝ) • (e₁ - e₀)) := by
            rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]; abel
      _ = a • (e₀ + τ 0 • (e₁ - e₀)) + b • e₁ := by rw [one_smul, add_sub_cancel]

/-- **Hyperbolic closed rays** `[0, ∞)` map to the half-open Euclidean ray from
`kleinHomeomorph (geodesicLine g 0)` toward `cayleyBoundary (g • ∞)`. -/
theorem image_kleinHomeomorph_geodesicRay_Ici (g : PSL(2, ℝ)) :
    (fun z : ℍ ↦ (kleinHomeomorph z : ℂ)) '' (geodesicLine g '' Ici 0) =
      insert (kleinHomeomorph (geodesicLine g 0) : ℂ)
        (openSegment ℝ (kleinHomeomorph (geodesicLine g 0) : ℂ)
          (cayleyBoundary (g • (∞ : OnePoint ℝ)) : ℂ)) := by
  have hsplit : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext t; simp [le_iff_eq_or_lt, eq_comm]
  rw [hsplit, Set.image_insert_eq, Set.image_insert_eq, image_kleinHomeomorph_geodesicRay]

private lemma dist_le_max_of_mem_geodesicSegment (z z₁ z₂ w : ℍ)
    (hw : w ∈ geodesicSegment z₁ z₂) :
    dist w z ≤ max (dist z₁ z) (dist z₂ z) := by
  by_cases h12 : z₁ = z₂
  · subst h12; rw [geodesicSegment_self, Set.mem_singleton_iff] at hw
    subst hw; exact le_max_left _ _
  · set g := geodesicBetween z₁ z₂
    set d := dist z₁ z₂
    obtain ⟨s, ⟨hs0, hsd⟩, rfl⟩ := (mem_geodesicSegment_iff z₁ z₂ w).mp hw
    rcases hp : (fermiCoord g).symm z with ⟨t₀, r₀⟩
    have hz : fermiCoord g (t₀, r₀) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    have hcosh : ∀ u : ℝ,
        Real.cosh (dist (geodesicLine g u) z) = Real.cosh (t₀ - u) * Real.cosh r₀ := fun u ↦ by
      rw [dist_comm, ← hz, cosh_dist_fermiCoord_geodesicLine]
    have habs : |t₀ - s| ≤ max |t₀ - 0| |t₀ - d| := by
      rcases le_total s t₀ with hst | hts
      · exact le_max_of_le_left (by
          rw [abs_of_nonneg (sub_nonneg.mpr hst)]
          exact (by linarith : t₀ - s ≤ t₀ - 0).trans (le_abs_self _))
      · exact le_max_of_le_right (by
          rw [abs_of_nonpos (sub_nonpos.mpr hts)]
          exact (by linarith : -(t₀ - s) ≤ -(t₀ - d)).trans (neg_le_abs _))
    have hc_le : Real.cosh (t₀ - s) ≤ max (Real.cosh (t₀ - 0)) (Real.cosh (t₀ - d)) := by
      rcases le_max_iff.mp habs with h1 | h2
      · exact le_max_of_le_left (Real.cosh_le_cosh.mpr h1)
      · exact le_max_of_le_right (Real.cosh_le_cosh.mpr h2)
    have hz1 : geodesicLine g 0 = z₁ := geodesicLine_geodesicBetween_zero z₁ z₂
    have hz2 : geodesicLine g d = z₂ := geodesicLine_geodesicBetween_dist z₁ z₂
    have hle_max : Real.cosh (dist (geodesicLine g s) z) ≤
        max (Real.cosh (dist z₁ z)) (Real.cosh (dist z₂ z)) := by
      rw [← hz1, ← hz2, hcosh s, hcosh 0, hcosh d, ← max_mul_of_nonneg _ _ (Real.cosh_pos r₀).le]
      exact mul_le_mul_of_nonneg_right hc_le (Real.cosh_pos r₀).le
    rcases le_max_iff.mp hle_max with h1 | h2
    · exact le_max_of_le_left (by simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp h1)
    · exact le_max_of_le_right (by simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp h2)

/-- **Hyperbolic closed balls are convex in the Klein disk**. -/
theorem convex_image_kleinHomeomorph_closedBall (z : ℍ) (r : ℝ) :
    Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) '' closedBall z r) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ u hu
  rw [← image_kleinHomeomorph_geodesicSegment] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  exact ⟨w, (dist_le_max_of_mem_geodesicSegment z z₁ z₂ w hw).trans (max_le hz₁ hz₂), rfl⟩

/-- **Hyperbolic open balls are convex in the Klein disk**. -/
theorem convex_image_kleinHomeomorph_ball (z : ℍ) (r : ℝ) :
    Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) '' ball z r) := by
  rw [convex_iff_segment_subset]
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ u hu
  rw [← image_kleinHomeomorph_geodesicSegment] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  exact ⟨w, (dist_le_max_of_mem_geodesicSegment z z₁ z₂ w hw).trans_lt (max_lt hz₁ hz₂), rfl⟩

end KleinGeometry

/-! ### 3. Bounded-Displacement Ideal Boundary Extension -/

section BoundedDisplacementExtension

/-- **Cocompact equivariant bounded displacement**: any homeomorphism `f : ℍ ≃ₜ ℍ` equivariant
under a cocompact subgroup `Γ ≤ PSL(2, ℝ)` moves points by a uniformly bounded hyperbolic distance.
-/
theorem exists_bound_dist_of_equivariant_cocompact (Γ : Subgroup PSL(2, ℝ))
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    (f : ℍ ≃ₜ ℍ) (hf : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z) :
    ∃ M : ℝ, ∀ z : ℍ, dist z (f z) ≤ M := by
  let φ : MulAction.orbitRel.Quotient Γ ℍ → ℝ :=
    Quotient.lift (fun z : ℍ ↦ dist z (f z)) fun _ z₂ ⟨γ, h⟩ ↦ by
      subst h
      change dist (γ • z₂) (f (γ • z₂)) = dist z₂ (f z₂)
      rw [hf γ z₂, Subgroup.smul_def, Subgroup.smul_def, (isometry_smul ℍ (γ : PSL(2, ℝ))).dist_eq]
  have hφ_cont : Continuous φ :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_id.dist f.continuous)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ_cont.continuousOn
  refine ⟨M, fun z ↦ ?_⟩
  have h : |dist z (f z)| ≤ M := by
    simpa [Real.norm_eq_abs, φ] using hM (Quotient.mk (MulAction.orbitRel Γ ℍ) z) trivial
  rwa [abs_of_nonneg dist_nonneg] at h

private lemma tendsto_klein_sub_zero_of_bounded_dist {f : ℍ ≃ₜ ℍ} {M : ℝ}
    (hM : ∀ z : ℍ, dist z (f z) ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℍ, 1 - δ < ‖(kleinHomeomorph z : ℂ)‖ →
      ‖(kleinHomeomorph (f z) : ℂ) - (kleinHomeomorph z : ℂ)‖ < ε := by
  have hunif : UniformContinuous poincareToKlein :=
    CompactSpace.uniformContinuous_of_continuous poincareToKlein.continuous
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  have hM0 : 0 ≤ M := dist_nonneg.trans (hM UpperHalfPlane.I)
  set C : ℝ := Real.sinh (M / 2) + 1
  have hC : 0 < C := by positivity
  set δ : ℝ := min (1 / 2) ((η / C) ^ 4 / 8)
  refine ⟨δ, lt_min (by norm_num) (by positivity), fun z hz ↦ ?_⟩
  set w₁ : closedBall (0 : ℂ) 1 := ⟨discCoordinate UpperHalfPlane.I z,
    mem_closedBall_zero_iff.mpr (norm_discCoordinate_lt_one _ _).le⟩
  set w₂ : closedBall (0 : ℂ) 1 := ⟨discCoordinate UpperHalfPlane.I (f z),
    mem_closedBall_zero_iff.mpr (norm_discCoordinate_lt_one _ _).le⟩
  suffices hdist : dist w₂ w₁ < η by
    simpa [Subtype.dist_eq, Complex.dist_eq, kleinHomeomorph_apply] using hη_unif hdist
  rw [Subtype.dist_eq, Complex.dist_eq, norm_discCoordinate_I_sub]
  have hsinh : Real.sinh (dist (f z) z / 2) ≤ C := by
    rw [dist_comm]
    exact (Real.sinh_le_sinh.mpr (div_le_div_of_nonneg_right (hM z) zero_le_two)).trans
      (by dsimp [C]; linarith)
  have hstep1 : Real.sinh (dist (f z) z / 2) /
      (Real.cosh (dist (f z) UpperHalfPlane.I / 2) * Real.cosh (dist z UpperHalfPlane.I / 2)) ≤
      C / Real.cosh (dist z UpperHalfPlane.I / 2) :=
    div_le_div₀ hC.le hsinh (Real.cosh_pos _)
      (le_mul_of_one_le_left (Real.cosh_pos _).le (Real.one_le_cosh _))
  have hnorm_w1 : ‖(w₁ : ℂ)‖ = Real.tanh (dist z UpperHalfPlane.I / 2) := by
    change ‖discCoordinate UpperHalfPlane.I z‖ = _; rw [norm_discCoordinate, dist_comm]
  have h1_sub_w1 : 1 - ‖(w₁ : ℂ)‖ ^ 2 = (Real.cosh (dist z UpperHalfPlane.I / 2))⁻¹ ^ 2 := by
    rw [hnorm_w1, Real.tanh_eq_sinh_div_cosh]
    have hc : Real.cosh (dist z UpperHalfPlane.I / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hsq := Real.cosh_sq_sub_sinh_sq (dist z UpperHalfPlane.I / 2)
    field_simp [hc]; linarith
  have hklein_sq : 1 - ‖(kleinHomeomorph z : ℂ)‖ ^ 2 =
      ((1 - ‖(w₁ : ℂ)‖ ^ 2) / (1 + ‖(w₁ : ℂ)‖ ^ 2)) ^ 2 := by
    rw [kleinHomeomorph_apply, norm_poincareToKleinFun]
    have hden : (1 : ℝ) + ‖(w₁ : ℂ)‖ ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hklein_lt : 1 - ‖(kleinHomeomorph z : ℂ)‖ ^ 2 < 2 * δ := by
    have hkz_le : ‖(kleinHomeomorph z : ℂ)‖ ≤ 1 := (mem_ball_zero_iff.mp (kleinHomeomorph z).2).le
    have hδ_lt : δ ≤ 1 / 2 := min_le_left _ _
    nlinarith [norm_nonneg (kleinHomeomorph z : ℂ)]
  have hw1_le2 : 1 + ‖(w₁ : ℂ)‖ ^ 2 ≤ 2 := by
    have := (norm_discCoordinate_lt_one UpperHalfPlane.I z).le; nlinarith [norm_nonneg (w₁ : ℂ)]
  have h1w_nn : 0 ≤ 1 - ‖(w₁ : ℂ)‖ ^ 2 := by
    have := (norm_discCoordinate_lt_one UpperHalfPlane.I z).le; nlinarith [norm_nonneg (w₁ : ℂ)]
  have hinv_cosh_sq : (Real.cosh (dist z UpperHalfPlane.I / 2))⁻¹ ^ 2 ≤
      2 * Real.sqrt (1 - ‖(kleinHomeomorph z : ℂ)‖ ^ 2) := by
    rw [← h1_sub_w1, hklein_sq, Real.sqrt_sq (div_nonneg h1w_nn (by positivity)),
      mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖(w₁ : ℂ)‖ ^ 2)]
    nlinarith
  have hsqrt_lt : Real.sqrt (1 - ‖(kleinHomeomorph z : ℂ)‖ ^ 2) < (η / C) ^ 2 / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hδ2 : δ ≤ (η / C) ^ 4 / 8 := min_le_right _ _
    have hpow : ((η / C) ^ 2 / 2) ^ 2 = (η / C) ^ 4 / 4 := by ring
    linarith
  have hinv_cosh_lt : (Real.cosh (dist z UpperHalfPlane.I / 2))⁻¹ < η / C := by
    nlinarith [hinv_cosh_sq, hsqrt_lt,
      inv_pos.mpr (Real.cosh_pos (dist z UpperHalfPlane.I / 2)), div_pos hη hC]
  calc Real.sinh (dist (f z) z / 2) /
          (Real.cosh (dist (f z) UpperHalfPlane.I / 2) * Real.cosh (dist z UpperHalfPlane.I / 2))
      ≤ C / Real.cosh (dist z UpperHalfPlane.I / 2) := hstep1
    _ = C * (Real.cosh (dist z UpperHalfPlane.I / 2))⁻¹ := div_eq_mul_inv _ _
    _ < C * (η / C) := mul_lt_mul_of_pos_left hinv_cosh_lt hC
    _ = η := mul_div_cancel₀ _ hC.ne'

private def kleinClosedExtFun (f : ℍ ≃ₜ ℍ) (u : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 := by
  classical
  exact if hu : (u : ℂ) ∈ ball (0 : ℂ) 1 then
    ⟨kleinHomeomorph (f (kleinHomeomorph.symm ⟨u, hu⟩)),
      ball_subset_closedBall (kleinHomeomorph _).2⟩
  else u

private lemma kleinClosedExtFun_of_mem {f : ℍ ≃ₜ ℍ} {u : closedBall (0 : ℂ) 1}
    (hu : (u : ℂ) ∈ ball (0 : ℂ) 1) :
    kleinClosedExtFun f u = ⟨kleinHomeomorph (f (kleinHomeomorph.symm ⟨u, hu⟩)),
      ball_subset_closedBall (kleinHomeomorph _).2⟩ := by
  classical
  rw [kleinClosedExtFun, dite_eq_left hu]

private lemma kleinClosedExtFun_of_not_mem {f : ℍ ≃ₜ ℍ} {u : closedBall (0 : ℂ) 1}
    (hu : (u : ℂ) ∉ ball (0 : ℂ) 1) : kleinClosedExtFun f u = u := by
  classical
  rw [kleinClosedExtFun, dite_eq_right hu]

private lemma continuous_kleinClosedExtFun {f : ℍ ≃ₜ ℍ} {M : ℝ}
    (hM : ∀ z : ℍ, dist z (f z) ≤ M) : Continuous (kleinClosedExtFun f) := by
  rw [continuous_iff_continuousAt]; intro u₀
  by_cases hu₀ : (u₀ : ℂ) ∈ ball (0 : ℂ) 1
  · let U : Set (closedBall (0 : ℂ) 1) := {u | (u : ℂ) ∈ ball (0 : ℂ) 1}
    have hU_open : IsOpen U := isOpen_ball.preimage continuous_subtype_val
    let g : U → closedBall (0 : ℂ) 1 := fun u ↦
      ⟨kleinHomeomorph (f (kleinHomeomorph.symm ⟨u.1, u.2⟩)),
        ball_subset_closedBall (kleinHomeomorph _).2⟩
    have hg_cont : Continuous g :=
      (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp (f.continuous.comp
        (kleinHomeomorph.symm.continuous.comp ((continuous_subtype_val.comp
          continuous_subtype_val).subtype_mk _))))).subtype_mk _
    have hcontOn : ContinuousOn (kleinClosedExtFun f) U :=
      continuousOn_iff_continuous_domRestrict.mpr
        (hg_cont.congr fun u ↦ (kleinClosedExtFun_of_mem u.2).symm)
    exact hcontOn.continuousAt (hU_open.mem_nhds hu₀)
  · have hu₀_norm : ‖(u₀ : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₀.2)
      (not_lt.mp fun h ↦ hu₀ (mem_ball_zero_iff.mpr h))
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hclose⟩ := tendsto_klein_sub_zero_of_bounded_dist hM (half_pos hε)
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun u hu ↦ ?_⟩
    rw [kleinClosedExtFun_of_not_mem hu₀]
    have hdist_d1 : dist (u : ℂ) (u₀ : ℂ) < δ₁ := lt_of_lt_of_le hu (min_le_left _ _)
    have hdist_eps : dist (u : ℂ) (u₀ : ℂ) < ε / 2 := lt_of_lt_of_le hu (min_le_right _ _)
    by_cases hu_ball : (u : ℂ) ∈ ball (0 : ℂ) 1
    · set z := kleinHomeomorph.symm ⟨u, hu_ball⟩
      have hkz : (kleinHomeomorph z : ℂ) = (u : ℂ) :=
        congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u, hu_ball⟩)
      have hnorm_u : 1 - δ₁ < ‖(kleinHomeomorph z : ℂ)‖ := by
        rw [hkz]
        have htri := abs_norm_sub_norm_le (u₀ : ℂ) (u : ℂ)
        rw [hu₀_norm, ← Complex.dist_eq, dist_comm] at htri
        linarith [(abs_le.mp htri).2]
      have hf_close := hclose z hnorm_u
      rw [hkz] at hf_close
      rw [Subtype.dist_eq, Complex.dist_eq, congrArg Subtype.val (kleinClosedExtFun_of_mem hu_ball)]
      calc ‖(kleinHomeomorph (f z) : ℂ) - (u₀ : ℂ)‖
          = ‖((kleinHomeomorph (f z) : ℂ) - (u : ℂ)) + ((u : ℂ) - (u₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖(kleinHomeomorph (f z) : ℂ) - (u : ℂ)‖ + ‖(u : ℂ) - (u₀ : ℂ)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hf_close (by simpa [Complex.dist_eq] using hdist_eps)
        _ = ε := add_halves ε
    · rw [kleinClosedExtFun_of_not_mem hu_ball]
      exact (lt_of_lt_of_le hu (min_le_right _ _)).trans (half_lt_self hε)

private lemma kleinClosedExtFun_comp_inv (f : ℍ ≃ₜ ℍ) (u : closedBall (0 : ℂ) 1) :
    kleinClosedExtFun f.symm (kleinClosedExtFun f u) = u := by
  by_cases hu : (u : ℂ) ∈ ball (0 : ℂ) 1
  · rw [kleinClosedExtFun_of_mem hu, kleinClosedExtFun_of_mem (kleinHomeomorph _).2]
    apply Subtype.ext
    have heq : (⟨(kleinHomeomorph (f (kleinHomeomorph.symm ⟨u, hu⟩)) : ℂ),
        (kleinHomeomorph _).2⟩ : ball (0 : ℂ) 1) =
        kleinHomeomorph (f (kleinHomeomorph.symm ⟨u, hu⟩)) := Subtype.ext rfl
    change (kleinHomeomorph (f.symm (kleinHomeomorph.symm _)) : ℂ) = (u : ℂ)
    rw [heq, kleinHomeomorph.symm_apply_apply, f.symm_apply_apply, kleinHomeomorph.apply_symm_apply]
  · rw [kleinClosedExtFun_of_not_mem hu, kleinClosedExtFun_of_not_mem hu]

/-- **Closed Klein-disk extension of a bounded-displacement homeomorphism**: any `f : ℍ ≃ₜ ℍ` with
uniformly bounded hyperbolic displacement `dist z (f z) ≤ M` extends continuously to a
self-homeomorphism of `closedBall (0 : ℂ) 1` restricting to
`kleinHomeomorph ∘ f ∘ kleinHomeomorph.symm` on `ball (0 : ℂ) 1` and to `id` on `sphere 0 1`. -/
def kleinClosedExtension (f : ℍ ≃ₜ ℍ) (hM : ∃ M : ℝ, ∀ z : ℍ, dist z (f z) ≤ M) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 where
  toFun := kleinClosedExtFun f
  invFun := kleinClosedExtFun f.symm
  left_inv := kleinClosedExtFun_comp_inv f
  right_inv := kleinClosedExtFun_comp_inv f.symm
  continuous_toFun := continuous_kleinClosedExtFun hM.choose_spec
  continuous_invFun := continuous_kleinClosedExtFun (M := hM.choose) fun z ↦ by
    have h := hM.choose_spec (f.symm z); rwa [f.apply_symm_apply, dist_comm] at h

/-- On the open Klein disk, `kleinClosedExtension f hM` conjugates `f` by `kleinHomeomorph`. -/
theorem kleinClosedExtension_apply_ball (f : ℍ ≃ₜ ℍ)
    (hM : ∃ M : ℝ, ∀ z : ℍ, dist z (f z) ≤ M) (z : ℍ) :
    (kleinClosedExtension f hM ⟨kleinHomeomorph z, ball_subset_closedBall (kleinHomeomorph z).2⟩ :
        ℂ) =
      (kleinHomeomorph (f z) : ℂ) := by
  change (kleinClosedExtFun f
    ⟨kleinHomeomorph z, ball_subset_closedBall (kleinHomeomorph z).2⟩ : ℂ) = _
  rw [kleinClosedExtFun_of_mem (kleinHomeomorph z).2]
  have heq : (⟨(kleinHomeomorph z : ℂ), (kleinHomeomorph z).2⟩ : ball (0 : ℂ) 1) =
      kleinHomeomorph z := Subtype.ext rfl
  change (kleinHomeomorph (f (kleinHomeomorph.symm _)) : ℂ) = _
  rw [heq, kleinHomeomorph.symm_apply_apply]

/-- On the boundary circle `sphere (0 : ℂ) 1`, `kleinClosedExtension f hM` is the identity. -/
theorem kleinClosedExtension_apply_sphere (f : ℍ ≃ₜ ℍ)
    (hM : ∃ M : ℝ, ∀ z : ℍ, dist z (f z) ≤ M) {u : closedBall (0 : ℂ) 1}
    (hu : (u : ℂ) ∈ sphere (0 : ℂ) 1) :
    kleinClosedExtension f hM u = u := by
  have hnb : (u : ℂ) ∉ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hu]; exact lt_irrefl 1
  exact kleinClosedExtFun_of_not_mem hnb

end BoundedDisplacementExtension

end TauCeti.UpperHalfPlane

end
