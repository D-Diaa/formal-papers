module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Reflection
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Triangle.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle

/-!
# Regular Hyperbolic `n`-Gons with Angle Sum `2π`

For every integer `n ≥ 5`, this file constructs an explicit regular compact convex hyperbolic
`n`-gon `regularPolygon hn : CompactConvexPolygon n` centred at `I ∈ ℍ`, with vertices
`(rotation (π / n)) ^ k • geodesicLine 1 r` (`k : Fin n`), equal side lengths, and every interior
angle equal to `2π / n` (so the sum of all `n` interior angles equals `2π`).

The circumradius `regularPolygonRadius hn > 0` is extracted from the right hyperbolic triangle
with interior angles `(π / n, π / n, π / 2)` (`ConvexPolygon.exists_interiorAngle_eq_iff`).
Normalizing the right-angle leg onto the imaginary axis places the hypotenuse along a semicircle
centred at the origin; reflecting across the imaginary axis and rotating yields a regular
hyperbolic `n`-gon whose convexity follows from the explicit formula for `‖rotation θ • (i eʳ)‖²`
as a strictly increasing function of `cos² θ`.

## Main declarations

- `TauCeti.UpperHalfPlane.regularPolygonRadius`: the positive circumradius of the regular
  hyperbolic `n`-gon with interior angles `2π / n`.
- `TauCeti.UpperHalfPlane.regularPolygonRadius_pos`: strict positivity of the circumradius.
- `TauCeti.UpperHalfPlane.regularPolygon`: the regular compact convex hyperbolic `n`-gon.
- `TauCeti.UpperHalfPlane.regularPolygon_vertex_def`,
  `TauCeti.UpperHalfPlane.regularPolygon_smul_vertex`,
  `TauCeti.UpperHalfPlane.regularPolygon_pow_smul_vertex`: vertex formula and rotational symmetry.
- `TauCeti.UpperHalfPlane.regularPolygon_dist_side`: all sides have the same hyperbolic length.
- `TauCeti.UpperHalfPlane.regularPolygon_interiorAngle`: every interior angle equals `2π / n`.
-/

public section

noncomputable section

open Matrix.SpecialLinearGroup (rotation)
open MulAction Set UpperHalfPlane
open scoped MatrixGroups Real

namespace TauCeti.UpperHalfPlane

section Helpers

private theorem pslMk_rotation_add (θ φ : ℝ) :
    (↑(rotation (θ + φ)) : PSL(2, ℝ)) = ↑(rotation θ) * ↑(rotation φ) := by
  rw [Matrix.SpecialLinearGroup.rotation_add, QuotientGroup.mk_mul]

private theorem pslMk_rotation_pi : (↑(rotation π) : PSL(2, ℝ)) = 1 := by
  have h : rotation π = -(1 : SL(2, ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h, Matrix.ProjectiveSpecialLinearGroup.mk_neg, QuotientGroup.mk_one]

private theorem pslMk_rotation_pow (θ : ℝ) (k : ℕ) :
    ((↑(rotation θ) : PSL(2, ℝ)) ^ k) = ↑(rotation (k * θ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← pslMk_rotation_add]; congr 2; push_cast; ring

private theorem pslMk_rotation_zpow (θ : ℝ) (k : ℤ) :
    ((↑(rotation θ) : PSL(2, ℝ)) ^ k) = ↑(rotation (k * θ)) := by
  cases k with
  | ofNat n => simpa using pslMk_rotation_pow θ n
  | negSucc n =>
    rw [zpow_negSucc, pslMk_rotation_pow, ← QuotientGroup.mk_inv,
      Matrix.SpecialLinearGroup.rotation_inv]
    congr 2; push_cast; ring

private theorem pslMk_rotation_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    (↑(rotation (θ + k * π)) : PSL(2, ℝ)) = ↑(rotation θ) := by
  rw [pslMk_rotation_add, ← pslMk_rotation_zpow, pslMk_rotation_pi, one_zpow, mul_one]

private theorem pslConjJ_rotation (θ : ℝ) :
    pslConjJ (↑(rotation θ) : PSL(2, ℝ)) = ↑(rotation (-θ)) := by
  rw [pslConjJ_mk]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem imaginaryAxisReflection_rotation_smul (θ : ℝ) (z : ℍ) :
    imaginaryAxisReflection ((↑(rotation θ) : PSL(2, ℝ)) • z) =
      (↑(rotation (-θ)) : PSL(2, ℝ)) • imaginaryAxisReflection z := by
  rw [imaginaryAxisReflection_apply, imaginaryAxisReflection_apply, J_smul_smul, pslConjJ_rotation]

private theorem imaginaryAxisReflection_geodesicLine_one (r : ℝ) :
    imaginaryAxisReflection (geodesicLine 1 r) = geodesicLine 1 r := by
  rw [imaginaryAxisReflection_apply_eq_self_iff, geodesicLine_one_apply, UpperHalfPlane.mk_re]

private theorem re_rotation_neg_smul_geodesicLine_one_pos {θ r : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < π / 2) (hr : 0 < r) :
    0 < ((↑(rotation (-θ)) : PSL(2, ℝ)) • geodesicLine 1 r).re := by
  have hsign := sign_re_rotation_smul_mk_of_one_lt (-θ) (Real.exp_pos r) (Real.one_lt_exp_iff.2 hr)
  have hprod : Real.sin (-θ) * Real.cos (-θ) < 0 := by
    rw [Real.sin_neg, Real.cos_neg]
    exact mul_neg_of_neg_of_pos
      (neg_lt_zero.2 (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩)
  rw [sign_neg hprod, neg_neg] at hsign
  have hre : ((↑(rotation (-θ)) : PSL(2, ℝ)) • geodesicLine 1 r).re =
      (rotation (-θ) • UpperHalfPlane.mk ⟨0, Real.exp r⟩ (Real.exp_pos r)).re := by
    rw [geodesicLine_one_apply, UpperHalfPlane.pslMk_smul]
  rw [hre]
  exact sign_eq_one_iff.1 hsign

private theorem geodesicLine_one_ne_I {r : ℝ} (hr : 0 < r) :
    geodesicLine 1 r ≠ UpperHalfPlane.I := fun h ↦ by
  have him := congrArg (fun z : ℍ ↦ (z : ℂ).im) h
  rw [geodesicLine_one_apply, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_I, Complex.I_im] at him
  exact hr.ne' ((Real.exp_eq_one_iff r).mp him)

private theorem normSq_rotation_smul_geodesicLine_one (θ r : ℝ) :
    Complex.normSq (((↑(rotation θ) : PSL(2, ℝ)) • geodesicLine 1 r : ℍ) : ℂ) =
      (Real.exp r ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) /
        (Real.exp r ^ 2 * Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
  have hgeod : ((geodesicLine 1 r : ℍ) : ℂ) = Complex.I * Real.exp r := by
    rw [geodesicLine_one_apply, UpperHalfPlane.coe_mk]
    apply Complex.ext <;> simp [Complex.exp_ofReal_re]
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply, hgeod]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self_apply, Complex.ofReal_neg, map_div₀]
  congr 1
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

private theorem normSq_rotation_smul_lt_of_cos_sq_lt {r θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hcos : Real.cos θ₁ ^ 2 < Real.cos θ₂ ^ 2) :
    Complex.normSq (((↑(rotation θ₁) : PSL(2, ℝ)) • geodesicLine 1 r : ℍ) : ℂ) <
      Complex.normSq (((↑(rotation θ₂) : PSL(2, ℝ)) • geodesicLine 1 r : ℍ) : ℂ) := by
  rw [normSq_rotation_smul_geodesicLine_one, normSq_rotation_smul_geodesicLine_one]
  set y : ℝ := Real.exp r
  have hy2 : 1 < y ^ 2 := one_lt_pow₀ (Real.one_lt_exp_iff.2 hr) two_ne_zero
  have hd1 : 0 < y ^ 2 * Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₁, sq_nonneg (Real.sin θ₁)]
  have hd2 : 0 < y ^ 2 * Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₂, sq_nonneg (Real.sin θ₂)]
  rw [div_lt_div_iff₀ hd1 hd2,
    show Real.sin θ₁ ^ 2 = 1 - Real.cos θ₁ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ₁],
    show Real.sin θ₂ ^ 2 = 1 - Real.cos θ₂ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ₂]]
  have hdiff : (y ^ 2 * Real.cos θ₂ ^ 2 + (1 - Real.cos θ₂ ^ 2)) *
      (y ^ 2 * (1 - Real.cos θ₁ ^ 2) + Real.cos θ₁ ^ 2) -
      (y ^ 2 * Real.cos θ₁ ^ 2 + (1 - Real.cos θ₁ ^ 2)) *
      (y ^ 2 * (1 - Real.cos θ₂ ^ 2) + Real.cos θ₂ ^ 2) =
      (y ^ 4 - 1) * (Real.cos θ₂ ^ 2 - Real.cos θ₁ ^ 2) := by ring
  nlinarith [mul_pos (sub_pos.2 (show 1 < y ^ 4 by nlinarith)) (sub_pos.2 hcos)]

private theorem exists_regularPolygon_radius {n : ℕ} (hn : 5 ≤ n) :
    ∃ r : ℝ, 0 < r ∧
      interiorAngle (geodesicLine 1 r) UpperHalfPlane.I
        ((↑(rotation (π / n)) : PSL(2, ℝ)) • geodesicLine 1 r) = π / n := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hαpos : 0 < π / (n : ℝ) := div_pos Real.pi_pos (by linarith)
  have hsum : π / (n : ℝ) + π / (n : ℝ) + π / 2 < π := by
    have h1 : π / (n : ℝ) ≤ π / 5 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hnR
    linarith [Real.pi_pos]
  obtain ⟨P0, h0, h1, h2⟩ := (ConvexPolygon.exists_interiorAngle_eq_iff (α := π / n)
    (β := π / n) (γ := π / 2)).2 ⟨hαpos.le, hαpos.le, by positivity, hsum⟩
  obtain ⟨T, hT⟩ := P0.exists_eq_toConvexPolygon fun i ↦ by
    have hne : P0.interiorAngle i ≠ 0 := by
      fin_cases i
      · exact (h0 ▸ hαpos).ne'
      · exact (h1 ▸ hαpos).ne'
      · exact (h2 ▸ (by positivity : (0 : ℝ) < π / 2)).ne'
    have hnotRight : ¬(P0.vertex i).isRight := fun hr ↦
      hne ((P0.interiorAngle_eq_zero_iff i).2 hr)
    cases hv : P0.vertex i with
    | inl z => exact ⟨z, rfl⟩
    | inr ξ => exact absurd (by simp [hv]) hnotRight
  subst hT
  simp only [CompactConvexPolygon.interiorAngle_toConvexPolygon] at h0 h1 h2
  have h02 : T.vertex 0 ≠ T.vertex 2 := T.vertex_injective.ne (by decide)
  have h01 : T.vertex 0 ≠ T.vertex 1 := T.vertex_injective.ne (by decide)
  have h12 : T.vertex 1 ≠ T.vertex 2 := T.vertex_injective.ne (by decide)
  set g : PSL(2, ℝ) := (geodesicBetween (T.vertex 0) (T.vertex 2))⁻¹
  set d : ℝ := dist (T.vertex 0) (T.vertex 2)
  have hd : 0 < d := dist_pos.2 h02
  set B : ℍ := geodesicLine 1 d with hBdef
  set C : ℍ := g • T.vertex 1
  have hg0 : g • T.vertex 0 = UpperHalfPlane.I := inv_geodesicBetween_smul_left _ _
  have hg2 : g • T.vertex 2 = B := inv_geodesicBetween_smul_right _ _
  have h2left : T.vertex 2 ∈ leftHalfPlane (geodesicBetween (T.vertex 0) (T.vertex 1)) :=
    T.vertex_mem_leftHalfPlane 0 2 (by decide) (by decide)
  have h1right : T.vertex 1 ∈ rightHalfPlane (geodesicBetween (T.vertex 0) (T.vertex 2)) := by
    rw [← leftHalfPlane_geodesicBetween_swap h02]
    exact mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane h12
      (mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane h01 h2left)
  have hCre : 0 < C.re := by simpa only [C, g, mem_rightHalfPlane_iff] using h1right
  have hIC : UpperHalfPlane.I ≠ C := fun h ↦ hCre.ne (by rw [← h, UpperHalfPlane.I_re])
  have hBre : B.re = 0 := by rw [hBdef, geodesicLine_one_apply]; rfl
  have hAngI : interiorAngle UpperHalfPlane.I B C = π / n := by
    have hsub : (0 : Fin 3) - 1 = 2 := by decide
    rw [CompactConvexPolygon.interiorAngle_def, hsub, zero_add] at h0
    simpa only [hg0, hg2] using (interiorAngle_smul g h02 h01).trans h0
  have hAngC : interiorAngle C UpperHalfPlane.I B = π / n := by
    have hadd : (1 : Fin 3) + 1 = 2 := by decide
    rw [CompactConvexPolygon.interiorAngle_def, sub_self, hadd] at h1
    simpa only [hg0, hg2] using (interiorAngle_smul g h01.symm h12).trans h1
  have hAngB : interiorAngle B C UpperHalfPlane.I = π / 2 := by
    have hsub : (2 : Fin 3) - 1 = 1 := by decide
    have hadd : (2 : Fin 3) + 1 = 0 := by decide
    rw [CompactConvexPolygon.interiorAngle_def, hsub, hadd] at h2
    simpa only [hg0, hg2] using (interiorAngle_smul g h12.symm h02.symm).trans h2
  have hccBC : circleCenter B C = 0 := by
    have hBform := interiorAngle_geodesicLine_one_I hd hCre
    rw [← hBdef] at hBform
    have harccos : Real.arccos (circleCenter B C /
        Real.sqrt (Complex.normSq ((B : ℂ) - circleCenter B C))) = π / 2 := by linarith
    have hlt := abs_re_sub_lt_sqrt_normSq B (circleCenter B C)
    rw [hBre, zero_sub, abs_neg] at hlt
    have hs : 0 < Real.sqrt (Complex.normSq ((B : ℂ) - circleCenter B C)) :=
      lt_of_le_of_lt (abs_nonneg _) hlt
    have habs_le :
        |circleCenter B C / Real.sqrt (Complex.normSq ((B : ℂ) - circleCenter B C))| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_one hs]; exact hlt.le
    have hdiv : circleCenter B C /
        Real.sqrt (Complex.normSq ((B : ℂ) - circleCenter B C)) = 0 := by
      have hc := congrArg Real.cos harccos
      rw [Real.cos_arccos (abs_le.1 habs_le).1 (abs_le.1 habs_le).2, Real.cos_pi_div_two] at hc
      exact hc
    exact (div_eq_zero_iff.1 hdiv).resolve_right hs.ne'
  set r : ℝ := dist UpperHalfPlane.I C
  have hr : 0 < r := dist_pos.2 hIC
  obtain ⟨θ, hθ⟩ := exists_geodesicBetween_I_eq_rotation C
  have hC_geod : C = geodesicLine (↑(rotation θ)) r := by
    rw [← hθ, geodesicLine_geodesicBetween_dist]
  have hoAng : orientedAngle UpperHalfPlane.I B C = ((-(π / n) : ℝ) : Real.Angle) := by
    have hCright : C ∈ rightHalfPlane (geodesicBetween UpperHalfPlane.I B) := by
      rw [hBdef, geodesicBetween_I_geodesicLine_one hd, mem_rightHalfPlane_iff, inv_one, one_smul]
      exact hCre
    have hneg : (orientedAngle UpperHalfPlane.I B C).toReal < 0 :=
      Real.Angle.toReal_neg_iff_sign_neg.2 ((orientedAngle_sign_eq_neg_one_iff hIC).2 hCright)
    have habs : |(orientedAngle UpperHalfPlane.I B C).toReal| = π / n := by
      rw [← interiorAngle_eq_abs_toReal_orientedAngle, hAngI]
    rw [abs_of_neg hneg] at habs
    rw [← Real.Angle.coe_toReal (orientedAngle UpperHalfPlane.I B C),
      show (orientedAngle UpperHalfPlane.I B C).toReal = -(π / n) by linarith]
  have hrot_eq : (↑(rotation θ) : PSL(2, ℝ)) = ↑(rotation (-(π / (2 * n)))) := by
    have h2θ : ((2 * θ : ℝ) : Real.Angle) = ((-(π / n) : ℝ) : Real.Angle) := by
      rw [← hoAng, hBdef, hC_geod, orientedAngle_I_geodesicLine_one_rotation hd hr θ]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2θ
    have hdiv2 : 2 * (π / (2 * (n : ℝ))) = π / (n : ℝ) := by ring
    rw [show θ = -(π / (2 * (n : ℝ))) + (k : ℤ) * π by linarith,
      pslMk_rotation_add_int_mul_pi]
  have hC_eq : C = (↑(rotation (-(π / (2 * n)))) : PSL(2, ℝ)) • geodesicLine 1 r := by
    rw [hC_geod, hrot_eq, smul_geodesicLine, mul_one]
  set C' : ℍ := imaginaryAxisReflection C
  have hC'_eq : C' = (↑(rotation (π / (2 * n))) : PSL(2, ℝ)) • geodesicLine 1 r := by
    rw [show C' = imaginaryAxisReflection C from rfl, hC_eq, imaginaryAxisReflection_rotation_smul,
      imaginaryAxisReflection_geodesicLine_one, neg_neg]
  have hC're : C'.re = -C.re := imaginaryAxisReflection_re C
  have hC'im : C'.im = C.im := imaginaryAxisReflection_im C
  have hCC're : C.re ≠ C'.re := by rw [hC're]; linarith
  have hCBre : C.re ≠ B.re := by rw [hBre]; linarith
  have hccCC' : circleCenter C C' = 0 := by
    refine circleCenter_eq_of_normSq_eq hCC're ?_
    simp only [Complex.ofReal_zero, sub_zero, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, hC're, hC'im]
    ring
  have hAngCC' : interiorAngle C UpperHalfPlane.I C' = interiorAngle C UpperHalfPlane.I B := by
    obtain ⟨μ₁, hμ₁, hv₁⟩ := exists_velocity_geodesicBetween_zero_eq hCBre
    obtain ⟨μ₂, hμ₂, hv₂⟩ := exists_velocity_geodesicBetween_zero_eq hCC're
    have hμ₁_pos : 0 < μ₁ := (mul_pos_iff_of_pos_right hCre).1 (by
      simpa only [hBre, zero_sub, mul_neg, neg_lt_zero] using hμ₁)
    have hμ₂_pos : 0 < μ₂ := (mul_pos_iff_of_pos_right (by linarith : 0 < 2 * C.re)).1 (by
      have h : C'.re - C.re = -(2 * C.re) := by rw [hC're]; ring
      rw [h, mul_neg, neg_lt_zero] at hμ₂; exact hμ₂)
    rw [circleCenter_comm, hccBC] at hv₁
    rw [hccCC'] at hv₂
    have hvI : velocity (geodesicBetween C UpperHalfPlane.I) 0 =
        (1 : ℝ) * velocity (geodesicBetween C UpperHalfPlane.I) 0 := by simp
    rw [interiorAngle_eq_angle_of_velocity_eq one_pos hμ₂_pos hvI hv₂,
      interiorAngle_eq_angle_of_velocity_eq one_pos hμ₁_pos hvI hv₁]
  refine ⟨r, hr, ?_⟩
  set Rhalf : PSL(2, ℝ) := ↑(rotation (π / (2 * n)))
  have hRC : Rhalf • C = geodesicLine 1 r := by
    rw [hC_eq, ← mul_smul, ← pslMk_rotation_add, add_neg_cancel,
      Matrix.SpecialLinearGroup.rotation_zero, QuotientGroup.mk_one, one_smul]
  have hRI : Rhalf • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.pslMk_smul, rotation_smul_I]
  have hRC' : Rhalf • C' = (↑(rotation (π / n)) : PSL(2, ℝ)) • geodesicLine 1 r := by
    rw [hC'_eq, ← mul_smul, ← pslMk_rotation_add, show π / (2 * (n : ℝ)) + π / (2 * (n : ℝ)) =
      π / (n : ℝ) by ring]
  have hCC' : C ≠ C' := fun h ↦ hCC're (congrArg UpperHalfPlane.re h)
  rw [← hRC', ← hRC, ← hRI, interiorAngle_smul Rhalf hIC.symm hCC', hAngCC', hAngC]

private def regularRotation (n : ℕ) : PSL(2, ℝ) :=
  ↑(rotation (π / n))

private theorem regularRotation_pow_n {n : ℕ} (hn : n ≠ 0) :
    regularRotation n ^ n = 1 := by
  rw [regularRotation, pslMk_rotation_pow, mul_div_cancel₀ π (Nat.cast_ne_zero.2 hn),
    pslMk_rotation_pi]

private theorem fin_val_one_of_gt {n : ℕ} [NeZero n] (h : 1 < n) : (1 : Fin n).val = 1 := by
  simp [Nat.mod_eq_of_lt h]

private theorem regularRotation_smul_pow {n : ℕ} [NeZero n] (hn : 1 < n) (k : Fin n) (z : ℍ) :
    regularRotation n • (regularRotation n ^ k.val • z) =
      regularRotation n ^ (k + 1 : Fin n).val • z := by
  rw [← mul_smul, ← pow_succ']
  by_cases h : k.val + 1 < n
  · rw [show (k + 1 : Fin n).val = k.val + 1 by
      rw [Fin.val_add, fin_val_one_of_gt hn, Nat.mod_eq_of_lt h]]
  · have hk : k.val + 1 = n := by omega
    rw [hk, show (k + 1 : Fin n).val = 0 by
      rw [Fin.val_add, fin_val_one_of_gt hn, hk, Nat.mod_self],
      regularRotation_pow_n (NeZero.ne n), pow_zero]

private theorem regularRotation_pow_smul_pow {n : ℕ} [NeZero n] (hn : 1 < n) (m : ℕ) (k : Fin n)
    (z : ℍ) :
    regularRotation n ^ m • (regularRotation n ^ k.val • z) =
      regularRotation n ^ (k + Fin.ofNat n m).val • z := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, regularRotation_smul_pow hn]
    congr 2
    have hsucc : Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
      ext; simp [Fin.val_add]
    rw [hsucc, add_assoc]

end Helpers

/-- The circumradius `r > 0` of the regular hyperbolic `n`-gon (`5 ≤ n`) whose interior angles all
equal `2π / n`. -/
def regularPolygonRadius {n : ℕ} (hn : 5 ≤ n) : ℝ :=
  (exists_regularPolygon_radius hn).choose

/-- The circumradius of the regular hyperbolic `n`-gon is strictly positive. -/
theorem regularPolygonRadius_pos {n : ℕ} (hn : 5 ≤ n) : 0 < regularPolygonRadius hn :=
  (exists_regularPolygon_radius hn).choose_spec.1

private theorem regularPolygonRadius_halfAngle {n : ℕ} (hn : 5 ≤ n) :
    interiorAngle (geodesicLine 1 (regularPolygonRadius hn)) UpperHalfPlane.I
      ((↑(rotation (π / n)) : PSL(2, ℝ)) • geodesicLine 1 (regularPolygonRadius hn)) = π / n :=
  (exists_regularPolygon_radius hn).choose_spec.2

private theorem regularVertex_zero_ne_one {n : ℕ} (hn : 5 ≤ n) :
    geodesicLine 1 (regularPolygonRadius hn) ≠
      regularRotation n • geodesicLine 1 (regularPolygonRadius hn) := by
  intro h
  set g : PSL(2, ℝ) := ↑(rotation (-(π / (2 * n))))
  have hre : (g • geodesicLine 1 (regularPolygonRadius hn)).re =
      (g • (regularRotation n • geodesicLine 1 (regularPolygonRadius hn))).re :=
    congrArg (fun z : ℍ ↦ (g • z).re) h
  have hrefl : g • (regularRotation n • geodesicLine 1 (regularPolygonRadius hn)) =
      imaginaryAxisReflection (g • geodesicLine 1 (regularPolygonRadius hn)) := by
    rw [← mul_smul, regularRotation, show g = ↑(rotation (-(π / (2 * n)))) from rfl,
      ← pslMk_rotation_add, imaginaryAxisReflection_rotation_smul,
      imaginaryAxisReflection_geodesicLine_one, neg_neg,
      show -(π / (2 * (n : ℝ))) + π / (n : ℝ) = π / (2 * (n : ℝ)) by ring]
  rw [hrefl, imaginaryAxisReflection_re] at hre
  have hθ1 : π / (2 * (n : ℝ)) < π / 2 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hpos := re_rotation_neg_smul_geodesicLine_one_pos (by positivity) hθ1
    (regularPolygonRadius_pos hn)
  linarith

private theorem regularVertex_mem_leftHalfPlane_zero {n : ℕ} [NeZero n] (hn : 5 ≤ n) {j : Fin n}
    (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    let v : Fin n → ℍ := fun k ↦
      regularRotation n ^ k.val • geodesicLine 1 (regularPolygonRadius hn)
    v j ∈ leftHalfPlane (geodesicBetween (v 0) (v 1)) := by
  intro v
  set r : ℝ := regularPolygonRadius hn with hrdef
  have hr : 0 < r := regularPolygonRadius_pos hn
  have h1n : 1 < n := by omega
  set g : PSL(2, ℝ) := ↑(rotation (-(π / (2 * n))))
  set w0 : ℍ := g • v 0
  set w1 : ℍ := g • v 1
  set wj : ℍ := g • v j
  have hw0 : w0 = (↑(rotation (-(π / (2 * n)))) : PSL(2, ℝ)) • geodesicLine 1 r := by
    simp [w0, v, g, hrdef]
  have hw1 : w1 = (↑(rotation (π / (2 * n))) : PSL(2, ℝ)) • geodesicLine 1 r := by
    rw [show w1 = g • v 1 from rfl,
      show v 1 = regularRotation n ^ (1 : Fin n).val • geodesicLine 1 r from rfl,
      fin_val_one_of_gt h1n, pow_one, regularRotation,
      show g = ↑(rotation (-(π / (2 * n)))) from rfl, ← mul_smul, ← pslMk_rotation_add,
      show -(π / (2 * (n : ℝ))) + π / (n : ℝ) = π / (2 * (n : ℝ)) by ring]
  have hwj : wj = (↑(rotation ((2 * (j.val : ℝ) - 1) * π / (2 * n))) : PSL(2, ℝ)) •
      geodesicLine 1 r := by
    rw [show wj = g • v j from rfl,
      show v j = regularRotation n ^ j.val • geodesicLine 1 r from rfl,
      regularRotation, pslMk_rotation_pow,
      show g = ↑(rotation (-(π / (2 * n)))) from rfl, ← mul_smul, ← pslMk_rotation_add,
      show -(π / (2 * (n : ℝ))) + (j.val : ℝ) * (π / (n : ℝ)) =
        (2 * (j.val : ℝ) - 1) * π / (2 * (n : ℝ)) by ring]
  have hw1_refl : w1 = imaginaryAxisReflection w0 := by
    rw [hw0, hw1, imaginaryAxisReflection_rotation_smul, imaginaryAxisReflection_geodesicLine_one,
      neg_neg]
  have hθ0_pos : 0 < π / (2 * (n : ℝ)) := by positivity
  have hθ0_lt : π / (2 * (n : ℝ)) < π / 2 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h1n
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hw0_re : 0 < w0.re := hw0 ▸ re_rotation_neg_smul_geodesicLine_one_pos hθ0_pos hθ0_lt hr
  have hw1_re : w1.re = -w0.re := by rw [hw1_refl, imaginaryAxisReflection_re]
  have hw1_im : w1.im = w0.im := by rw [hw1_refl, imaginaryAxisReflection_im]
  have hw01_re : w0.re ≠ w1.re := by rw [hw1_re]; linarith
  have hcc : circleCenter w0 w1 = 0 := by
    refine circleCenter_eq_of_normSq_eq hw01_re ?_
    simp only [Complex.ofReal_zero, sub_zero, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, hw1_re, hw1_im]
    ring
  have hj2 : 2 ≤ j.val := by
    have h0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have h1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext (by rw [fin_val_one_of_gt h1n]; exact h))
    omega
  set φ : ℝ := (2 * (j.val : ℝ) - 1) * π / (2 * n)
  have h3_pos : 0 < 3 * π / (2 * (n : ℝ)) := by positivity
  have h3_lt : 3 * π / (2 * (n : ℝ)) < π / 2 := by
    have : (3 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 3 < n)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hφ_lo : 3 * π / (2 * (n : ℝ)) ≤ φ := by
    have hj2R : (2 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
  have hφ_hi : φ ≤ π - 3 * π / (2 * (n : ℝ)) := by
    have hjnR : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show j.val + 1 ≤ n by omega)
    have h1 : φ ≤ (2 * (n : ℝ) - 3) * π / (2 * n) :=
      div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
    have h2 : (2 * (n : ℝ) - 3) * π / (2 * n) = π - 3 * π / (2 * n) := by field_simp
    linarith
  have hcos_lt : Real.cos φ ^ 2 < Real.cos (-(π / (2 * (n : ℝ)))) ^ 2 := by
    rw [Real.cos_neg]
    have habs : |Real.cos φ| ≤ Real.cos (3 * π / (2 * (n : ℝ))) := by
      rw [abs_le]
      refine ⟨?_, Real.cos_le_cos_of_nonneg_of_le_pi h3_pos.le (by linarith) hφ_lo⟩
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hφ_hi
      rwa [Real.cos_pi_sub] at this
    have hstrict : Real.cos (3 * π / (2 * (n : ℝ))) < Real.cos (π / (2 * (n : ℝ))) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hθ0_pos.le (by linarith)
        (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity))
    have hlt_abs : |Real.cos φ| < Real.cos (π / (2 * (n : ℝ))) := lt_of_le_of_lt habs hstrict
    nlinarith [abs_nonneg (Real.cos φ), sq_abs (Real.cos φ)]
  have hnorm_lt : Complex.normSq (wj : ℂ) < Complex.normSq (w0 : ℂ) := by
    rw [hwj, hw0]
    exact normSq_rotation_smul_lt_of_cos_sq_lt hr hcos_lt
  have hv01 : v 0 ≠ v 1 := fun h ↦ hw01_re (congrArg (fun z : ℍ ↦ (g • z).re) h)
  rw [← Set.smul_mem_smul_set_iff (a := g), smul_leftHalfPlane, ← geodesicBetween_smul g hv01,
    mem_leftHalfPlane_geodesicBetween_iff_of_re_ne hw01_re, hcc]
  simp only [Complex.ofReal_zero, sub_zero]
  exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.2 hnorm_lt)

/-- **The regular hyperbolic `n`-gon** (`5 ≤ n`) centred at `I`, with all `n` interior angles equal
to `2π / n` and equal side lengths. -/
def regularPolygon {n : ℕ} [NeZero n] (hn : 5 ≤ n) : CompactConvexPolygon n where
  vertex k := regularRotation n ^ k.val • geodesicLine 1 (regularPolygonRadius hn)
  three_le := by omega
  vertex_mem_leftHalfPlane i j hij hij' := by
    have h1n : 1 < n := by omega
    set v : Fin n → ℍ := fun k ↦
      regularRotation n ^ k.val • geodesicLine 1 (regularPolygonRadius hn)
    have h0 : v (j - i) ∈ leftHalfPlane (geodesicBetween (v 0) (v 1)) :=
      regularVertex_mem_leftHalfPlane_zero hn (sub_ne_zero.2 hij) fun h ↦
        hij' (eq_add_of_sub_eq' h)
    have hact (k : Fin n) : regularRotation n ^ i.val • v k = v (k + i) := by
      have hi : Fin.ofNat n i.val = i := by ext; simp
      simpa only [v, hi] using
        regularRotation_pow_smul_pow h1n i.val k (geodesicLine 1 (regularPolygonRadius hn))
    have hv01 : v 0 ≠ v 1 := by
      simpa only [v, Fin.val_zero, pow_zero, one_smul, fin_val_one_of_gt h1n, pow_one] using
        regularVertex_zero_ne_one hn
    have hsmul := Set.smul_mem_smul_set (a := regularRotation n ^ i.val) h0
    rw [smul_leftHalfPlane, ← geodesicBetween_smul _ hv01, hact, hact, hact, sub_add_cancel,
      zero_add, add_comm 1 i] at hsmul
    exact hsmul

/-- Definitional formula for the `k`-th vertex of `regularPolygon hn`. -/
theorem regularPolygon_vertex_def {n : ℕ} [NeZero n] (hn : 5 ≤ n) (k : Fin n) :
    (regularPolygon hn).vertex k =
      ((↑(rotation (π / n)) : PSL(2, ℝ)) ^ k.val) • geodesicLine 1 (regularPolygonRadius hn) := by
  rfl

/-- Rotating by `2π / n` around `I` shifts the vertices of `regularPolygon hn` cyclically. -/
theorem regularPolygon_smul_vertex {n : ℕ} [NeZero n] (hn : 5 ≤ n) (k : Fin n) :
    (↑(rotation (π / n)) : PSL(2, ℝ)) • (regularPolygon hn).vertex k =
      (regularPolygon hn).vertex (k + 1) :=
  regularRotation_smul_pow (by omega) k _

/-- Rotating by `2πk / n` around `I` sends vertex `m` to vertex `m + k`. -/
theorem regularPolygon_pow_smul_vertex {n : ℕ} [NeZero n] (hn : 5 ≤ n) (k m : Fin n) :
    ((↑(rotation (π / n)) : PSL(2, ℝ)) ^ k.val) • (regularPolygon hn).vertex m =
      (regularPolygon hn).vertex (m + k) := by
  have hk : Fin.ofNat n k.val = k := by ext; simp
  simpa only [regularPolygon_vertex_def, regularRotation, hk] using
    regularRotation_pow_smul_pow (by omega) k.val m (geodesicLine 1 (regularPolygonRadius hn))

/-- All sides of `regularPolygon hn` have the same hyperbolic length. -/
theorem regularPolygon_dist_side {n : ℕ} [NeZero n] (hn : 5 ≤ n) (k : Fin n) :
    dist ((regularPolygon hn).vertex k) ((regularPolygon hn).vertex (k + 1)) =
      dist ((regularPolygon hn).vertex 0) ((regularPolygon hn).vertex 1) := by
  have h1 : ((↑(rotation (π / n)) : PSL(2, ℝ)) ^ k.val) • (regularPolygon hn).vertex 0 =
      (regularPolygon hn).vertex k := by rw [regularPolygon_pow_smul_vertex, zero_add]
  have h2 : ((↑(rotation (π / n)) : PSL(2, ℝ)) ^ k.val) • (regularPolygon hn).vertex 1 =
      (regularPolygon hn).vertex (k + 1) := by rw [regularPolygon_pow_smul_vertex, add_comm]
  rw [← h1, ← h2, dist_smul]

/-- Every interior angle of `regularPolygon hn` equals `2π / n`. -/
theorem regularPolygon_interiorAngle {n : ℕ} [NeZero n] (hn : 5 ≤ n) (k : Fin n) :
    (regularPolygon hn).interiorAngle k = 2 * π / n := by
  have h1n : 1 < n := by omega
  set P := regularPolygon hn
  set r := regularPolygonRadius hn with hrdef
  have hr : 0 < r := regularPolygonRadius_pos hn
  have hred : P.interiorAngle k = P.interiorAngle 0 := by
    rw [CompactConvexPolygon.interiorAngle_def, CompactConvexPolygon.interiorAngle_def]
    have h0 : ((↑(rotation (π / n)) : PSL(2, ℝ)) ^ k.val) • P.vertex 0 = P.vertex k := by
      rw [regularPolygon_pow_smul_vertex, zero_add]
    have hm : ((↑(rotation (π / n)) : PSL(2, ℝ)) ^ k.val) • P.vertex (0 - 1) =
        P.vertex (k - 1) := by
      rw [regularPolygon_pow_smul_vertex, zero_sub, neg_add_eq_sub]
    have hp : ((↑(rotation (π / n)) : PSL(2, ℝ)) ^ k.val) • P.vertex (0 + 1) =
        P.vertex (k + 1) := by
      rw [regularPolygon_pow_smul_vertex, zero_add, add_comm]
    rw [← h0, ← hm, ← hp, interiorAngle_smul _ (P.vertex_ne_vertex_sub_one 0)
      (P.vertex_ne_vertex_add_one 0)]
  rw [hred, CompactConvexPolygon.interiorAngle_def, zero_add, zero_sub]
  have hv0 : P.vertex 0 = geodesicLine 1 r := by
    rw [regularPolygon_vertex_def, Fin.val_zero, pow_zero, one_smul, hrdef]
  have hv1 : P.vertex 1 = (↑(rotation (π / n)) : PSL(2, ℝ)) • geodesicLine 1 r := by
    rw [regularPolygon_vertex_def, fin_val_one_of_gt h1n, pow_one, hrdef]
  have hvm1 : P.vertex (-1) = (↑(rotation (-(π / n))) : PSL(2, ℝ)) • geodesicLine 1 r := by
    have hstep := regularPolygon_smul_vertex hn (-1 : Fin n)
    rw [neg_add_cancel, hv0] at hstep
    have hinv := congrArg (((↑(rotation (π / n)) : PSL(2, ℝ))⁻¹) • ·) hstep
    rw [inv_smul_smul, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv] at hinv
    exact hinv
  have hne0I : P.vertex 0 ≠ UpperHalfPlane.I := hv0 ▸ geodesicLine_one_ne_I hr
  have hhalf1 : interiorAngle (P.vertex 0) UpperHalfPlane.I (P.vertex 1) = π / n := by
    rw [hv0, hv1]; exact regularPolygonRadius_halfAngle hn
  have hhalf2 : interiorAngle (P.vertex 0) UpperHalfPlane.I (P.vertex (-1)) = π / n := by
    have hJ0 : imaginaryAxisReflection (P.vertex 0) = P.vertex 0 := by
      rw [hv0, imaginaryAxisReflection_geodesicLine_one]
    have hJI : imaginaryAxisReflection UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [imaginaryAxisReflection_apply_eq_self_iff, UpperHalfPlane.I_re]
    have hJ1 : imaginaryAxisReflection (P.vertex 1) = P.vertex (-1) := by
      rw [hv1, hvm1, imaginaryAxisReflection_rotation_smul,
        imaginaryAxisReflection_geodesicLine_one]
    have hne01 : P.vertex 0 ≠ P.vertex 1 := by simpa using P.vertex_ne_vertex_add_one 0
    have href := vertexAngle_extGeodesicReflection (1 : PSL(2, ℝ))
      (Sum.inl_injective.ne hne0I) (Sum.inl_injective.ne hne01)
    simp only [extGeodesicReflection_inl, geodesicReflection_one, vertexAngle_inl_inl_inl,
      hJ0, hJI, hJ1] at href
    exact href.trans hhalf1
  have hv1_left_I0 :
      P.vertex 1 ∈ leftHalfPlane (geodesicBetween UpperHalfPlane.I (P.vertex 0)) := by
    have hneI1 : UpperHalfPlane.I ≠ P.vertex 1 := fun h ↦ hne0I (by
      have hrot := congrArg (((↑(rotation (π / n)) : PSL(2, ℝ))⁻¹) • ·) (h.trans hv1)
      rw [inv_smul_smul, ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.rotation_inv,
        UpperHalfPlane.pslMk_smul, rotation_smul_I] at hrot
      exact hv0.trans hrot.symm)
    have hv1_line : P.vertex 1 = geodesicLine (↑(rotation (π / n))) r := by
      rw [hv1, smul_geodesicLine, mul_one]
    rw [← orientedAngle_sign_eq_one_iff hneI1, hv0, hv1_line,
      orientedAngle_I_geodesicLine_one_rotation hr hr (π / n), Real.Angle.sign, Real.Angle.sin_coe]
    have h2pi_lt : 2 * (π / (n : ℝ)) < π := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    exact sign_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) h2pi_lt)
  have hI_left_01 :
      UpperHalfPlane.I ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 1)) :=
    mem_leftHalfPlane_geodesicBetween_of_mem_leftHalfPlane hne0I.symm hv1_left_I0
  have hvm1_left_01 :
      P.vertex (-1) ∈ leftHalfPlane (geodesicBetween (P.vertex 0) (P.vertex 1)) := by
    have hm1_ne0 : (-1 : Fin n) ≠ 0 := fun h ↦ by
      have h10 : (1 : Fin n) = 0 := by simpa using congrArg (· + (1 : Fin n)) h
      have hval := congrArg Fin.val h10
      rw [fin_val_one_of_gt h1n, Fin.val_zero] at hval; omega
    have hm1_ne1 : (-1 : Fin n) ≠ 0 + 1 := fun h ↦ by
      rw [zero_add] at h
      have h20 : (1 + 1 : Fin n) = 0 := by
        simpa [neg_add_cancel] using (congrArg (· + (1 : Fin n)) h).symm
      have hval := congrArg Fin.val h20
      rw [Fin.val_add, fin_val_one_of_gt h1n, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hval
      omega
    simpa only [zero_add] using P.vertex_mem_leftHalfPlane 0 (-1) hm1_ne0 hm1_ne1
  have hvm1_left_0I :
      P.vertex (-1) ∈ leftHalfPlane (geodesicBetween (P.vertex 0) UpperHalfPlane.I) := by
    rw [leftHalfPlane_geodesicBetween_swap hne0I.symm, hv0, geodesicBetween_I_geodesicLine_one hr,
      mem_rightHalfPlane_iff, inv_one, one_smul, hvm1]
    have hθ_lt : π / (n : ℝ) < π / 2 := by
      have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos]
    exact re_rotation_neg_smul_geodesicLine_one_pos (by positivity) hθ_lt hr
  rw [interiorAngle_comm (P.vertex 0) (P.vertex 1) (P.vertex (-1)),
    interiorAngle_add hI_left_01 hvm1_left_01 hvm1_left_0I,
    interiorAngle_comm (P.vertex 0) UpperHalfPlane.I (P.vertex 1), hhalf1, hhalf2]
  ring

end TauCeti.UpperHalfPlane
