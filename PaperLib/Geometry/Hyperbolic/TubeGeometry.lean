/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.CATNegOne

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Ball and Tube Volumes, Cylindrical Geometry, and Visibility

Quantitative $3$-dimensional hyperbolic ball, cylindrical tube, and disk volume/area/wrist
formulas, intrinsic cylindrical tube geometry around the standard geodesic axis in
`TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 3))`, geodesic convexity of closed cylindrical
tubes, and the exact hyperboloid cylindrical visibility theorem together with its sharpness
counterexample. All declarations are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Geometry.Hyperbolic.hypBallVol`, `PaperLib.Geometry.Hyperbolic.hypTubeVol`,
  `PaperLib.Geometry.Hyperbolic.hypTubeWri`, `PaperLib.Geometry.Hyperbolic.hypDiskArea`:
  hyperbolic $3$-ball volume, cylindrical tube volume and wrist, and hyperbolic $2$-disk area,
  with derivatives, monotonicity, Euclidean comparison inequalities, and parametric volume-ratio
  bounds (`PaperLib.Geometry.Hyperbolic.hypBallVol_div_le`,
  `PaperLib.Geometry.Hyperbolic.hypBallVol_mul_div_le`).
* `PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`, `PaperLib.Geometry.Hyperbolic.stdAxisProj`,
  `PaperLib.Geometry.Hyperbolic.distToStdAxis`,
  `PaperLib.Geometry.Hyperbolic.stdCylindricalTube`,
  `PaperLib.Geometry.Hyperbolic.openStdCylindricalTube`:
  standard geodesic axis in $\mathbb{H}^3$, orthogonal foot projection, radial distance formula,
  unique closest-point characterization, and geodesic convexity of closed cylindrical tubes.
* `PaperLib.Geometry.Hyperbolic.distToStdAxis_gt_of_cosh_dist_le`,
  `PaperLib.Geometry.Hyperbolic.exists_geodesicSegment_mem_openStdCylindricalTube`:
  exact hyperboloid cylindrical visibility theorem and sharpness counterexample.

## References

* Robert Meyerhoff, *A Lower Bound for the Volume of Hyperbolic 3-Manifolds*, Canad. J. Math.
  **39** (1987), no. 5, 1038–1056, DOI `10.4153/cjm-1987-053-6`.
* David Gabai, G. Robert Meyerhoff, and Nathaniel Thurston, *Homotopy hyperbolic 3-manifolds are
  hyperbolic*, Ann. of Math. (2) **157** (2003), no. 2, 335–431,
  DOI `10.4007/annals.2003.157.335`.
* Andrew Przeworski, *A universal upper bound on density of tube packings in hyperbolic space*,
  J. Differential Geom. **72** (2006), no. 1, 113–127, DOI `10.4310/jdg/1143593127`.
-/

public section

noncomputable section

open Metric Real Set TauCeti

namespace PaperLib.Geometry.Hyperbolic

/-! ### 1. Analytic hyperbolic helpers -/

section AnalyticHelpers

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ f r :=
  hf0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).deriv ▸ hf' x (interior_subset hx))
    (mem_Ici.mpr le_rfl) hr hr)

private lemma cosh_le_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    cosh a ≤ cosh b :=
  cosh_le_cosh.mpr (by rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]; exact hab)

private lemma hasDerivAt_sinh_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ sinh (c * t)) (c * cosh (c * x)) x :=
  ((hasDerivAt_sinh (c * x)).comp x ((hasDerivAt_id' x).const_mul c)).congr_deriv (by ring)

private lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : sinh t ≤ t * cosh t := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun u : ℝ ↦ u * cosh u - sinh u)
    (f' := fun u : ℝ ↦ u * sinh u) (by simp)
    (fun u _ ↦ (((hasDerivAt_id' u).fun_mul (hasDerivAt_cosh u)).fun_sub
      (hasDerivAt_sinh u)).congr_deriv (by ring))
    (fun u hu ↦ mul_nonneg hu (sinh_nonneg_iff.2 hu)) ht
  linarith

private lemma sinh_add_sinh_le_sinh_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sinh a + sinh b ≤ sinh (a + b) := by
  rw [sinh_add]
  nlinarith [one_le_cosh a, one_le_cosh b, sinh_nonneg_iff.2 ha, sinh_nonneg_iff.2 hb]

private lemma mul_le_sub_mul_of_sq_sub {x y u v R S : ℝ} (hpos : 0 ≤ x * u - y * v)
    (hxy : R ^ 2 = x ^ 2 - y ^ 2) (huv : S ^ 2 = u ^ 2 - v ^ 2) : R * S ≤ x * u - y * v := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hpos ?_
  rw [mul_pow, hxy, huv]; nlinarith [sq_nonneg (x * v - y * u)]

end AnalyticHelpers

/-! ### 2. Hyperbolic 3-ball volume, cylindrical tube volume / wrist, and disk area -/

section BallAndTubeVolumes

/-- Volume of a hyperbolic $3$-ball of radius $r$: $\pi(\sinh(2r) - 2r)$. -/
@[expose] def hypBallVol (r : ℝ) : ℝ := π * (sinh (2 * r) - 2 * r)

/-- The hyperbolic $3$-ball volume at radius $0$ is $0$. -/
@[simp, grind =] theorem hypBallVol_zero : hypBallVol 0 = 0 := by simp [hypBallVol]

/-- Derivative of `PaperLib.Geometry.Hyperbolic.hypBallVol`: $4\pi \sinh^2 r$. -/
theorem hasDerivAt_hypBallVol (r : ℝ) : HasDerivAt hypBallVol (4 * π * sinh r ^ 2) r := by
  change HasDerivAt (fun t ↦ π * (sinh (2 * t) - 2 * t)) (4 * π * sinh r ^ 2) r
  have hc : cosh (2 * r) = 1 + 2 * sinh r ^ 2 := by
    linarith [cosh_two_mul r, cosh_sq_sub_sinh_sq r]
  exact (((hasDerivAt_sinh_mul 2 r).fun_sub
    ((hasDerivAt_id' r).const_mul 2)).const_mul π).congr_deriv (by rw [hc]; ring)

/-- `PaperLib.Geometry.Hyperbolic.hypBallVol` is strictly increasing on all of `ℝ`. -/
theorem hypBallVol_strictMono : StrictMono hypBallVol := by
  have hcont : Continuous hypBallVol := by unfold hypBallVol; fun_prop
  have hpos : ∀ {x : ℝ}, x ≠ 0 → 0 < deriv hypBallVol x := fun {x} hx ↦ by
    rw [(hasDerivAt_hypBallVol x).deriv]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero (sinh_ne_zero.mpr hx))
  have hIic := strictMonoOn_of_deriv_pos (convex_Iic (0 : ℝ)) hcont.continuousOn fun x hx ↦
    hpos (ne_of_lt (by simpa using hx))
  have hIci := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hcont.continuousOn fun x hx ↦
    hpos (ne_of_gt (by simpa using hx))
  intro a b hab; rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · exact hIic ha hb hab
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · exact hIic ha hb hab
    · exact (hIic.monotoneOn ha le_rfl ha).trans_lt (hIci le_rfl hb hb')
  · linarith
  · exact hIci ha hb hab

/-- Positivity of hyperbolic $3$-ball volume for positive radius. -/
theorem hypBallVol_pos {r : ℝ} (hr : 0 < r) : 0 < hypBallVol r := by
  simpa using hypBallVol_strictMono hr

/-- Nonnegativity of hyperbolic $3$-ball volume for nonnegative radius. -/
theorem hypBallVol_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ hypBallVol r := by
  simpa using hypBallVol_strictMono.monotone hr

/-- Euclidean comparison lower bound: $\frac{4\pi}{3} r^3 \le \mathrm{Vol}(\mathbf{B}(r))$. -/
theorem four_thirds_pi_mul_cube_le_hypBallVol {r : ℝ} (hr : 0 ≤ r) :
    (4 * π / 3) * r ^ 3 ≤ hypBallVol r := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x : ℝ ↦ hypBallVol x - (4 * π / 3) * x ^ 3)
    (f' := fun x : ℝ ↦ 4 * π * (sinh x ^ 2 - x ^ 2)) (by simp)
    (fun x _ ↦ ((hasDerivAt_hypBallVol x).fun_sub
      ((hasDerivAt_pow 3 x).const_mul (4 * π / 3))).congr_deriv (by ring))
    (fun x hx ↦ mul_nonneg (by positivity) (sub_nonneg.mpr
      (pow_le_pow_left₀ hx (by simpa using sinh_sub_id_strictMono.monotone hx) 2))) hr
  linarith

/-- Upper comparison bound: $\mathrm{Vol}(\mathbf{B}(r)) \le \frac{4\pi}{3} r^3 \cosh^2 r$. -/
theorem hypBallVol_le_four_thirds_pi_mul_cube_mul_cosh_sq {r : ℝ} (hr : 0 ≤ r) :
    hypBallVol r ≤ (4 * π / 3) * r ^ 3 * cosh r ^ 2 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x : ℝ ↦ (4 * π / 3) * x ^ 3 * cosh x ^ 2 - hypBallVol x)
    (f' := fun x : ℝ ↦ 4 * π * (x ^ 2 * cosh x ^ 2 - sinh x ^ 2) +
      (8 * π / 3) * x ^ 3 * cosh x * sinh x) (by simp)
    (fun x _ ↦ ((((hasDerivAt_pow 3 x).const_mul (4 * π / 3)).fun_mul
      ((hasDerivAt_cosh x).fun_pow 2)).fun_sub (hasDerivAt_hypBallVol x)).congr_deriv (by ring))
    (fun x hx ↦ by
      have hsq := pow_le_pow_left₀ (sinh_nonneg_iff.mpr hx) (sinh_le_mul_cosh hx) 2
      have h1 : 0 ≤ 4 * π * (x ^ 2 * cosh x ^ 2 - sinh x ^ 2) :=
        mul_nonneg (by positivity) (by nlinarith)
      have := sinh_nonneg_iff.mpr hx; positivity) hr
  linarith

/-- Simple polynomial lower bound $r^3 \le \mathrm{Vol}(\mathbf{B}(r))$ for $r \ge 0$. -/
theorem cube_le_hypBallVol {r : ℝ} (hr : 0 ≤ r) : r ^ 3 ≤ hypBallVol r :=
  ((one_mul (r ^ 3)).symm.trans_le (mul_le_mul_of_nonneg_right
    (by linarith [pi_gt_three]) (pow_nonneg hr 3))).trans (four_thirds_pi_mul_cube_le_hypBallVol hr)

/-- Inverse ball-volume bound $\mathrm{Vol}(\mathbf{B}(r))^{-1} \le r^{-3}$ for $r > 0$. -/
theorem inv_hypBallVol_le {r : ℝ} (hr : 0 < r) : (hypBallVol r)⁻¹ ≤ r⁻¹ ^ 3 := by
  simpa only [inv_pow] using inv_anti₀ (pow_pos hr 3) (cube_le_hypBallVol hr.le)

/-- General hyperbolic ball-packing bound $V / \mathrm{Vol}(\mathbf{B}(r)) \le r^{-3} V$
for $r > 0$ and $V \ge 0$. -/
theorem div_hypBallVol_le {r volW : ℝ} (hr : 0 < r) (hW : 0 ≤ volW) :
    volW / hypBallVol r ≤ r⁻¹ ^ 3 * volW := by
  rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right (inv_hypBallVol_le hr) hW

/-- Parametric hyperbolic ball-volume ratio bound:
$\mathrm{Vol}(\mathbf{B}(R)) / \mathrm{Vol}(\mathbf{B}(\delta)) \le (R / \delta)^3 \cosh^2 R$
for $R \ge 0$ and $\delta > 0$. -/
theorem hypBallVol_div_le {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    hypBallVol R / hypBallVol δ ≤ (R / δ) ^ 3 * cosh R ^ 2 := by
  refine (div_le_iff₀ (hypBallVol_pos hδ)).mpr ?_
  calc hypBallVol R
      ≤ (4 * π / 3) * R ^ 3 * cosh R ^ 2 := hypBallVol_le_four_thirds_pi_mul_cube_mul_cosh_sq hR
    _ = ((R / δ) ^ 3 * cosh R ^ 2) * ((4 * π / 3) * δ ^ 3) := by field_simp [hδ.ne']
    _ ≤ (R / δ) ^ 3 * cosh R ^ 2 * hypBallVol δ := by
        have hden := four_thirds_pi_mul_cube_le_hypBallVol hδ.le
        gcongr

/-- Scaled hyperbolic ball-volume ratio bound:
$\mathrm{Vol}(\mathbf{B}(c\delta)) / \mathrm{Vol}(\mathbf{B}(\delta)) \le c^3 \cosh^2(c\delta)$
for $c \ge 0$ and $\delta > 0$. -/
theorem hypBallVol_mul_div_le {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    hypBallVol (c * δ) / hypBallVol δ ≤ c ^ 3 * cosh (c * δ) ^ 2 := by
  simpa [mul_div_cancel_right₀ _ hδ.ne'] using hypBallVol_div_le (mul_nonneg hc hδ.le) hδ

/-- Volume of a hyperbolic cylindrical tube of radius $r$ and core length $l$:
$\pi l \sinh^2 r$. -/
@[expose] def hypTubeVol (r l : ℝ) : ℝ := π * l * sinh r ^ 2

/-- Wrist of a hyperbolic cylindrical tube of radius $r$: $2\pi \sinh r$. -/
@[expose] def hypTubeWri (r : ℝ) : ℝ := 2 * π * sinh r

/-- Area of a hyperbolic disk of radius $r$: $4\pi \sinh^2(r / 2)$. -/
@[expose] def hypDiskArea (r : ℝ) : ℝ := 4 * π * sinh (r / 2) ^ 2

/-- Alternate form $\mathrm{Area}(\mathbf{D}(r)) = 2\pi(\cosh r - 1)$. -/
theorem hypDiskArea_eq_two_pi_cosh_sub_one (r : ℝ) : hypDiskArea r = 2 * π * (cosh r - 1) := by
  have hc : cosh r = 1 + 2 * sinh (r / 2) ^ 2 := by
    have h := cosh_two_mul (r / 2); rw [show 2 * (r / 2) = r by ring] at h
    linarith [cosh_sq_sub_sinh_sq (r / 2)]
  dsimp only [hypDiskArea]; rw [hc]; ring

/-- The hyperbolic $2$-disk area at radius $0$ is $0$. -/
@[simp, grind =] theorem hypDiskArea_zero : hypDiskArea 0 = 0 := by simp [hypDiskArea]

/-- Nonnegativity of `PaperLib.Geometry.Hyperbolic.hypDiskArea`. -/
theorem hypDiskArea_nonneg (r : ℝ) : 0 ≤ hypDiskArea r := by
  dsimp only [hypDiskArea]; positivity

/-- Positivity of `PaperLib.Geometry.Hyperbolic.hypDiskArea` for nonzero radius. -/
theorem hypDiskArea_pos {r : ℝ} (hr : r ≠ 0) : 0 < hypDiskArea r := by
  dsimp only [hypDiskArea]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (sinh_ne_zero.mpr (div_ne_zero hr two_ne_zero)))

/-- Derivative of `PaperLib.Geometry.Hyperbolic.hypDiskArea`: $2\pi \sinh r$. -/
theorem hasDerivAt_hypDiskArea (r : ℝ) : HasDerivAt hypDiskArea (2 * π * sinh r) r := by
  have h : hypDiskArea = fun t ↦ 2 * π * (cosh t - 1) :=
    funext hypDiskArea_eq_two_pi_cosh_sub_one
  rw [h]; exact ((hasDerivAt_cosh r).sub_const 1).const_mul (2 * π)

/-- Strict monotonicity of `PaperLib.Geometry.Hyperbolic.hypDiskArea` on $[0, \infty)$. -/
theorem hypDiskArea_strictMonoOn : StrictMonoOn hypDiskArea (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold hypDiskArea; fun_prop) fun x hx ↦ by
    rw [(hasDerivAt_hypDiskArea x).deriv]
    exact mul_pos (by positivity) (sinh_pos_iff.mpr (by simpa using hx))

/-- Zero-radius vanishing for `PaperLib.Geometry.Hyperbolic.hypTubeVol`. -/
@[simp, grind =] theorem hypTubeVol_zero_radius (l : ℝ) : hypTubeVol 0 l = 0 := by
  simp [hypTubeVol]

/-- Zero-length vanishing for `PaperLib.Geometry.Hyperbolic.hypTubeVol`. -/
@[simp, grind =] theorem hypTubeVol_zero_length (r : ℝ) : hypTubeVol r 0 = 0 := by
  simp [hypTubeVol]

/-- Zero-radius vanishing for `PaperLib.Geometry.Hyperbolic.hypTubeWri`. -/
@[simp, grind =] theorem hypTubeWri_zero : hypTubeWri 0 = 0 := by simp [hypTubeWri]

/-- Positivity of `PaperLib.Geometry.Hyperbolic.hypTubeVol` for positive radius and core length. -/
theorem hypTubeVol_pos {r l : ℝ} (hr : 0 < r) (hl : 0 < l) : 0 < hypTubeVol r l := by
  dsimp only [hypTubeVol]; exact mul_pos (mul_pos pi_pos hl) (sq_pos_of_pos (sinh_pos_iff.mpr hr))

/-- Nonnegativity of `PaperLib.Geometry.Hyperbolic.hypTubeVol` for nonnegative core length. -/
theorem hypTubeVol_nonneg (r : ℝ) {l : ℝ} (hl : 0 ≤ l) : 0 ≤ hypTubeVol r l := by
  dsimp only [hypTubeVol]; positivity

/-- Monotonicity of `PaperLib.Geometry.Hyperbolic.hypTubeVol` in radius and length on
$[0, \infty)$. -/
theorem hypTubeVol_mono {r₁ r₂ l₁ l₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hl₁ : 0 ≤ l₁) (hl : l₁ ≤ l₂) : hypTubeVol r₁ l₁ ≤ hypTubeVol r₂ l₂ := by
  dsimp only [hypTubeVol]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl pi_pos.le) (pow_le_pow_left₀
    (sinh_nonneg_iff.mpr hr₁) (sinh_le_sinh.mpr hr) 2) (sq_nonneg _)
    (mul_nonneg pi_pos.le (hl₁.trans hl))

/-- Derivative of `PaperLib.Geometry.Hyperbolic.hypTubeVol` with respect to radius $r$:
$\pi l \sinh(2r)$. -/
theorem hasDerivAt_hypTubeVol (r l : ℝ) :
    HasDerivAt (fun x ↦ hypTubeVol x l) (π * l * sinh (2 * r)) r := by
  change HasDerivAt (fun x ↦ π * l * sinh x ^ 2) (π * l * sinh (2 * r)) r
  exact (((hasDerivAt_sinh r).fun_pow 2).const_mul (π * l)).congr_deriv
    (by rw [sinh_two_mul]; ring)

/-- Positivity of `PaperLib.Geometry.Hyperbolic.hypTubeWri` for positive radius. -/
theorem hypTubeWri_pos {r : ℝ} (hr : 0 < r) : 0 < hypTubeWri r := by
  dsimp only [hypTubeWri]; exact mul_pos (by positivity) (sinh_pos_iff.mpr hr)

/-- Nonnegativity of `PaperLib.Geometry.Hyperbolic.hypTubeWri` for nonnegative radius. -/
theorem hypTubeWri_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ hypTubeWri r := by
  dsimp only [hypTubeWri]; exact mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hr)

/-- Strict monotonicity of `PaperLib.Geometry.Hyperbolic.hypTubeWri` on `ℝ`. -/
theorem hypTubeWri_strictMono : StrictMono hypTubeWri := fun _ _ h ↦ by
  dsimp only [hypTubeWri]
  exact mul_lt_mul_of_pos_left (sinh_lt_sinh.mpr h) (by positivity)

/-- Derivative of `PaperLib.Geometry.Hyperbolic.hypTubeWri` with respect to radius $r$. -/
theorem hasDerivAt_hypTubeWri (r : ℝ) : HasDerivAt hypTubeWri (2 * π * cosh r) r := by
  change HasDerivAt (fun x ↦ 2 * π * sinh x) (2 * π * cosh r) r
  exact (hasDerivAt_sinh r).const_mul (2 * π)

/-- Exact relation $\mathrm{Wri}(\mathbf{V}(r))^2 l = 4\pi\,\mathrm{Vol}(\mathbf{V}(r, l))$. -/
theorem hypTubeWri_sq (r l : ℝ) : hypTubeWri r ^ 2 * l = 4 * π * hypTubeVol r l := by
  dsimp only [hypTubeWri, hypTubeVol]; ring

/-- Recovery of tube wrist from volume and systole: $\sqrt{4\pi \mathrm{Vol}(\mathbf{V}) / l}$. -/
theorem hypTubeWri_eq_sqrt {r l : ℝ} (hr : 0 ≤ r) (hl : 0 < l) :
    hypTubeWri r = √(4 * π * hypTubeVol r l / l) := by
  rw [← hypTubeWri_sq r l, mul_div_cancel_right₀ _ hl.ne', sqrt_sq (hypTubeWri_nonneg hr)]

/-- Comparison $\mathrm{Vol}(\mathbf{B}(r)) \le \mathrm{Vol}(\mathbf{V}(r, 2r))$ for $r \ge 0$. -/
theorem hypBallVol_le_hypTubeVol_two_mul {r : ℝ} (hr : 0 ≤ r) :
    hypBallVol r ≤ hypTubeVol r (2 * r) := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x : ℝ ↦ hypTubeVol x (2 * x) - hypBallVol x)
    (f' := fun x : ℝ ↦ 2 * π * sinh x * (2 * x * cosh x - sinh x)) (by simp)
    (fun x _ ↦ (((((hasDerivAt_id' x).const_mul (2 * π)).fun_mul
      ((hasDerivAt_sinh x).fun_pow 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun t ↦ by dsimp only [hypTubeVol]; ring)).fun_sub
      (hasDerivAt_hypBallVol x)).congr_deriv (by ring))
    (fun x hx ↦ mul_nonneg (mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hx)) (by
      have := mul_nonneg hx (cosh_pos x).le; linarith [sinh_le_mul_cosh hx])) hr
  linarith

end BallAndTubeVolumes

/-! ### 3. Cylindrical tube in 3D hyperboloid space and exact visibility theorem -/

section CylindricalTube

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "H₃" => HyperboloidSpace (EuclideanSpace ℝ (Fin 3))

/-- The standard geodesic axis in $\mathbb{H}^3$ (`TauCeti.HyperboloidSpace E₃`): points with
vanishing first two spatial coordinates. -/
@[expose] def stdGeodesicAxis : Set H₃ :=
  {q | (q.toHyperboloid : ℝ × E₃).2 0 = 0 ∧ (q.toHyperboloid : ℝ × E₃).2 1 = 0}

/-- Membership characterization for `PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`. -/
@[grind =] theorem mem_stdGeodesicAxis_iff {q : H₃} : q ∈ stdGeodesicAxis ↔
    (q.toHyperboloid : ℝ × E₃).2 0 = 0 ∧ (q.toHyperboloid : ℝ × E₃).2 1 = 0 := Iff.rfl

private lemma radialNormSq_add_one_eq_time_sub_sq (p : H₃) :
    1 + (p.toHyperboloid : ℝ × E₃).2 0 ^ 2 + (p.toHyperboloid : ℝ × E₃).2 1 ^ 2 =
      (p.toHyperboloid : ℝ × E₃).1 ^ 2 - (p.toHyperboloid : ℝ × E₃).2 2 ^ 2 := by
  have hts := p.time_sq; rw [PiLp.norm_sq_eq_of_L2] at hts
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hts; linarith

private lemma radialNormSq_add_one_pos (p : H₃) :
    0 < 1 + (p.toHyperboloid : ℝ × E₃).2 0 ^ 2 + (p.toHyperboloid : ℝ × E₃).2 1 ^ 2 := by
  positivity

/-- Orthogonal projection of a point in $\mathbb{H}^3$ onto
`PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`. -/
@[expose] def stdAxisProj (p : H₃) : H₃ :=
  let v := (p.toHyperboloid : ℝ × E₃); let R := √(1 + v.2 0 ^ 2 + v.2 1 ^ 2)
  HyperboloidSpace.ofHyperboloid
    ⟨(v.1 / R, WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then v.2 2 / R else 0)), by
      have hpos : 0 < 1 + v.2 0 ^ 2 + v.2 1 ^ 2 := by positivity
      have hRpos : 0 < R := sqrt_pos.mpr hpos
      have hts := p.time_sq
      rw [PiLp.norm_sq_eq_of_L2] at hts
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hts
      have hRsq : R ^ 2 = v.1 ^ 2 - v.2 2 ^ 2 := by
        rw [sq_sqrt hpos.le]; change 1 + v.2 0 ^ 2 + v.2 1 ^ 2 = v.1 ^ 2 - v.2 2 ^ 2; linarith
      refine mem_hyperboloid.mpr ⟨div_pos p.time_pos hRpos, ?_⟩
      rw [minkowskiNormSq_def, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      norm_num; field_simp [hRpos.ne']; linarith [hRsq]⟩

/-- Ambient coordinates of `PaperLib.Geometry.Hyperbolic.stdAxisProj`. -/
@[grind =] theorem val_stdAxisProj (p : H₃) :
    ((stdAxisProj p).toHyperboloid : ℝ × E₃) =
      let v := (p.toHyperboloid : ℝ × E₃); let R := √(1 + v.2 0 ^ 2 + v.2 1 ^ 2)
      (v.1 / R, WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then v.2 2 / R else 0)) := rfl

/-- `PaperLib.Geometry.Hyperbolic.stdAxisProj p` always lies on
`PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`. -/
theorem stdAxisProj_mem_stdGeodesicAxis (p : H₃) : stdAxisProj p ∈ stdGeodesicAxis := by
  simp [mem_stdGeodesicAxis_iff, val_stdAxisProj]

/-- Distance from $p \in \mathbb{H}^3$ to `PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`:
$\mathrm{arsinh}\sqrt{x_0^2 + x_1^2}$. -/
@[expose] def distToStdAxis (p : H₃) : ℝ :=
  arsinh (√((p.toHyperboloid : ℝ × E₃).2 0 ^ 2 + (p.toHyperboloid : ℝ × E₃).2 1 ^ 2))

/-- Nonnegativity of `PaperLib.Geometry.Hyperbolic.distToStdAxis`. -/
theorem distToStdAxis_nonneg (p : H₃) : 0 ≤ distToStdAxis p :=
  arsinh_nonneg_iff.mpr (sqrt_nonneg _)

/-- Exact hyperbolic sine formula $\sinh(\mathrm{distToStdAxis}(p)) = \sqrt{x_0^2 + x_1^2}$. -/
@[simp, grind =] theorem sinh_distToStdAxis (p : H₃) : sinh (distToStdAxis p) =
    √((p.toHyperboloid : ℝ × E₃).2 0 ^ 2 + (p.toHyperboloid : ℝ × E₃).2 1 ^ 2) := by
  dsimp only [distToStdAxis]; rw [sinh_arsinh]

/-- Exact hyperbolic cosine formula
$\cosh(\mathrm{distToStdAxis}(p)) = \sqrt{1 + x_0^2 + x_1^2}$. -/
@[simp, grind =] theorem cosh_distToStdAxis (p : H₃) : cosh (distToStdAxis p) =
    √(1 + (p.toHyperboloid : ℝ × E₃).2 0 ^ 2 + (p.toHyperboloid : ℝ × E₃).2 1 ^ 2) := by
  dsimp only [distToStdAxis]; rw [cosh_arsinh, sq_sqrt (by positivity), add_assoc]

/-- Exact distance to the orthogonal foot: `dist p (stdAxisProj p) = distToStdAxis p`. -/
@[simp, grind =] theorem dist_stdAxisProj (p : H₃) :
    dist p (stdAxisProj p) = distToStdAxis p := by
  apply cosh_injOn dist_nonneg (distToStdAxis_nonneg p)
  rw [HyperboloidSpace.cosh_dist, cosh_distToStdAxis, val_stdAxisProj, lorentzForm_apply,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, RCLike.inner_apply, conj_trivial]; norm_num
  set R := √(1 + (p.toHyperboloid : ℝ × E₃).2 0 ^ 2 +
    (p.toHyperboloid : ℝ × E₃).2 1 ^ 2)
  have hRpos : 0 < R := sqrt_pos.mpr (radialNormSq_add_one_pos p)
  have hRsq : R ^ 2 =
      (p.toHyperboloid : ℝ × E₃).1 ^ 2 - (p.toHyperboloid : ℝ × E₃).2 2 ^ 2 := by
    rw [sq_sqrt (radialNormSq_add_one_pos p).le, radialNormSq_add_one_eq_time_sub_sq p]
  field_simp [hRpos.ne']; linarith [hRsq]

/-- Closest-point minimization onto `PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`. -/
theorem distToStdAxis_le_dist {p q : H₃} (hq : q ∈ stdGeodesicAxis) :
    distToStdAxis p ≤ dist p q := by
  have hcosh_le : cosh (distToStdAxis p) ≤ cosh (dist p q) := by
    rw [HyperboloidSpace.cosh_dist, cosh_distToStdAxis]
    obtain ⟨hq0, hq1⟩ := mem_stdGeodesicAxis_iff.mp hq
    set p₀ := (p.toHyperboloid : ℝ × E₃).1; set p₂ := (p.toHyperboloid : ℝ × E₃).2 2
    set q₀ := (q.toHyperboloid : ℝ × E₃).1; set q₂ := (q.toHyperboloid : ℝ × E₃).2 2
    have hq_sq : (1 : ℝ) ^ 2 = q₀ ^ 2 - q₂ ^ 2 := by
      have := radialNormSq_add_one_eq_time_sub_sq q; rw [hq0, hq1] at this; linarith
    have hl : -lorentzForm (p.toHyperboloid : ℝ × E₃) q.toHyperboloid =
        p₀ * q₀ - p₂ * q₂ := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three, hq0, hq1]
      simp [p₀, p₂, q₀, q₂, mul_comm]
    have hpos : 0 ≤ p₀ * q₀ - p₂ * q₂ := by
      rw [← hl, ← HyperboloidSpace.cosh_dist]; exact (cosh_pos _).le
    have hR := mul_le_sub_mul_of_sq_sub hpos (by
      rw [sq_sqrt (radialNormSq_add_one_pos p).le, radialNormSq_add_one_eq_time_sub_sq p]) hq_sq
    rw [hl]; linarith
  have h1 := cosh_le_cosh.mp hcosh_le
  rwa [abs_of_nonneg (distToStdAxis_nonneg p), abs_of_nonneg dist_nonneg] at h1

/-- Unique closest-point characterization on `PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`. -/
theorem dist_eq_distToStdAxis_iff {p q : H₃} (hq : q ∈ stdGeodesicAxis) :
    dist p q = distToStdAxis p ↔ q = stdAxisProj p := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dist_stdAxisProj p⟩
  obtain ⟨hq0, hq1⟩ := mem_stdGeodesicAxis_iff.mp hq
  set p₀ := (p.toHyperboloid : ℝ × E₃).1; set p₂ := (p.toHyperboloid : ℝ × E₃).2 2
  set q₀ := (q.toHyperboloid : ℝ × E₃).1; set q₂ := (q.toHyperboloid : ℝ × E₃).2 2
  set R := √(1 + (p.toHyperboloid : ℝ × E₃).2 0 ^ 2 +
    (p.toHyperboloid : ℝ × E₃).2 1 ^ 2)
  have hRpos : 0 < R := sqrt_pos.mpr (radialNormSq_add_one_pos p)
  have hRsq : R ^ 2 = p₀ ^ 2 - p₂ ^ 2 := by
    rw [sq_sqrt (radialNormSq_add_one_pos p).le, radialNormSq_add_one_eq_time_sub_sq p]
  have hq_sq : q₀ ^ 2 - q₂ ^ 2 = 1 := by
    have := radialNormSq_add_one_eq_time_sub_sq q; rw [hq0, hq1] at this; linarith
  have hcosh := congrArg cosh h
  rw [HyperboloidSpace.cosh_dist, cosh_distToStdAxis, lorentzForm_apply, PiLp.inner_apply,
    Fin.sum_univ_three, hq0, hq1] at hcosh
  simp only [RCLike.inner_apply, conj_trivial, zero_mul, zero_add] at hcosh
  have hlin : p₀ * q₀ - p₂ * q₂ = R := by
    have : -(q₂ * p₂ - p₀ * q₀) = R := hcosh; linarith
  have hcross : p₀ * q₂ - p₂ * q₀ = 0 := sq_eq_zero_iff.mp (by
    nlinarith [hlin, hRsq, hq_sq, show (p₀ * q₀ - p₂ * q₂) ^ 2 -
      (p₀ ^ 2 - p₂ ^ 2) * (q₀ ^ 2 - q₂ ^ 2) = (p₀ * q₂ - p₂ * q₀) ^ 2 by ring])
  have hq0_eq : q₀ = p₀ / R := by
    have hmul : R * (R * q₀ - p₀) = 0 :=
      calc R * (R * q₀ - p₀) = R ^ 2 * q₀ - R * p₀ := by ring
        _ = (p₀ ^ 2 - p₂ ^ 2) * q₀ - (p₀ * q₀ - p₂ * q₂) * p₀ := by rw [hRsq, hlin]
        _ = p₂ * (p₀ * q₂ - p₂ * q₀) := by ring
        _ = 0 := by rw [hcross, mul_zero]
    exact eq_div_of_mul_eq hRpos.ne' (by linarith [(mul_eq_zero.mp hmul).resolve_left hRpos.ne'])
  have hq2_eq : q₂ = p₂ / R := by
    have hm : p₀ * (R * q₂ - p₂) =
        R * (p₀ * q₂ - p₂ * q₀) + p₂ * (R * q₀ - p₀) := by ring
    rw [hcross, hq0_eq, mul_div_cancel₀ _ hRpos.ne', sub_self, mul_zero, mul_zero, add_zero] at hm
    exact eq_div_of_mul_eq hRpos.ne' (by linarith [(mul_eq_zero.mp hm).resolve_left p.time_pos.ne'])
  apply HyperboloidSpace.ext; apply Prod.ext
  · simpa [val_stdAxisProj] using hq0_eq
  · ext i; fin_cases i <;> first | simpa [val_stdAxisProj] using hq0 |
      simpa [val_stdAxisProj] using hq1 | simpa [val_stdAxisProj] using hq2_eq

/-- Closed cylindrical tube of radius `r` around
`PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`. -/
@[expose] def stdCylindricalTube (r : ℝ) : Set H₃ := {p | distToStdAxis p ≤ r}

/-- Membership characterization for `PaperLib.Geometry.Hyperbolic.stdCylindricalTube`. -/
@[simp, grind =] theorem mem_stdCylindricalTube_iff {r : ℝ} {p : H₃} :
    p ∈ stdCylindricalTube r ↔ distToStdAxis p ≤ r := Iff.rfl

/-- Open cylindrical tube of radius `r` around
`PaperLib.Geometry.Hyperbolic.stdGeodesicAxis`. -/
@[expose] def openStdCylindricalTube (r : ℝ) : Set H₃ := {p | distToStdAxis p < r}

/-- Membership characterization for `PaperLib.Geometry.Hyperbolic.openStdCylindricalTube`. -/
@[simp, grind =] theorem mem_openStdCylindricalTube_iff {r : ℝ} {p : H₃} :
    p ∈ openStdCylindricalTube r ↔ distToStdAxis p < r := Iff.rfl

/-- Characterization of `PaperLib.Geometry.Hyperbolic.stdGeodesicAxis` via
`distToStdAxis p = 0`. -/
@[simp, grind =] theorem distToStdAxis_eq_zero_iff {p : H₃} :
    distToStdAxis p = 0 ↔ p ∈ stdGeodesicAxis := by
  dsimp only [distToStdAxis]
  rw [arsinh_eq_zero_iff, sqrt_eq_zero (by positivity), mem_stdGeodesicAxis_iff]
  refine ⟨fun h ↦ ⟨sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _)),
    sq_eq_zero_iff.mp (le_antisymm ?_ (sq_nonneg _))⟩, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩
  · linarith [sq_nonneg ((p.toHyperboloid : ℝ × E₃).2 1)]
  · linarith [sq_nonneg ((p.toHyperboloid : ℝ × E₃).2 0)]

/-- Fixed-point characterization of `PaperLib.Geometry.Hyperbolic.stdAxisProj`. -/
theorem stdAxisProj_eq_self_iff {p : H₃} : stdAxisProj p = p ↔ p ∈ stdGeodesicAxis :=
  ⟨fun h ↦ h ▸ stdAxisProj_mem_stdGeodesicAxis p, fun hp ↦
    ((dist_eq_distToStdAxis_iff hp).mp
      (by rw [dist_self, distToStdAxis_eq_zero_iff.mpr hp])).symm⟩

/-- Idempotence of `PaperLib.Geometry.Hyperbolic.stdAxisProj`. -/
@[simp, grind =] theorem stdAxisProj_idem (p : H₃) :
    stdAxisProj (stdAxisProj p) = stdAxisProj p :=
  stdAxisProj_eq_self_iff.mpr (stdAxisProj_mem_stdGeodesicAxis p)

/-- `stdGeodesicAxis` is contained in `stdCylindricalTube r` for $r \ge 0$. -/
theorem stdGeodesicAxis_subset_stdCylindricalTube {r : ℝ} (hr : 0 ≤ r) :
    stdGeodesicAxis ⊆ stdCylindricalTube r := fun _ hp ↦ by
  rw [mem_stdCylindricalTube_iff, distToStdAxis_eq_zero_iff.mpr hp]; exact hr

/-- An open cylindrical tube is contained in the closed cylindrical tube of the same radius. -/
theorem openStdCylindricalTube_subset_stdCylindricalTube (r : ℝ) :
    openStdCylindricalTube r ⊆ stdCylindricalTube r := fun _ hp ↦
  (mem_openStdCylindricalTube_iff.mp hp).le

/-- Monotonicity of closed cylindrical tubes in the radius. -/
theorem stdCylindricalTube_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    stdCylindricalTube r₁ ⊆ stdCylindricalTube r₂ := fun _ hp ↦
  (mem_stdCylindricalTube_iff.mp hp).trans h

private lemma continuous_distToStdAxis : Continuous (distToStdAxis : H₃ → ℝ) := by
  have hcont_t : Continuous (fun p : H₃ ↦ (p.toHyperboloid : ℝ × E₃).1) := by
    rw [show (fun p : H₃ ↦ (p.toHyperboloid : ℝ × E₃).1) =
        fun p ↦ cosh (dist HyperboloidSpace.origin p) from
      funext fun p ↦ (HyperboloidSpace.cosh_dist_origin_left p).symm]
    exact continuous_cosh.comp (continuous_const.dist continuous_id)
  have hcont_coord : ∀ i : Fin 3,
      Continuous (fun p : H₃ ↦ (p.toHyperboloid : ℝ × E₃).2 i) := fun i ↦ by
    let e : E₃ := WithLp.toLp 2 (fun j : Fin 3 ↦ if j = i then (1 : ℝ) else 0)
    have hmem : ((√2 : ℝ), e) ∈ hyperboloid E₃ := by
      rw [mem_hyperboloid, minkowskiNormSq_def, EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin 3, ‖e j‖ ^ 2 = 1 := by simp [e, Real.norm_eq_abs, sq_abs]
      rw [hsum, sqrt_one, sq_sqrt (by norm_num)]
      exact ⟨sqrt_pos.mpr (by norm_num), by norm_num⟩
    let q : H₃ := HyperboloidSpace.ofHyperboloid ⟨(√2, e), hmem⟩
    have hformula : (fun p : H₃ ↦ (p.toHyperboloid : ℝ × E₃).2 i) =
        fun p ↦ √2 * (p.toHyperboloid : ℝ × E₃).1 - cosh (dist p q) := by
      ext p; rw [HyperboloidSpace.cosh_dist, lorentzForm_apply, PiLp.inner_apply]
      have hqt : (q.toHyperboloid : ℝ × E₃).1 = √2 := rfl
      have hqs : (q.toHyperboloid : ℝ × E₃).2 = e := rfl
      rw [hqt, hqs]; simp only [e, RCLike.inner_apply, conj_trivial, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [hformula]
    exact (continuous_const.mul hcont_t).sub
      (continuous_cosh.comp (continuous_id.dist continuous_const))
  exact continuous_arsinh.comp (continuous_sqrt.comp
    (((hcont_coord 0).pow 2).add ((hcont_coord 1).pow 2)))

/-- Every closed cylindrical tube `PaperLib.Geometry.Hyperbolic.stdCylindricalTube r` is
closed. -/
theorem isClosed_stdCylindricalTube (r : ℝ) : IsClosed (stdCylindricalTube r) :=
  isClosed_le continuous_distToStdAxis continuous_const

/-- Every open cylindrical tube `PaperLib.Geometry.Hyperbolic.openStdCylindricalTube r` is
open. -/
theorem isOpen_openStdCylindricalTube (r : ℝ) : IsOpen (openStdCylindricalTube r) :=
  isOpen_lt continuous_distToStdAxis continuous_const

private lemma hyperboloid3_geodesic_coords {p q : H₃} (hpq : p ≠ q)
    {γ : ℝ → H₃} (hγ : IsGeodesicSegment γ p q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((γ t).toHyperboloid : ℝ × E₃) =
      (sinh ((1 - t) * dist p q) / sinh (dist p q)) • (p.toHyperboloid : ℝ × E₃) +
        (sinh (t * dist p q) / sinh (dist p q)) • (q.toHyperboloid : ℝ × E₃) := by
  set L := dist p q; have hL : 0 < L := dist_pos.mpr hpq
  have hsh : 0 < sinh L := sinh_pos_iff.mpr hL
  have hlxy : lorentzForm (p.toHyperboloid : ℝ × E₃) q.toHyperboloid = -cosh L := by
    linarith [HyperboloidSpace.cosh_dist p q]
  let w := Hyperboloid.tangentProjection p.toHyperboloid q.toHyperboloid
  have hw_sq : lorentzForm (w : ℝ × E₃) w = sinh L ^ 2 := by
    have h1 := Hyperboloid.lorentzForm_tangentProjection_self p.toHyperboloid q.toHyperboloid
    rw [Hyperboloid.lorentzForm_self_eq_neg_one, hlxy, neg_sq] at h1
    change lorentzForm (w : ℝ × E₃) w = _; linarith [cosh_sq_sub_sinh_sq L]
  let v : Hyperboloid.tangent p.toHyperboloid := (sinh L)⁻¹ • w
  have hv : lorentzForm (v : ℝ × E₃) v = 1 := by
    change lorentzForm ((sinh L)⁻¹ • (w : ℝ × E₃))
      ((sinh L)⁻¹ • (w : ℝ × E₃)) = 1
    simp only [map_smul, smul_apply, smul_eq_mul, hw_sq]; field_simp [hsh.ne']
  let σ : ℝ → H₃ := fun s ↦ HyperboloidSpace.geodesicLine p v hv (s * L)
  have hw_val : (w : ℝ × E₃) =
      (q.toHyperboloid : ℝ × E₃) - cosh L • (p.toHyperboloid : ℝ × E₃) := by
    rw [Hyperboloid.coe_tangentProjection, hlxy, neg_smul, sub_eq_add_neg]
  have hσ : IsGeodesicSegment σ p q := by
    refine ⟨by simp [σ], ?_, fun s₁ _ s₂ _ ↦ by
      simp only [σ, HyperboloidSpace.dist_geodesicLine, ← sub_mul, abs_mul, abs_of_pos hL, L]⟩
    apply HyperboloidSpace.ext
    rw [show σ 1 = HyperboloidSpace.geodesicLine p v hv (1 * L) from rfl, one_mul,
      HyperboloidSpace.val_geodesicLine]
    change cosh L • (p.toHyperboloid : ℝ × E₃) +
        sinh L • ((sinh L)⁻¹ • (w : ℝ × E₃)) = (q.toHyperboloid : ℝ × E₃)
    rw [smul_smul, mul_inv_cancel₀ hsh.ne', one_smul, hw_val]; abel
  rw [hγ.eqOn hσ ht]
  change ((HyperboloidSpace.geodesicLine p v hv (t * L)).toHyperboloid : ℝ × E₃) = _
  rw [HyperboloidSpace.val_geodesicLine]
  change cosh (t * L) • (p.toHyperboloid : ℝ × E₃) +
      sinh (t * L) • ((sinh L)⁻¹ • (w : ℝ × E₃)) = _
  rw [hw_val]
  have hcoeff : cosh (t * L) - sinh (t * L) * ((sinh L)⁻¹ * cosh L) =
      sinh ((1 - t) * L) / sinh L := by
    rw [show (1 - t) * L = L - t * L by ring, sinh_sub]; field_simp [hsh.ne']
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, ← hcoeff, div_eq_mul_inv]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_sub, smul_smul, ← hcoeff,
      div_eq_mul_inv]; module

private lemma sq_add_sq_weighted_le {a b rp rq : ℝ} (x₀ x₁ y₀ y₁ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hrp : 0 ≤ rp) (hrq : 0 ≤ rq)
    (hx : x₀ ^ 2 + x₁ ^ 2 = rp ^ 2) (hy : y₀ ^ 2 + y₁ ^ 2 = rq ^ 2) :
    (a * x₀ + b * y₀) ^ 2 + (a * x₁ + b * y₁) ^ 2 ≤ (a * rp + b * rq) ^ 2 := by
  have hcs : x₀ * y₀ + x₁ * y₁ ≤ rp * rq := le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg hrp hrq) (by
      rw [mul_pow, ← hx, ← hy]; nlinarith [sq_nonneg (x₀ * y₁ - x₁ * y₀)])
  have hsq : (a * x₀ + b * y₀) ^ 2 + (a * x₁ + b * y₁) ^ 2 =
      a ^ 2 * rp ^ 2 + b ^ 2 * rq ^ 2 + 2 * a * b * (x₀ * y₀ + x₁ * y₁) := by
    rw [← hx, ← hy]; ring
  rw [hsq]; nlinarith [mul_nonneg ha hb]

/-- **Geodesic convexity of closed cylindrical tubes**: `stdCylindricalTube r` is geodesically
convex. -/
theorem isGeodesicallyConvex_stdCylindricalTube (r : ℝ) :
    IsGeodesicallyConvex (stdCylindricalTube r) := by
  rw [isGeodesicallyConvex_iff]; intro γ p q hγ hp hq t ht
  by_cases hpq : p = q
  · subst hpq; rwa [hγ.eqOn (isGeodesicSegment_const p) ht]
  have hr : 0 ≤ r := (distToStdAxis_nonneg p).trans (mem_stdCylindricalTube_iff.mp hp)
  set L := dist p q; have hL : 0 < L := dist_pos.mpr hpq
  have hshL : 0 < sinh L := sinh_pos_iff.mpr hL
  set a := sinh ((1 - t) * L) / sinh L; set b := sinh (t * L) / sinh L
  have ha : 0 ≤ a := div_nonneg
    (sinh_nonneg_iff.mpr (mul_nonneg (sub_nonneg.mpr ht.2) hL.le)) hshL.le
  have hb : 0 ≤ b := div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg ht.1 hL.le)) hshL.le
  have hab : a + b ≤ 1 := by
    rw [← add_div, div_le_one hshL]
    have hsum := sinh_add_sinh_le_sinh_add (mul_nonneg (sub_nonneg.mpr ht.2) hL.le)
      (mul_nonneg ht.1 hL.le)
    rwa [show (1 - t) * L + t * L = L by ring] at hsum
  have hcoord := hyperboloid3_geodesic_coords hpq hγ ht
  set x₀ := (p.toHyperboloid : ℝ × E₃).2 0; set x₁ := (p.toHyperboloid : ℝ × E₃).2 1
  set y₀ := (q.toHyperboloid : ℝ × E₃).2 0; set y₁ := (q.toHyperboloid : ℝ × E₃).2 1
  have hz0 : ((γ t).toHyperboloid : ℝ × E₃).2 0 = a * x₀ + b * y₀ := by
    simpa [x₀, y₀, smul_eq_mul] using congrArg (fun v : ℝ × E₃ ↦ v.2 0) hcoord
  have hz1 : ((γ t).toHyperboloid : ℝ × E₃).2 1 = a * x₁ + b * y₁ := by
    simpa [x₁, y₁, smul_eq_mul] using congrArg (fun v : ℝ × E₃ ↦ v.2 1) hcoord
  have h2d := sq_add_sq_weighted_le x₀ x₁ y₀ y₁ ha hb
    (sinh_nonneg_iff.mpr (distToStdAxis_nonneg p)) (sinh_nonneg_iff.mpr (distToStdAxis_nonneg q))
    (by rw [sinh_distToStdAxis, sq_sqrt (by positivity)])
    (by rw [sinh_distToStdAxis, sq_sqrt (by positivity)])
  have hnn : 0 ≤ a * sinh (distToStdAxis p) + b * sinh (distToStdAxis q) := add_nonneg
    (mul_nonneg ha (sinh_nonneg_iff.mpr (distToStdAxis_nonneg p)))
    (mul_nonneg hb (sinh_nonneg_iff.mpr (distToStdAxis_nonneg q)))
  have hsinh_le : sinh (distToStdAxis (γ t)) ≤ sinh r := by
    rw [sinh_distToStdAxis, hz0, hz1]
    refine (sqrt_le_iff.mpr ⟨hnn, h2d⟩).trans ?_
    have hle1 : a * sinh (distToStdAxis p) + b * sinh (distToStdAxis q) ≤
        a * sinh r + b * sinh r := by
      gcongr <;> exact sinh_le_sinh.mpr (mem_stdCylindricalTube_iff.mp (by assumption))
    exact hle1.trans (by rw [← add_mul]; nlinarith [sinh_nonneg_iff.mpr hr])
  exact mem_stdCylindricalTube_iff.mpr (sinh_le_sinh.mp hsinh_le)

/-- Distance separation from a closed cylindrical tube forces `r + d ≤ distToStdAxis p`. -/
theorem le_distToStdAxis_of_le_dist_tube {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d) {p : H₃}
    (hdist : ∀ q ∈ stdCylindricalTube r, d ≤ dist p q) : r + d ≤ distToStdAxis p := by
  have hrp : r ≤ distToStdAxis p := by
    by_contra hlt; push Not at hlt
    have := hdist p (mem_stdCylindricalTube_iff.mpr hlt.le); rw [dist_self] at this; linarith
  have hpos : 0 < distToStdAxis p := lt_of_le_of_ne (distToStdAxis_nonneg p) fun h0 ↦ by
    have := hdist p (mem_stdCylindricalTube_iff.mpr (by linarith)); rw [dist_self] at this; linarith
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (stdAxisProj p) p
  have hfp : dist (stdAxisProj p) p = distToStdAxis p := by rw [dist_comm, dist_stdAxisProj]
  have ht : r / distToStdAxis p ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hr hpos.le, (div_le_one hpos).mpr hrp⟩
  have hmem : γ (r / distToStdAxis p) ∈ stdCylindricalTube r := by
    have h1 := distToStdAxis_le_dist (stdAxisProj_mem_stdGeodesicAxis p)
      (p := γ (r / distToStdAxis p))
    rw [dist_comm, hγ.dist_source_apply ht, hfp, div_mul_cancel₀ _ hpos.ne'] at h1
    exact mem_stdCylindricalTube_iff.mpr h1
  have hpw := hdist (γ (r / distToStdAxis p)) hmem
  rw [dist_comm, hγ.dist_apply_target ht, hfp, sub_mul, one_mul,
    div_mul_cancel₀ _ hpos.ne'] at hpw; linarith

/-- **Exact Hyperboloid Cylindrical Visibility Theorem**: if $\rho(p) \ge r + d$, $\rho(q) \ge r$
($r, d \ge 0$), $p \ne q$, and $\cosh d(p, q) \cosh r \le \cosh(r + d)$, then every point
$\gamma(t)$ ($t \in [0, 1)$) on the geodesic segment $[p, q]$ has $\rho(\gamma(t)) > r$. -/
theorem distToStdAxis_gt_of_cosh_dist_le {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) {p q : H₃}
    (hp : r + d ≤ distToStdAxis p) (hq : r ≤ distToStdAxis q) (hpq : p ≠ q)
    (hcosh : cosh (dist p q) * cosh r ≤ cosh (r + d))
    {γ : ℝ → H₃} (hγ : IsGeodesicSegment γ p q) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    r < distToStdAxis (γ t) := by
  set L := dist p q; have hL : 0 < L := dist_pos.mpr hpq
  have hshL : 0 < sinh L := sinh_pos_iff.mpr hL
  set u := t * L; have hLu : 0 < L - u := by have := mul_lt_mul_of_pos_right ht.2 hL; linarith
  set a := sinh (L - u) / sinh L; set b := sinh u / sinh L
  have ha : 0 ≤ a := div_nonneg (sinh_nonneg_iff.mpr hLu.le) hshL.le
  have hb : 0 ≤ b := div_nonneg (sinh_nonneg_iff.mpr (mul_nonneg ht.1 hL.le)) hshL.le
  have hcoord := hyperboloid3_geodesic_coords hpq hγ ⟨ht.1, ht.2.le⟩
  rw [show sinh ((1 - t) * L) / sinh L = a by
    dsimp only [a, u]; rw [show (1 - t) * L = L - t * L by ring]] at hcoord
  set p₀ := (p.toHyperboloid : ℝ × E₃).1; set x₀ := (p.toHyperboloid : ℝ × E₃).2 0
  set x₁ := (p.toHyperboloid : ℝ × E₃).2 1; set x₂ := (p.toHyperboloid : ℝ × E₃).2 2
  set q₀ := (q.toHyperboloid : ℝ × E₃).1; set y₀ := (q.toHyperboloid : ℝ × E₃).2 0
  set y₁ := (q.toHyperboloid : ℝ × E₃).2 1; set y₂ := (q.toHyperboloid : ℝ × E₃).2 2
  set z₀ := ((γ t).toHyperboloid : ℝ × E₃).2 0
  set z₁ := ((γ t).toHyperboloid : ℝ × E₃).2 1
  have hz0 : z₀ = a * x₀ + b * y₀ := by
    simpa [z₀, x₀, y₀, smul_eq_mul] using congrArg (fun v : ℝ × E₃ ↦ v.2 0) hcoord
  have hz1 : z₁ = a * x₁ + b * y₁ := by
    simpa [z₁, x₁, y₁, smul_eq_mul] using congrArg (fun v : ℝ × E₃ ↦ v.2 1) hcoord
  have hp_sq := radialNormSq_add_one_eq_time_sub_sq p
  have hq_sq := radialNormSq_add_one_eq_time_sub_sq q
  set cp := cosh (distToStdAxis p); set cq := cosh (distToStdAxis q)
  have hpq0_pos : 0 < p₀ * q₀ - x₂ * y₂ := by
    have hp0 : |x₂| < p₀ := (sq_lt_sq.mp (by
      linarith [sq_nonneg x₀, sq_nonneg x₁, hp_sq])).trans_eq (abs_of_pos p.time_pos)
    have hq0 : |y₂| < q₀ := (sq_lt_sq.mp (by
      linarith [sq_nonneg y₀, sq_nonneg y₁, hq_sq])).trans_eq (abs_of_pos q.time_pos)
    have h1 : x₂ * y₂ ≤ |x₂| * |y₂| := (le_abs_self _).trans_eq (abs_mul x₂ y₂)
    linarith [mul_lt_mul'' hp0 hq0 (abs_nonneg _) (abs_nonneg _)]
  have hrev_cs : cp * cq ≤ p₀ * q₀ - x₂ * y₂ := mul_le_sub_mul_of_sq_sub hpq0_pos.le
    (by dsimp only [cp]; rw [cosh_distToStdAxis, sq_sqrt (radialNormSq_add_one_pos p).le, hp_sq])
    (by dsimp only [cq]; rw [cosh_distToStdAxis, sq_sqrt (radialNormSq_add_one_pos q).le, hq_sq])
  have hL_eq : cosh L = p₀ * q₀ - x₂ * y₂ - (x₀ * y₀ + x₁ * y₁) := by
    have h := HyperboloidSpace.cosh_dist p q
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h; linarith
  have hid_ab : a ^ 2 + b ^ 2 + 2 * a * b * cosh L = 1 := by
    have hc1 : cosh (L - u) ^ 2 = 1 + sinh (L - u) ^ 2 := by linarith [cosh_sq_sub_sinh_sq (L - u)]
    have hc2 : cosh u ^ 2 = 1 + sinh u ^ 2 := by linarith [cosh_sq_sub_sinh_sq u]
    have h1 : sinh (L - u) ^ 2 + sinh u ^ 2 + 2 * sinh (L - u) * sinh u * cosh L = sinh L ^ 2 :=
      calc sinh (L - u) ^ 2 + sinh u ^ 2 + 2 * sinh (L - u) * sinh u * cosh L
          = sinh (L - u) ^ 2 + sinh u ^ 2 + 2 * sinh (L - u) * sinh u *
              (cosh (L - u) * cosh u + sinh (L - u) * sinh u) := by
            rw [← cosh_add, show L - u + u = L by ring]
        _ = (sinh (L - u) * cosh u + cosh (L - u) * sinh u) ^ 2 := by
            rw [add_sq, mul_pow, mul_pow, hc1, hc2]; ring
        _ = sinh L ^ 2 := by rw [← sinh_add, show L - u + u = L by ring]
    dsimp only [a, b]; field_simp [hshL.ne']; linarith
  have hcosh_z : a * cp + b * cq ≤ cosh (distToStdAxis (γ t)) := by
    have hcp1 : cp ^ 2 = 1 + x₀ ^ 2 + x₁ ^ 2 := by
      dsimp only [cp]; rw [cosh_distToStdAxis, sq_sqrt (radialNormSq_add_one_pos p).le]
    have hcq1 : cq ^ 2 = 1 + y₀ ^ 2 + y₁ ^ 2 := by
      dsimp only [cq]; rw [cosh_distToStdAxis, sq_sqrt (radialNormSq_add_one_pos q).le]
    have hmul : 2 * a * b * (cp * cq - cosh L) ≤ 2 * a * b * (x₀ * y₀ + x₁ * y₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hzt_sq : (a * cp + b * cq) ^ 2 ≤ 1 + z₀ ^ 2 + z₁ ^ 2 :=
      calc (a * cp + b * cq) ^ 2 = a ^ 2 * cp ^ 2 + b ^ 2 * cq ^ 2 + 2 * a * b * (cp * cq) := by
            ring
        _ ≤ a ^ 2 * cp ^ 2 + b ^ 2 * cq ^ 2 +
              2 * a * b * (x₀ * y₀ + x₁ * y₁ + cosh L) := by linarith
        _ = (a * x₀ + b * y₀) ^ 2 + (a * x₁ + b * y₁) ^ 2 +
              (a ^ 2 + b ^ 2 + 2 * a * b * cosh L) := by rw [hcp1, hcq1]; ring
        _ = 1 + z₀ ^ 2 + z₁ ^ 2 := by rw [hid_ab, ← hz0, ← hz1]; ring
    rw [cosh_distToStdAxis]; exact le_sqrt_of_sq_le (by linarith)
  have hcp_ge := cosh_le_cosh_of_nonneg (add_nonneg hr hd) hp
  have hcq_ge := cosh_le_cosh_of_nonneg hr hq
  have hid_lin : sinh (L - u) * cosh L + sinh u = cosh (L - u) * sinh L := by
    conv_lhs => rhs; rw [show u = L - (L - u) by ring, sinh_sub]
    ring
  have hfinal_cosh : cosh (L - u) * cosh r ≤ cosh (distToStdAxis (γ t)) :=
    calc cosh (L - u) * cosh r
        = (cosh (L - u) * sinh L / sinh L) * cosh r := by rw [mul_div_cancel_right₀ _ hshL.ne']
      _ = a * (cosh L * cosh r) + b * cosh r := by rw [← hid_lin]; dsimp only [a, b]; ring
      _ ≤ a * cosh (r + d) + b * cosh r := by gcongr
      _ ≤ a * cp + b * cq := by gcongr
      _ ≤ cosh (distToStdAxis (γ t)) := hcosh_z
  have hlt := cosh_lt_cosh.mp ((lt_mul_of_one_lt_left (cosh_pos r)
    (one_lt_cosh.mpr hLu.ne')).trans_le hfinal_cosh)
  rwa [abs_of_nonneg hr, abs_of_nonneg (distToStdAxis_nonneg (γ t))] at hlt

/-- **Sharpness counterexample**: when $\cosh d(p, q) \cosh r > \cosh(r + d)$, the geodesic
segment $[p, q]$ can enter `PaperLib.Geometry.Hyperbolic.openStdCylindricalTube r`. -/
theorem exists_geodesicSegment_mem_openStdCylindricalTube :
    ∃ (r d : ℝ) (p q : H₃) (γ : ℝ → H₃) (t : ℝ), 0 < r ∧ 0 < d ∧
      r + d ≤ distToStdAxis p ∧ r ≤ distToStdAxis q ∧ p ≠ q ∧
        IsGeodesicSegment γ p q ∧ t ∈ Ico (0 : ℝ) 1 ∧
        γ t ∈ openStdCylindricalTube r := by
  let o : H₃ := HyperboloidSpace.origin
  let v : Hyperboloid.tangent o.toHyperboloid := ⟨(0, WithLp.toLp 2 ![-1, 0, 0]), by
    rw [Hyperboloid.mem_tangent, HyperboloidSpace.val_origin]; simp⟩
  have hv_unit : lorentzForm (v : ℝ × E₃) v = 1 := by
    rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [v]
  let σ : ℝ → H₃ := fun s ↦ HyperboloidSpace.geodesicLine o v hv_unit (s - 3 / 2)
  let p : H₃ := σ 0; let q : H₃ := σ (5 / 2)
  let γ : ℝ → H₃ := fun t ↦ σ (t * (5 / 2))
  have hdpq : dist p q = 5 / 2 := by simp [p, q, σ, HyperboloidSpace.dist_geodesicLine]; norm_num
  have hγ : IsGeodesicSegment γ p q := ⟨by simp [γ, p], by simp [γ, q], fun s _ u _ ↦ by
    rw [hdpq]; simp [γ, σ, HyperboloidSpace.dist_geodesicLine, ← sub_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2)]⟩
  have hp_dist : distToStdAxis p = 3 / 2 := by
    dsimp only [distToStdAxis]
    rw [show (p.toHyperboloid : ℝ × E₃).2 0 = sinh (3 / 2) by simp [p, σ, o, v, sinh_neg],
      show (p.toHyperboloid : ℝ × E₃).2 1 = 0 by simp [p, σ, o, v]]
    rw [zero_pow two_ne_zero, add_zero, sqrt_sq (sinh_nonneg_iff.mpr (by norm_num)), arsinh_sinh]
  have hq_dist : distToStdAxis q = 1 := by
    dsimp only [distToStdAxis]
    rw [show (q.toHyperboloid : ℝ × E₃).2 0 = -sinh 1 by simp [q, σ, o, v]; ring_nf,
      show (q.toHyperboloid : ℝ × E₃).2 1 = 0 by simp [q, σ, o, v]]
    rw [neg_sq, zero_pow two_ne_zero, add_zero, sqrt_sq (sinh_nonneg_iff.mpr zero_le_one),
      arsinh_sinh]
  have hpq : p ≠ q := fun heq ↦ by rw [heq, dist_self] at hdpq; norm_num at hdpq
  refine ⟨1, 1 / 2, p, q, γ, 3 / 5, zero_lt_one, by norm_num, by linarith, by linarith, hpq, hγ,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [mem_openStdCylindricalTube_iff, show γ (3 / 5) = o by
    simp [γ, σ, show (3 / 5 : ℝ) * (5 / 2) - 3 / 2 = 0 by norm_num],
    distToStdAxis_eq_zero_iff.mpr (by simp [mem_stdGeodesicAxis_iff, o])]; exact zero_lt_one

end CylindricalTube

end PaperLib.Geometry.Hyperbolic

end
