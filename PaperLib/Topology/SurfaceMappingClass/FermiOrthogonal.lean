/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.SurfaceMappingClass.SeamCollar
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicHexagon

/-!
# Shifted Half-Planes, Klein Convexity, and Orthogonal Fermi Coordinates

This module establishes the hyperbolic-geometric identities connecting Fermi coordinates,
geodesic reflections, orthogonal crossings, and Klein-disk convexity:

1. **Shifted half-planes and Klein-disk convexity**:
   - `shiftedLeftHalfPlane l w₀ := {z : ℍ | -w₀ < ((fermiCoord l).symm z).2}` is the open
     `w₀`-enlargement of `leftHalfPlane l`.
   - `fermiCoord_one_normSq_and_div` recovers `Complex.normSq (z : ℂ) = Real.exp (2 * t)` and
     `z.re / z.im = -Real.sinh r` for `z = fermiCoord 1 (t, r)` from public distance formulas.
   - `convex_kleinVal_shiftedLeftHalfPlane` proves
     `Convex ℝ (kleinVal '' shiftedLeftHalfPlane l w₀)` for every `l : PSL(2, ℝ)` and `w₀ > 0`.
2. **Orthogonal geodesics in Fermi coordinates**:
   - `fermiCoord_eq_geodesicLine_rot` proves
     `fermiCoord l (u₀, r) = geodesicLine (l * dilation u₀ * rotation (π / 4)) r`.
   - `geodesicReflection_rot_fermiCoord` proves that reflection across the orthogonal geodesic
     `l * dilation u₀ * rotation (π / 4)` acts in Fermi coordinates of `l` by
     `(t, r) ↦ (2u₀ - t, r)`.
   - `geodesicReflection_image_leftHalfPlane_eq` and
     `geodesicReflection_image_closure_leftHalfPlane` compute the image of any hyperbolic
     half-plane under any geodesic reflection.
   - `ortho_geodesicLine_eq_fermiCoord_pos` / `_neg` and
     `ortho_fermiCoord_mem_leftHalfPlane_pos` / `_neg` express any orthogonal geodesic in Fermi
     coordinates and characterize `leftHalfPlane l` along it.
-/

public section

noncomputable section

open scoped Real MatrixGroups Topology Pointwise
open Set Metric Topology UpperHalfPlane TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation rotation rotation_add rotation_inv rotation_zero
  pslMk_rotation_pi_div_two)

namespace TauCeti.UpperHalfPlane

/-! ### 1. Shifted Half-Planes and Klein-Disk Convexity -/

section ShiftedHalfPlane

/-- Open `w₀`-enlargement of `leftHalfPlane l` in Fermi coordinates about `l`:
`{z : ℍ | -w₀ < ((fermiCoord l).symm z).2}`. -/
def shiftedLeftHalfPlane (l : PSL(2, ℝ)) (w₀ : ℝ) : Set ℍ :=
  {z : ℍ | -w₀ < ((fermiCoord l).symm z).2}

/-- Unfolding lemma for `shiftedLeftHalfPlane`. -/
theorem shiftedLeftHalfPlane_def (l : PSL(2, ℝ)) (w₀ : ℝ) :
    shiftedLeftHalfPlane l w₀ = {z : ℍ | -w₀ < ((fermiCoord l).symm z).2} := by rfl

/-- Membership in `shiftedLeftHalfPlane l w₀` in Fermi coordinates. -/
theorem mem_shiftedLeftHalfPlane_iff_fermiCoord (l : PSL(2, ℝ)) (w₀ t r : ℝ) :
    fermiCoord l (t, r) ∈ shiftedLeftHalfPlane l w₀ ↔ -w₀ < r := by
  simp [shiftedLeftHalfPlane_def]

/-- `fermiCoord (h * l)` equals `h • fermiCoord l`. -/
theorem fermiCoord_mul_left (h l : PSL(2, ℝ)) (t r : ℝ) :
    fermiCoord (h * l) (t, r) = h • fermiCoord l (t, r) := by
  rw [fermiCoord_apply, fermiCoord_apply, mul_smul]

/-- Left translation shifts `shiftedLeftHalfPlane l w₀` to `shiftedLeftHalfPlane (h * l) w₀`. -/
theorem smul_shiftedLeftHalfPlane (h l : PSL(2, ℝ)) (w₀ : ℝ) :
    h • shiftedLeftHalfPlane l w₀ = shiftedLeftHalfPlane (h * l) w₀ := by
  ext z
  simp only [Set.mem_smul_set, shiftedLeftHalfPlane_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hp : (fermiCoord l).symm w with ⟨t, r⟩
    have hw_eq : fermiCoord l (t, r) = w := by rw [← hp, Homeomorph.apply_symm_apply]
    rw [hp] at hw
    rw [← hw_eq, ← fermiCoord_mul_left, Homeomorph.symm_apply_apply]
    exact hw
  · intro hz
    rcases hp : (fermiCoord (h * l)).symm z with ⟨t, r⟩
    have hz_eq : fermiCoord (h * l) (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
    rw [hp] at hz
    refine ⟨fermiCoord l (t, r), ?_, ?_⟩
    · rw [Homeomorph.symm_apply_apply]; exact hz
    · rw [← fermiCoord_mul_left, hz_eq]

/-- `shiftedLeftHalfPlane l w₀` is open in `ℍ`. -/
theorem isOpen_shiftedLeftHalfPlane (l : PSL(2, ℝ)) (w₀ : ℝ) :
    IsOpen (shiftedLeftHalfPlane l w₀) := by
  rw [shiftedLeftHalfPlane_def]
  exact isOpen_Ioi.preimage (continuous_snd.comp (fermiCoord l).symm.continuous)

/-- For `0 < w₀`, `leftHalfPlane l ⊆ shiftedLeftHalfPlane l w₀`. -/
theorem leftHalfPlane_subset_shiftedLeftHalfPlane (l : PSL(2, ℝ)) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    leftHalfPlane l ⊆ shiftedLeftHalfPlane l w₀ := by
  intro z hz
  rcases hp : (fermiCoord l).symm z with ⟨t, r⟩
  have hz_eq : fermiCoord l (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hz_eq, fermiCoord_mem_leftHalfPlane_iff] at hz
  rw [← hz_eq, mem_shiftedLeftHalfPlane_iff_fermiCoord]
  linarith

/-- Right-multiplying `l` by `dilation τ` shifts the first Fermi coordinate by `τ`. -/
theorem fermiCoord_mul_dilation (l : PSL(2, ℝ)) (τ t r : ℝ) :
    fermiCoord (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))) (t, r) =
      fermiCoord l (t + τ, r) := by
  have h1 := fermiCoord_add_fst 1 t τ r
  rw [one_mul, inv_one, mul_one] at h1
  rw [fermiCoord_mul_left, show fermiCoord ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) (t, r) =
      ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) • fermiCoord 1 (t, r) by
    rw [← fermiCoord_mul_left, mul_one], ← h1, ← fermiCoord_mul_left, mul_one]

/-- Translating `l` along itself by `dilation τ` leaves `shiftedLeftHalfPlane l w₀` unchanged. -/
theorem shiftedLeftHalfPlane_mul_dilation (l : PSL(2, ℝ)) (τ w₀ : ℝ) :
    shiftedLeftHalfPlane (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))) w₀ =
      shiftedLeftHalfPlane l w₀ := by
  ext z
  rcases hp : (fermiCoord l).symm z with ⟨t, r⟩
  have hz_eq : fermiCoord l (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  have hshift : fermiCoord (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ))) (t - τ, r) = z := by
    rw [fermiCoord_mul_dilation, sub_add_cancel, hz_eq]
  rw [← hshift, mem_shiftedLeftHalfPlane_iff_fermiCoord, hshift, ← hz_eq,
    mem_shiftedLeftHalfPlane_iff_fermiCoord]

/-- Exact Euclidean coordinates of `fermiCoord 1 (t, r)`: `|z|² = exp (2 * t)` and
`z.re / z.im = -sinh r`. -/
theorem fermiCoord_one_normSq_and_div (t r : ℝ) :
    let z := fermiCoord 1 (t, r)
    Complex.normSq (z : ℂ) = Real.exp (2 * t) ∧ z.re / z.im = -Real.sinh r := by
  intro z
  have hy : 0 < z.im := UpperHalfPlane.im_pos z
  have hN_pos : 0 < Complex.normSq (z : ℂ) := by
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; nlinarith
  have hcosh_eq : ∀ s : ℝ,
      Real.cosh (t - s) * Real.cosh r =
        (Complex.normSq (z : ℂ) + Real.exp (2 * s)) / (2 * z.im * Real.exp s) := by
    intro s
    have h1 := cosh_dist_fermiCoord_geodesicLine 1 t r s
    change Real.cosh (dist z (geodesicLine 1 s)) = _ at h1
    have hg_re : (geodesicLine 1 s).re = 0 := by rw [geodesicLine_one_apply]; rfl
    have hg_im : (geodesicLine 1 s).im = Real.exp s := by rw [geodesicLine_one_apply]; rfl
    rw [← h1, UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      hg_re, hg_im, sub_zero]
    have h2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by
      rw [show (2 : ℝ) * s = s + s by ring, Real.exp_add]
    have hN : Complex.normSq (z : ℂ) = z.re * z.re + z.im * z.im := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    rw [h2s, hN]
    field_simp [hy.ne', (Real.exp_pos s).ne']
    ring
  let s₀ : ℝ := Real.log √(Complex.normSq (z : ℂ))
  have hexp_s₀ : Real.exp s₀ = √(Complex.normSq (z : ℂ)) := Real.exp_log (Real.sqrt_pos.2 hN_pos)
  have hexp_2s₀ : Real.exp (2 * s₀) = Complex.normSq (z : ℂ) := by
    rw [show (2 : ℝ) * s₀ = s₀ + s₀ by ring, Real.exp_add, hexp_s₀, Real.mul_self_sqrt hN_pos.le]
  have hs₀_val : Real.cosh (t - s₀) * Real.cosh r = √(Complex.normSq (z : ℂ)) / z.im := by
    rw [hcosh_eq s₀, hexp_2s₀, hexp_s₀]
    have hsq_ne : √(Complex.normSq (z : ℂ)) ≠ 0 := (Real.sqrt_pos.2 hN_pos).ne'
    have hmul : √(Complex.normSq (z : ℂ)) * √(Complex.normSq (z : ℂ)) = Complex.normSq (z : ℂ) :=
      Real.mul_self_sqrt hN_pos.le
    field_simp [hy.ne', hsq_ne]; linarith
  have ht_val : Real.cosh r =
      (Complex.normSq (z : ℂ) + Real.exp (2 * t)) / (2 * z.im * Real.exp t) := by
    simpa [sub_self, Real.cosh_zero] using hcosh_eq t
  have hamgm : √(Complex.normSq (z : ℂ)) / z.im ≤ Real.cosh r := by
    rw [ht_val, div_le_div_iff₀ hy (by positivity)]
    have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]
    have hsq : √(Complex.normSq (z : ℂ)) * √(Complex.normSq (z : ℂ)) = Complex.normSq (z : ℂ) :=
      Real.mul_self_sqrt hN_pos.le
    rw [h2t]
    nlinarith [sq_nonneg (√(Complex.normSq (z : ℂ)) - Real.exp t)]
  have hts₀ : t = s₀ := by
    have hle1 : Real.cosh (t - s₀) ≤ 1 := by
      have : Real.cosh (t - s₀) * Real.cosh r ≤ 1 * Real.cosh r := by
        rw [hs₀_val, one_mul]; exact hamgm
      exact le_of_mul_le_mul_right this (Real.cosh_pos r)
    have hle_exp : (Real.exp (t - s₀) - 1) ^ 2 ≤ 0 := by
      rw [Real.cosh_eq, Real.exp_neg] at hle1
      have hep : 0 < Real.exp (t - s₀) := Real.exp_pos _
      have hmul : (Real.exp (t - s₀) + (Real.exp (t - s₀))⁻¹) * Real.exp (t - s₀) ≤
          2 * Real.exp (t - s₀) := by linarith [mul_le_mul_of_nonneg_right hle1 hep.le]
      rw [add_mul, inv_mul_cancel₀ hep.ne'] at hmul
      nlinarith
    have hexp1 : Real.exp (t - s₀) = 1 := by nlinarith [sq_nonneg (Real.exp (t - s₀) - 1)]
    linarith [Real.exp_injective (hexp1.trans Real.exp_zero.symm)]
  have hnorm : Complex.normSq (z : ℂ) = Real.exp (2 * t) := by rw [hts₀, hexp_2s₀]
  have hcosh_r : Real.cosh r = √(Complex.normSq (z : ℂ)) / z.im := by
    rw [← hs₀_val, hts₀, sub_self, Real.cosh_zero, one_mul]
  have hsinh_sq : Real.sinh r ^ 2 = (z.re / z.im) ^ 2 := by
    have h1 : Real.sinh r ^ 2 = Real.cosh r ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq r]
    rw [h1, hcosh_r, div_pow, Real.sq_sqrt hN_pos.le, Complex.normSq_apply,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp [hy.ne']; ring
  have habs : |Real.sinh r| = |z.re / z.im| := by
    have hsq : |Real.sinh r| ^ 2 = |z.re / z.im| ^ 2 := by simpa [sq_abs] using hsinh_sq
    nlinarith [abs_nonneg (Real.sinh r), abs_nonneg (z.re / z.im)]
  refine ⟨hnorm, ?_⟩
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hre_pos : 0 < z.re := by
      have hnotL : z ∉ leftHalfPlane 1 := by
        rw [show z = fermiCoord 1 (t, r) from rfl, fermiCoord_mem_leftHalfPlane_iff]
        linarith
      have hnotA : z ∉ Set.range (geodesicLine 1) := by
        rintro ⟨u, hu⟩
        have hinf := infDist_fermiCoord_range_geodesicLine 1 t r
        have h0 : Metric.infDist z (Set.range (geodesicLine 1)) = 0 :=
          Metric.infDist_zero_of_mem ⟨u, hu⟩
        change Metric.infDist z (Set.range (geodesicLine 1)) = |r| at hinf
        rw [h0] at hinf
        exact hr_neg.ne (abs_eq_zero.mp hinf.symm)
      have huniv : z ∈ rightHalfPlane 1 ∪ Set.range (geodesicLine 1) ∪ leftHalfPlane 1 := by
        rw [rightHalfPlane_union_range_geodesicLine_union_leftHalfPlane]; trivial
      have hR : z ∈ rightHalfPlane 1 :=
        (huniv.resolve_right hnotL).resolve_right hnotA
      simpa [mem_rightHalfPlane_iff] using hR
    have hs_neg : Real.sinh r < 0 := Real.sinh_neg_iff.mpr hr_neg
    rw [abs_of_neg hs_neg, abs_of_pos (div_pos hre_pos hy)] at habs
    linarith
  · have hz0 : z = geodesicLine 1 t := fermiCoord_zero_snd 1 t
    have hre0 : z.re = 0 := by rw [hz0, geodesicLine_one_apply]; rfl
    simp [hre0]
  · have hre_neg : z.re < 0 := by
      have hL : z ∈ leftHalfPlane 1 := (fermiCoord_mem_leftHalfPlane_iff 1 t r).mpr hr_pos
      simpa [mem_leftHalfPlane_iff] using hL
    have hs_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
    rw [abs_of_pos hs_pos, abs_of_neg (div_neg_of_neg_of_pos hre_neg hy)] at habs
    linarith

/-- Characterization of `shiftedLeftHalfPlane 1 w₀` in upper half-plane coordinates. -/
theorem mem_shiftedLeftHalfPlane_one_iff (w₀ : ℝ) (z : ℍ) :
    z ∈ shiftedLeftHalfPlane 1 w₀ ↔ z.re < Real.sinh w₀ * z.im := by
  rcases hp : (fermiCoord 1).symm z with ⟨t, r⟩
  have hz_eq : fermiCoord 1 (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  have hdiv : z.re / z.im = -Real.sinh r := by
    rw [← hz_eq]; exact (fermiCoord_one_normSq_and_div t r).2
  rw [← hz_eq, mem_shiftedLeftHalfPlane_iff_fermiCoord, hz_eq,
    ← div_lt_iff₀ (UpperHalfPlane.im_pos z), hdiv, neg_lt, ← Real.sinh_neg,
    Real.sinh_lt_sinh]

/-- Klein-disk convexity of `shiftedLeftHalfPlane 1 w₀` for `w₀ > 0`. -/
private lemma convex_kleinVal_shiftedLeftHalfPlane_one {w₀ : ℝ} (hw₀ : 0 < w₀) :
    Convex ℝ (kleinVal '' shiftedLeftHalfPlane 1 w₀) := by
  let c : ℝ := Real.sinh w₀
  have hc : 0 < c := Real.sinh_pos_iff.mpr hw₀
  let a : ℝ := (c ^ 2)⁻¹
  have ha : 0 < a := inv_pos.mpr (sq_pos_of_pos hc)
  have heq : kleinVal '' shiftedLeftHalfPlane 1 w₀ =
      {u : ℂ | u.re ^ 2 + u.im ^ 2 + a * (max (-u.im) 0) ^ 2 < 1} := by
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_shiftedLeftHalfPlane_one_iff] at hz
      have hre : (kleinVal z).re =
          (Complex.normSq (z : ℂ) - 1) / (Complex.normSq (z : ℂ) + 1) := by
        rw [kleinVal_def, kleinHomeomorph_re]
      have him : (kleinVal z).im = (-2 * z.re) / (Complex.normSq (z : ℂ) + 1) := by
        rw [kleinVal_def, kleinHomeomorph_im]
      have hden : 0 < Complex.normSq (z : ℂ) + 1 := by linarith [Complex.normSq_nonneg (z : ℂ)]
      have hN : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
      have hnorm : (kleinVal z).re ^ 2 + (kleinVal z).im ^ 2 =
          1 - 4 * z.im ^ 2 / (Complex.normSq (z : ℂ) + 1) ^ 2 := by
        rw [hre, him, hN]; field_simp [hden.ne']; ring
      rw [hnorm]
      by_cases hzr : z.re ≤ 0
      · have him_nn : 0 ≤ (kleinVal z).im := by
          rw [him]; exact div_nonneg (by linarith) hden.le
        rw [max_eq_right (by linarith)]
        have hpos : 0 < 4 * z.im ^ 2 / (Complex.normSq (z : ℂ) + 1) ^ 2 := by
          have : 0 < z.im := UpperHalfPlane.im_pos z
          positivity
        linarith
      · push Not at hzr
        have him_neg : (kleinVal z).im < 0 := by
          rw [him]; exact div_neg_of_neg_of_pos (by linarith) hden
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ -(kleinVal z).im), neg_sq, him]
        have hsq : z.re ^ 2 < c ^ 2 * z.im ^ 2 := by nlinarith [UpperHalfPlane.im_pos z]
        have hcalc : 1 - 4 * z.im ^ 2 / (Complex.normSq (z : ℂ) + 1) ^ 2 +
            a * ((-2 * z.re) / (Complex.normSq (z : ℂ) + 1)) ^ 2 =
            1 + 4 * (z.re ^ 2 - c ^ 2 * z.im ^ 2) /
              (c ^ 2 * (Complex.normSq (z : ℂ) + 1) ^ 2) := by
          dsimp only [a]; field_simp [hc.ne', hden.ne']; ring
        rw [hcalc]
        have hneg : 4 * (z.re ^ 2 - c ^ 2 * z.im ^ 2) /
            (c ^ 2 * (Complex.normSq (z : ℂ) + 1) ^ 2) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith
    · intro hu
      have hball : u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have hnsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hlt1 : ‖u‖ ^ 2 < 1 := by nlinarith [sq_nonneg (max (-u.im) 0)]
        nlinarith [norm_nonneg u]
      let z : ℍ := kleinHomeomorph.symm ⟨u, hball⟩
      have hkz : kleinVal z = u := by simp [z, kleinVal_def]
      refine ⟨z, ?_, hkz⟩
      rw [mem_shiftedLeftHalfPlane_one_iff]
      by_cases hzr : z.re ≤ 0
      · linarith [mul_pos hc (UpperHalfPlane.im_pos z)]
      · push Not at hzr
        have hden : 0 < Complex.normSq (z : ℂ) + 1 := by linarith [Complex.normSq_nonneg (z : ℂ)]
        have hN : Complex.normSq (z : ℂ) = z.re ^ 2 + z.im ^ 2 := by
          rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
        have hre : u.re = (Complex.normSq (z : ℂ) - 1) / (Complex.normSq (z : ℂ) + 1) := by
          rw [← hkz, kleinVal_def, kleinHomeomorph_re]
        have him : u.im = (-2 * z.re) / (Complex.normSq (z : ℂ) + 1) := by
          rw [← hkz, kleinVal_def, kleinHomeomorph_im]
        have him_neg : u.im < 0 := by
          rw [him]; exact div_neg_of_neg_of_pos (by linarith) hden
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ -u.im), neg_sq] at hu
        have hcalc : u.re ^ 2 + u.im ^ 2 + a * u.im ^ 2 =
            1 + 4 * (z.re ^ 2 - c ^ 2 * z.im ^ 2) /
              (c ^ 2 * (Complex.normSq (z : ℂ) + 1) ^ 2) := by
          rw [hre, him, hN]; dsimp only [a]; field_simp [hc.ne', hden.ne']; ring
        rw [hcalc] at hu
        have hneg : 4 * (z.re ^ 2 - c ^ 2 * z.im ^ 2) /
            (c ^ 2 * (Complex.normSq (z : ℂ) + 1) ^ 2) < 0 := by linarith
        have hnum : 4 * (z.re ^ 2 - c ^ 2 * z.im ^ 2) < 0 := by
          by_contra hge; push Not at hge
          exact not_le.mpr hneg (div_nonneg hge (by positivity))
        change z.re < c * z.im
        by_contra hle; push Not at hle
        have hpos_cz : 0 < c * z.im := mul_pos hc (UpperHalfPlane.im_pos z)
        have hsq : (c * z.im) ^ 2 ≤ z.re ^ 2 := by nlinarith
        linarith
  rw [heq]
  intro u₁ hu₁ u₂ hu₂ t₁ t₂ ht₁ ht₂ ht12
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
  have hre : (t₁ • u₁ + t₂ • u₂).re = t₁ * u₁.re + t₂ * u₂.re := by simp
  have him : (t₁ • u₁ + t₂ • u₂).im = t₁ * u₁.im + t₂ * u₂.im := by simp
  rw [hre, him]
  have hsq_re : (t₁ * u₁.re + t₂ * u₂.re) ^ 2 ≤ t₁ * u₁.re ^ 2 + t₂ * u₂.re ^ 2 := by
    have : t₁ * u₁.re ^ 2 + t₂ * u₂.re ^ 2 - (t₁ * u₁.re + t₂ * u₂.re) ^ 2 =
        t₁ * t₂ * (u₁.re - u₂.re) ^ 2 := by
      calc t₁ * u₁.re ^ 2 + t₂ * u₂.re ^ 2 - (t₁ * u₁.re + t₂ * u₂.re) ^ 2
          = (t₁ + t₂) * (t₁ * u₁.re ^ 2 + t₂ * u₂.re ^ 2) - (t₁ * u₁.re + t₂ * u₂.re) ^ 2 := by
            rw [ht12, one_mul]
        _ = t₁ * t₂ * (u₁.re - u₂.re) ^ 2 := by ring
    nlinarith [sq_nonneg (u₁.re - u₂.re), mul_nonneg ht₁ ht₂]
  have hsq_im : (t₁ * u₁.im + t₂ * u₂.im) ^ 2 ≤ t₁ * u₁.im ^ 2 + t₂ * u₂.im ^ 2 := by
    have : t₁ * u₁.im ^ 2 + t₂ * u₂.im ^ 2 - (t₁ * u₁.im + t₂ * u₂.im) ^ 2 =
        t₁ * t₂ * (u₁.im - u₂.im) ^ 2 := by
      calc t₁ * u₁.im ^ 2 + t₂ * u₂.im ^ 2 - (t₁ * u₁.im + t₂ * u₂.im) ^ 2
          = (t₁ + t₂) * (t₁ * u₁.im ^ 2 + t₂ * u₂.im ^ 2) - (t₁ * u₁.im + t₂ * u₂.im) ^ 2 := by
            rw [ht12, one_mul]
        _ = t₁ * t₂ * (u₁.im - u₂.im) ^ 2 := by ring
    nlinarith [sq_nonneg (u₁.im - u₂.im), mul_nonneg ht₁ ht₂]
  let m₁ := max (-u₁.im) 0
  let m₂ := max (-u₂.im) 0
  have hm₁ : 0 ≤ m₁ := le_max_right _ _
  have hm₂ : 0 ≤ m₂ := le_max_right _ _
  have hm_le : max (-(t₁ * u₁.im + t₂ * u₂.im)) 0 ≤ t₁ * m₁ + t₂ * m₂ := by
    refine max_le ?_ (by positivity)
    calc -(t₁ * u₁.im + t₂ * u₂.im) = t₁ * (-u₁.im) + t₂ * (-u₂.im) := by ring
      _ ≤ t₁ * m₁ + t₂ * m₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂)
  have hm_sq : (max (-(t₁ * u₁.im + t₂ * u₂.im)) 0) ^ 2 ≤ t₁ * m₁ ^ 2 + t₂ * m₂ ^ 2 := by
    have h1 : (max (-(t₁ * u₁.im + t₂ * u₂.im)) 0) ^ 2 ≤ (t₁ * m₁ + t₂ * m₂) ^ 2 := by
      nlinarith [le_max_right (-(t₁ * u₁.im + t₂ * u₂.im)) (0 : ℝ)]
    have h2 : (t₁ * m₁ + t₂ * m₂) ^ 2 ≤ t₁ * m₁ ^ 2 + t₂ * m₂ ^ 2 := by
      have : t₁ * m₁ ^ 2 + t₂ * m₂ ^ 2 - (t₁ * m₁ + t₂ * m₂) ^ 2 =
          t₁ * t₂ * (m₁ - m₂) ^ 2 := by
        calc t₁ * m₁ ^ 2 + t₂ * m₂ ^ 2 - (t₁ * m₁ + t₂ * m₂) ^ 2
            = (t₁ + t₂) * (t₁ * m₁ ^ 2 + t₂ * m₂ ^ 2) - (t₁ * m₁ + t₂ * m₂) ^ 2 := by
              rw [ht12, one_mul]
          _ = t₁ * t₂ * (m₁ - m₂) ^ 2 := by ring
      nlinarith [sq_nonneg (m₁ - m₂), mul_nonneg ht₁ ht₂]
    exact h1.trans h2
  have hcomb : t₁ * (u₁.re ^ 2 + u₁.im ^ 2 + a * m₁ ^ 2) +
      t₂ * (u₂.re ^ 2 + u₂.im ^ 2 + a * m₂ ^ 2) < 1 := by
    have h1 : u₁.re ^ 2 + u₁.im ^ 2 + a * m₁ ^ 2 < 1 := hu₁
    have h2 : u₂.re ^ 2 + u₂.im ^ 2 + a * m₂ ^ 2 < 1 := hu₂
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
    · have ht₂1 : t₂ = 1 := by linarith
      rw [ht₂1]; linarith
    · nlinarith
  nlinarith

/-- **Klein-disk convexity of `shiftedLeftHalfPlane l w₀`** for `l : PSL(2, ℝ)` and `w₀ > 0`. -/
theorem convex_kleinVal_shiftedLeftHalfPlane (l : PSL(2, ℝ)) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    Convex ℝ (kleinVal '' shiftedLeftHalfPlane l w₀) := by
  have h1_geod : ∀ z₁ ∈ shiftedLeftHalfPlane 1 w₀, ∀ z₂ ∈ shiftedLeftHalfPlane 1 w₀,
      geodesicSegment z₁ z₂ ⊆ shiftedLeftHalfPlane 1 w₀ := by
    intro z₁ hz₁ z₂ hz₂ w hw
    have hkw : kleinVal w ∈ segment ℝ (kleinVal z₁) (kleinVal z₂) := by
      have hseg := image_kleinHomeomorph_geodesicSegment z₁ z₂
      simpa only [kleinVal_def] using hseg ▸ Set.mem_image_of_mem _ hw
    have hmem := (convex_iff_segment_subset.mp (convex_kleinVal_shiftedLeftHalfPlane_one hw₀))
      ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ hkw
    obtain ⟨w', hw', hww'⟩ := hmem
    exact kleinHomeomorph.injective (Subtype.ext hww') ▸ hw'
  rw [convex_iff_segment_subset]
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ u hu
  have hseg : segment ℝ (kleinVal z₁) (kleinVal z₂) = kleinVal '' geodesicSegment z₁ z₂ := by
    simpa only [kleinVal_def] using (image_kleinHomeomorph_geodesicSegment z₁ z₂).symm
  rw [hseg] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  have hl_eq : shiftedLeftHalfPlane l w₀ = l • shiftedLeftHalfPlane 1 w₀ := by
    rw [smul_shiftedLeftHalfPlane, mul_one]
  rw [hl_eq] at hz₁ hz₂ ⊢
  obtain ⟨y₁, hy₁, rfl⟩ := hz₁
  obtain ⟨y₂, hy₂, rfl⟩ := hz₂
  rw [← smul_geodesicSegment] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  exact ⟨l • y, ⟨y, h1_geod y₁ hy₁ y₂ hy₂ hy, rfl⟩, rfl⟩

end ShiftedHalfPlane

/-! ### 2. Orthogonal Geodesics and Fermi Coordinates -/

section OrthogonalFermi

private lemma pslMk_mul' (A B : SL(2, ℝ)) :
    (↑(A * B) : PSL(2, ℝ)) = (↑A : PSL(2, ℝ)) * (↑B : PSL(2, ℝ)) := rfl

private lemma pslMk_inv' (A : SL(2, ℝ)) :
    (↑A⁻¹ : PSL(2, ℝ)) = ((↑A : PSL(2, ℝ)))⁻¹ := rfl

private lemma pslMk_one' : (↑(1 : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := rfl

/-- Explicit fractional-linear action of `rotation (π / 4)` on `ℍ`. -/
private lemma coe_rotation_pi_div_four_smul (z : ℍ) :
    (((↑(rotation (π / 4)) : PSL(2, ℝ)) • z : ℍ) : ℂ) = ((z : ℂ) + 1) / (-(z : ℂ) + 1) := by
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hc : Real.cos (π / 4) = √2 / 2 := Real.cos_pi_div_four
  have hs : Real.sin (π / 4) = √2 / 2 := Real.sin_pi_div_four
  have hsq2 : (√2 : ℂ) / 2 ≠ 0 := by
    have : (√2 : ℝ) / 2 ≠ 0 := by positivity
    exact_mod_cast this
  simp only [Matrix.SpecialLinearGroup.coe_rotation, hc, hs, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_neg]
  have hnum : (√2 : ℂ) / 2 * (z : ℂ) + (√2 : ℂ) / 2 = ((√2 : ℂ) / 2) * ((z : ℂ) + 1) := by ring
  have hden : -((√2 : ℂ) / 2) * (z : ℂ) + (√2 : ℂ) / 2 = ((√2 : ℂ) / 2) * (-(z : ℂ) + 1) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hsq2]

/-- Explicit fractional-linear action of `rotation (-(π / 4))` on `ℍ`. -/
private lemma coe_rotation_neg_pi_div_four_smul (z : ℍ) :
    (((↑(rotation (-(π / 4))) : PSL(2, ℝ)) • z : ℍ) : ℂ) = ((z : ℂ) - 1) / ((z : ℂ) + 1) := by
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hc : Real.cos (π / 4) = √2 / 2 := Real.cos_pi_div_four
  have hs : Real.sin (π / 4) = √2 / 2 := Real.sin_pi_div_four
  have hsq2 : (√2 : ℂ) / 2 ≠ 0 := by
    have : (√2 : ℝ) / 2 ≠ 0 := by positivity
    exact_mod_cast this
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_neg, Real.sin_neg, hc, hs,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_neg, neg_neg]
  have hnum : (√2 : ℂ) / 2 * (z : ℂ) + -((√2 : ℂ) / 2) = ((√2 : ℂ) / 2) * ((z : ℂ) - 1) := by
    ring
  have hden : (√2 : ℂ) / 2 * (z : ℂ) + (√2 : ℂ) / 2 = ((√2 : ℂ) / 2) * ((z : ℂ) + 1) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hsq2]

/-- Explicit fractional-linear action of `pslS` on `ℍ`: `pslS • z = -1 / z`. -/
private lemma coe_pslS_smul' (z : ℍ) :
    ((pslS • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [← pslMk_rotation_pi_div_two, UpperHalfPlane.pslMk_smul,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_neg, zero_mul, zero_add, add_zero, neg_one_mul]
  rw [div_neg, neg_div]

/-- The Fermi radial curve `r ↦ fermiCoord l (u₀, r)` is the oriented geodesic line
`geodesicLine (l * dilation u₀ * rotation (π / 4)) r`. -/
theorem fermiCoord_eq_geodesicLine_rot (l : PSL(2, ℝ)) (u₀ r : ℝ) :
    fermiCoord l (u₀, r) =
      geodesicLine (l * ((dilation u₀ : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ))) r := by
  have h0 : fermiCoord 1 (0, r) = geodesicLine ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) r := by
    let z : ℍ := geodesicLine ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) r
    have hsm : z = ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) • geodesicLine 1 r := by
      dsimp only [z]; rw [smul_geodesicLine, mul_one]
    let e : ℝ := Real.exp r
    have he_pos : 0 < e := Real.exp_pos r
    have hden_pos : 0 < 1 + e ^ 2 := by positivity
    have hmul : (Complex.I * (e : ℂ) + 1) / (-(Complex.I * (e : ℂ)) + 1) =
        (((1 - e ^ 2) / (1 + e ^ 2) : ℝ) : ℂ) +
          (((2 * e) / (1 + e ^ 2) : ℝ) : ℂ) * Complex.I := by
      have hd : (-(Complex.I * (e : ℂ)) + 1) ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_im, Complex.I_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.zero_im, mul_zero,
          one_mul, zero_add, add_zero] at him
        linarith
      rw [div_eq_iff hd]
      have hd' : (1 + (e : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast hden_pos.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
      field_simp [hd']
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hz_coe : (z : ℂ) =
        (((1 - e ^ 2) / (1 + e ^ 2) : ℝ) : ℂ) +
          (((2 * e) / (1 + e ^ 2) : ℝ) : ℂ) * Complex.I := by
      rw [hsm, coe_rotation_pi_div_four_smul]
      have hg1 : ((geodesicLine 1 r : ℍ) : ℂ) = Complex.I * (e : ℂ) := by
        apply Complex.ext
        · change (geodesicLine 1 r).re = _
          rw [geodesicLine_one_apply]
          simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, sub_zero]; rfl
        · change (geodesicLine 1 r).im = _
          rw [geodesicLine_one_apply]
          simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, zero_add]; rfl
      rw [hg1]
      exact hmul
    have hre : z.re = (1 - e ^ 2) / (1 + e ^ 2) := by
      have h0 := congrArg Complex.re hz_coe
      simpa only [UpperHalfPlane.coe_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
        add_zero] using h0
    have him : z.im = (2 * e) / (1 + e ^ 2) := by
      have h0 := congrArg Complex.im hz_coe
      simpa only [UpperHalfPlane.coe_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
        zero_add, add_zero] using h0
    have hre_im : Complex.normSq (z : ℂ) = 1 ∧ z.re / z.im = -Real.sinh r := by
      refine ⟨?_, ?_⟩
      · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, him]
        field_simp [hden_pos.ne']; ring
      · rw [hre, him, Real.sinh_eq, Real.exp_neg]
        change ((1 - e ^ 2) / (1 + e ^ 2)) / (2 * e / (1 + e ^ 2)) = -((e - e⁻¹) / 2)
        field_simp [hden_pos.ne', he_pos.ne']; ring
    rcases hp : (fermiCoord 1).symm z with ⟨t', r'⟩
    have hz_eq : fermiCoord 1 (t', r') = z := by rw [← hp, Homeomorph.apply_symm_apply]
    have hnd := fermiCoord_one_normSq_and_div t' r'
    change Complex.normSq (fermiCoord 1 (t', r') : ℂ) = Real.exp (2 * t') ∧
      (fermiCoord 1 (t', r')).re / (fermiCoord 1 (t', r')).im = -Real.sinh r' at hnd
    rw [hz_eq] at hnd
    have ht' : t' = 0 := by
      have : Real.exp (2 * t') = Real.exp 0 := by rw [Real.exp_zero, ← hnd.1, hre_im.1]
      linarith [Real.exp_injective this]
    have hr' : r' = r := Real.sinh_injective (by linarith [hnd.2, hre_im.2])
    exact (by rw [← ht', ← hr'] : fermiCoord 1 (0, r) = fermiCoord 1 (t', r')).trans hz_eq
  have hshift : fermiCoord 1 (u₀, r) =
      ((dilation u₀ : SL(2, ℝ)) : PSL(2, ℝ)) • fermiCoord 1 (0, r) := by
    have := fermiCoord_add_fst 1 0 u₀ r
    simpa [one_mul, inv_one, mul_one, zero_add] using this
  rw [show fermiCoord l (u₀, r) = l • fermiCoord 1 (u₀, r) by
    rw [← fermiCoord_mul_left, mul_one], hshift, h0, smul_geodesicLine, smul_geodesicLine,
    mul_assoc]

/-- Reflection across `l * dilation u₀ * rotation (π / 4)` acts in Fermi coordinates of `l` by
`(t, r) ↦ (2 * u₀ - t, r)`. -/
theorem geodesicReflection_rot_fermiCoord (l : PSL(2, ℝ)) (u₀ t r : ℝ) :
    geodesicReflection (l * ((dilation u₀ : SL(2, ℝ)) : PSL(2, ℝ)) *
        ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ))) (fermiCoord l (t, r)) =
      fermiCoord l (2 * u₀ - t, r) := by
  have h0 : ∀ s r : ℝ,
      geodesicReflection ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) (fermiCoord 1 (s, r)) =
        fermiCoord 1 (-s, r) := by
    intro s r
    let z : ℍ := fermiCoord 1 (s, r)
    let w : ℍ := geodesicReflection ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) z
    have hN_pos : 0 < Complex.normSq (z : ℂ) := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      nlinarith [UpperHalfPlane.im_pos z]
    have hwc : (w : ℂ) = (z : ℂ) / (Complex.normSq (z : ℂ) : ℂ) := by
      dsimp only [w]
      rw [geodesicReflection_apply]
      have hrot_inv : (((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
          ((rotation (-(π / 4)) : SL(2, ℝ)) : PSL(2, ℝ)) := by
        rw [← pslMk_inv', rotation_inv]
      let u : ℍ := (((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ • z
      have hu_coe : (u : ℂ) = ((z : ℂ) - 1) / ((z : ℂ) + 1) := by
        dsimp only [u]; rw [hrot_inv, coe_rotation_neg_pi_div_four_smul]
      let v : ℍ := imaginaryAxisReflection u
      have hv_coe : (v : ℂ) = -(starRingEnd ℂ (u : ℂ)) := by
        apply Complex.ext
        · simp [v, imaginaryAxisReflection_re]
        · simp [v, imaginaryAxisReflection_im]
      have hzc1 : starRingEnd ℂ (z : ℂ) + 1 ≠ 0 := by
        intro h; have him := congrArg Complex.im h
        simp only [Complex.add_im, Complex.conj_im, Complex.one_im, Complex.zero_im,
          UpperHalfPlane.coe_im, add_zero] at him
        exact (UpperHalfPlane.im_pos z).ne' (neg_eq_zero.mp him)
      have hzc0 : starRingEnd ℂ (z : ℂ) ≠ 0 := by
        intro h; have him := congrArg Complex.im h
        simp only [Complex.conj_im, Complex.zero_im, UpperHalfPlane.coe_im] at him
        exact (UpperHalfPlane.im_pos z).ne' (neg_eq_zero.mp him)
      have hz0 : (z : ℂ) ≠ 0 := by
        intro h; have him := congrArg Complex.im h
        simp only [Complex.zero_im, UpperHalfPlane.coe_im] at him
        exact (UpperHalfPlane.im_pos z).ne' him
      have hv_val : (v : ℂ) = (1 - starRingEnd ℂ (z : ℂ)) / (starRingEnd ℂ (z : ℂ) + 1) := by
        rw [hv_coe, hu_coe, map_div₀, map_sub, map_add, map_one]; ring
      change ((((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) • v : ℍ) : ℂ) = _
      rw [coe_rotation_pi_div_four_smul, hv_val]
      have hnsq_eq : (Complex.normSq (z : ℂ) : ℂ) = (z : ℂ) * starRingEnd ℂ (z : ℂ) :=
        (Complex.mul_conj (z : ℂ)).symm
      rw [hnsq_eq]
      field_simp [hzc1, hzc0, hz0]; ring
    have hw_nd : Complex.normSq (w : ℂ) = Real.exp (2 * (-s)) ∧ w.re / w.im = -Real.sinh r := by
      have hz_nd := fermiCoord_one_normSq_and_div s r
      change Complex.normSq (z : ℂ) = Real.exp (2 * s) ∧ z.re / z.im = -Real.sinh r at hz_nd
      have hre : w.re = z.re / Complex.normSq (z : ℂ) := by
        have := congrArg Complex.re hwc
        simpa [Complex.div_ofReal_re] using this
      have him : w.im = z.im / Complex.normSq (z : ℂ) := by
        have := congrArg Complex.im hwc
        simpa [Complex.div_ofReal_im] using this
      refine ⟨?_, ?_⟩
      · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, him]
        have hN : Complex.normSq (z : ℂ) = z.re * z.re + z.im * z.im := by
          rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
        have h1 : (z.re / Complex.normSq (z : ℂ)) * (z.re / Complex.normSq (z : ℂ)) +
            (z.im / Complex.normSq (z : ℂ)) * (z.im / Complex.normSq (z : ℂ)) =
            1 / Complex.normSq (z : ℂ) := by
          have : z.re * z.re + z.im * z.im = Complex.normSq (z : ℂ) := hN.symm
          field_simp [hN_pos.ne']; linarith
        rw [h1, hz_nd.1, show 2 * (-s) = -(2 * s) by ring, Real.exp_neg, one_div]
      · rw [hre, him, div_div_div_cancel_right₀ hN_pos.ne']
        exact hz_nd.2
    rcases hp : (fermiCoord 1).symm w with ⟨t', r'⟩
    have hw_eq : fermiCoord 1 (t', r') = w := by rw [← hp, Homeomorph.apply_symm_apply]
    have hnd := fermiCoord_one_normSq_and_div t' r'
    change Complex.normSq (fermiCoord 1 (t', r') : ℂ) = Real.exp (2 * t') ∧
      (fermiCoord 1 (t', r')).re / (fermiCoord 1 (t', r')).im = -Real.sinh r' at hnd
    rw [hw_eq] at hnd
    have ht' : t' = -s := by linarith [Real.exp_injective (hnd.1.symm.trans hw_nd.1)]
    have hr' : r' = r := Real.sinh_injective (by linarith [hnd.2, hw_nd.2])
    exact hw_eq.symm.trans (by rw [ht', hr'])
  let a : PSL(2, ℝ) := l * ((dilation u₀ : SL(2, ℝ)) : PSL(2, ℝ))
  have htr : ∀ x : ℝ, fermiCoord l (x, r) = a • fermiCoord 1 (x - u₀, r) := fun x ↦ by
    have h1 := fermiCoord_add_fst 1 (x - u₀) u₀ r
    rw [sub_add_cancel, one_mul, inv_one, mul_one] at h1
    rw [show fermiCoord l (x, r) = l • fermiCoord 1 (x, r) by
      rw [← fermiCoord_mul_left, mul_one], h1, ← mul_smul]
  rw [htr t, htr (2 * u₀ - t)]
  have href : geodesicReflection (a * ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ)))
      (a • fermiCoord 1 (t - u₀, r)) =
      a • geodesicReflection ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ))
        (fermiCoord 1 (t - u₀, r)) := by
    simp only [geodesicReflection_apply, mul_inv_rev, mul_smul, inv_smul_smul]
  rw [href, h0 (t - u₀) r, show -(t - u₀) = 2 * u₀ - t - u₀ by ring]

private lemma pslConjJ_smul_imag (g : PSL(2, ℝ)) (z : ℍ) :
    pslConjJ g • imaginaryAxisReflection z = imaginaryAxisReflection (g • z) := by
  rw [imaginaryAxisReflection_apply, imaginaryAxisReflection_apply, J_smul_smul]

/-- The image of `leftHalfPlane h` under `geodesicReflection g` is an explicit left half-plane. -/
theorem geodesicReflection_image_leftHalfPlane_eq (g h : PSL(2, ℝ)) :
    geodesicReflection g '' leftHalfPlane h =
      leftHalfPlane (g * pslConjJ (g⁻¹ * h) * pslS) := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [geodesicReflection_apply, leftHalfPlane_mul_pslS, ← smul_rightHalfPlane,
      Set.smul_mem_smul_set_iff, mem_rightHalfPlane_iff]
    have hwL : ((g⁻¹ * h)⁻¹ • (g⁻¹ • w)).re < 0 := by
      have hw1 : h⁻¹ • w ∈ leftHalfPlane 1 := by
        rw [← smul_mem_smul_set_iff (a := h), smul_inv_smul, smul_leftHalfPlane, mul_one]
        exact hw
      have hre : (h⁻¹ • w).re < 0 := by simpa [mem_leftHalfPlane_iff] using hw1
      simpa [mul_inv_rev, mul_smul, inv_smul_smul] using hre
    have hconj : (pslConjJ (g⁻¹ * h))⁻¹ • imaginaryAxisReflection (g⁻¹ • w) =
        imaginaryAxisReflection ((g⁻¹ * h)⁻¹ • (g⁻¹ • w)) := by
      rw [← map_inv, pslConjJ_smul_imag]
    rw [hconj, imaginaryAxisReflection_re]
    linarith
  · intro hz
    refine ⟨geodesicReflection g z, ?_, geodesicReflection_geodesicReflection g z⟩
    rw [leftHalfPlane_mul_pslS, ← smul_rightHalfPlane] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rw [geodesicReflection_apply, inv_smul_smul, mem_leftHalfPlane_iff]
    rw [mem_rightHalfPlane_iff] at hu
    have hconj : h⁻¹ • (g • imaginaryAxisReflection u) =
        imaginaryAxisReflection ((pslConjJ (g⁻¹ * h))⁻¹ • u) := by
      rw [← mul_smul, show h⁻¹ * g = (g⁻¹ * h)⁻¹ by group, ← pslConjJ_smul_imag,
        map_inv, pslConjJ_pslConjJ]
    rw [hconj, imaginaryAxisReflection_re]
    linarith

/-- The image of `closure (leftHalfPlane h)` under `geodesicReflection g` is a closed left
half-plane. -/
theorem geodesicReflection_image_closure_leftHalfPlane (g h : PSL(2, ℝ)) :
    geodesicReflection g '' closure (leftHalfPlane h) =
      closure (leftHalfPlane (g * pslConjJ (g⁻¹ * h) * pslS)) := by
  rw [← geodesicReflection_image_leftHalfPlane_eq g h]
  exact (geodesicReflection g).toHomeomorph.image_closure (leftHalfPlane h)

/-- Two elements of `PSL(2, ℝ)` with the same oriented `geodesicLine` are equal. -/
private lemma eq_of_geodesicLine_eq' {a b : PSL(2, ℝ)}
    (h : ∀ s : ℝ, geodesicLine a s = geodesicLine b s) : a = b := by
  have hI : (a⁻¹ * b) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, inv_smul_eq_iff, ← geodesicLine_zero a, ← geodesicLine_zero b, h 0]
  obtain ⟨θ, hθ⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hI
  have h1 : ((rotation θ : SL(2, ℝ)) : PSL(2, ℝ)) • geodesicLine 1 1 = geodesicLine 1 1 := by
    rw [← hθ, mul_smul, inv_smul_eq_iff,
      show b • geodesicLine 1 1 = geodesicLine b 1 by rw [smul_geodesicLine, mul_one],
      show a • geodesicLine 1 1 = geodesicLine a 1 by rw [smul_geodesicLine, mul_one], h 1]
  let cs : ℝ := Real.cos θ
  let sn : ℝ := Real.sin θ
  let e : ℝ := Real.exp 1
  have hg1 : ((geodesicLine 1 1 : ℍ) : ℂ) = (e : ℂ) * Complex.I := by
    apply Complex.ext
    · change (geodesicLine 1 1).re = _
      rw [geodesicLine_one_apply]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero]; rfl
    · change (geodesicLine 1 1).im = _
      rw [geodesicLine_one_apply]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, zero_mul, add_zero]; rfl
  have hcoe : (((cs : ℂ) * ((e : ℂ) * Complex.I) + (sn : ℂ)) /
      (-(sn : ℂ) * ((e : ℂ) * Complex.I) + (cs : ℂ))) = (e : ℂ) * Complex.I := by
    have h0 := congrArg (fun w : ℍ ↦ (w : ℂ)) h1
    rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply, hg1] at h0
    simpa only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply,
      Complex.ofReal_neg] using h0
  have hden : (-(sn : ℂ) * ((e : ℂ) * Complex.I) + (cs : ℂ)) ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      mul_zero, sub_zero, zero_mul, neg_zero, zero_add] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, zero_mul,
      add_zero, mul_one, neg_zero] at him
    have hs0 : sn = 0 := by
      have : sn * e = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (Real.exp_pos 1).ne'
    have hcs := Real.sin_sq_add_cos_sq θ
    change sn ^ 2 + cs ^ 2 = 1 at hcs
    rw [hs0, hre] at hcs; norm_num at hcs
  have hmul := (div_eq_iff hden).1 hcoe
  have hre := congrArg Complex.re hmul
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, neg_zero] at hre
  have he2 : e * e ≠ 1 := by
    have : (1 : ℝ) < e := Real.one_lt_exp_iff.2 zero_lt_one
    nlinarith
  have hsin0 : sn = 0 := by
    have : sn * (1 - e * e) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 he2.symm)
  have hcos_sq : cs ^ 2 = 1 := by
    have hcs := Real.sin_sq_add_cos_sq θ
    change sn ^ 2 + cs ^ 2 = 1 at hcs
    rw [hsin0] at hcs; linarith
  have hrot1 : ((rotation θ : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
    rcases sq_eq_one_iff.1 hcos_sq with hc1 | hc1
    · have : rotation θ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_rotation, show Real.sin θ = 0 from hsin0,
            show Real.cos θ = 1 from hc1]
      rw [this, pslMk_one']
    · have : rotation θ = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_rotation, show Real.sin θ = 0 from hsin0,
            show Real.cos θ = -1 from hc1]
      rw [this]
      exact (QuotientGroup.eq_one_iff (-1 : SL(2, ℝ))).2 (by simp)
  rw [hrot1] at hθ
  exact eq_of_inv_mul_eq_one hθ

/-- If `m` is orthogonal to `l`, crosses `l` at `geodesicLine m t₀ = geodesicLine l u₀`, and
`geodesicLine m t₁ ∈ leftHalfPlane l` for some `t₁ > t₀`, then
`geodesicLine m t = fermiCoord l (u₀, t - t₀)` for all `t : ℝ`. -/
theorem ortho_geodesicLine_eq_fermiCoord_pos {l m : PSL(2, ℝ)} (horth : AreOrthogonal l m)
    {t₀ u₀ t₁ : ℝ} (hpt : geodesicLine m t₀ = geodesicLine l u₀) (ht₁ : t₀ < t₁)
    (hleft : geodesicLine m t₁ ∈ leftHalfPlane l) :
    ∀ t : ℝ, geodesicLine m t = fermiCoord l (u₀, t - t₀) := by
  obtain ⟨u, hrange⟩ := (areOrthogonal_iff_exists_range_eq l m).mp horth
  let k : PSL(2, ℝ) := l * ((dilation u : SL(2, ℝ)) : PSL(2, ℝ)) *
    ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ))
  have hu_eq : u = u₀ := by
    have hmem_k : geodesicLine l u ∈ Set.range (geodesicLine k) :=
      ⟨0, by rw [← fermiCoord_eq_geodesicLine_rot, fermiCoord_zero_snd]⟩
    have hmem_m : geodesicLine l u ∈ Set.range (geodesicLine m) := hrange ▸ hmem_k
    have h1 := orthoInter_eq_of_mem horth ⟨u, rfl⟩ hmem_m
    have h2 := orthoInter_eq_of_mem horth ⟨u₀, rfl⟩ ⟨t₀, hpt⟩
    exact (isometry_geodesicLine l).injective (h1.trans h2.symm)
  subst hu_eq
  rcases exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hrange.symm with
    ⟨s, hm⟩ | ⟨s, hm⟩
  · have hs : s = -t₀ := by
      have h0 : geodesicLine k (s + t₀) = geodesicLine k 0 := by
        rw [← geodesicLine_mul_dilation, ← hm, hpt, ← fermiCoord_eq_geodesicLine_rot,
          fermiCoord_zero_snd]
      linarith [(isometry_geodesicLine k).injective h0]
    intro t
    rw [hm, geodesicLine_mul_dilation, hs, fermiCoord_eq_geodesicLine_rot]
    congr 1; ring
  · exfalso
    have h0 : geodesicLine k (-(s + t₀)) = geodesicLine k 0 := by
      rw [← geodesicLine_mul_pslS, ← geodesicLine_mul_dilation, ← hm, hpt,
        ← fermiCoord_eq_geodesicLine_rot, fermiCoord_zero_snd]
    have hs : s + t₀ = 0 := by linarith [(isometry_geodesicLine k).injective h0]
    have hm_t₁ : geodesicLine m t₁ = fermiCoord l (u, -(s + t₁)) := by
      rw [hm, geodesicLine_mul_dilation, geodesicLine_mul_pslS, fermiCoord_eq_geodesicLine_rot]
    rw [hm_t₁, fermiCoord_mem_leftHalfPlane_iff] at hleft
    linarith

/-- Reversed orientation version of `ortho_geodesicLine_eq_fermiCoord_pos`: if `t₁ < t₀` and
`geodesicLine m t₁ ∈ leftHalfPlane l`, then `geodesicLine m t = fermiCoord l (u₀, t₀ - t)`. -/
theorem ortho_geodesicLine_eq_fermiCoord_neg {l m : PSL(2, ℝ)} (horth : AreOrthogonal l m)
    {t₀ u₀ t₁ : ℝ} (hpt : geodesicLine m t₀ = geodesicLine l u₀) (ht₁ : t₁ < t₀)
    (hleft : geodesicLine m t₁ ∈ leftHalfPlane l) :
    ∀ t : ℝ, geodesicLine m t = fermiCoord l (u₀, t₀ - t) := by
  have horth' : AreOrthogonal l (m * pslS) :=
    (areOrthogonal_of_range_eq rfl (range_geodesicLine_mul_pslS m).symm).mp horth
  have hpt' : geodesicLine (m * pslS) (-t₀) = geodesicLine l u₀ := by
    rw [geodesicLine_mul_pslS, neg_neg]; exact hpt
  have hleft' : geodesicLine (m * pslS) (-t₁) ∈ leftHalfPlane l := by
    rw [geodesicLine_mul_pslS, neg_neg]; exact hleft
  have h := ortho_geodesicLine_eq_fermiCoord_pos horth' hpt' (neg_lt_neg ht₁) hleft'
  intro t
  have := h (-t)
  rw [geodesicLine_mul_pslS, neg_neg] at this
  rw [this]; congr 2; ring

/-- In Fermi coordinates of an orthogonal geodesic `m` oriented into `leftHalfPlane l` at `t₀`,
`fermiCoord m (t, r) ∈ leftHalfPlane l ↔ t₀ < t`. -/
theorem ortho_fermiCoord_mem_leftHalfPlane_pos {l m : PSL(2, ℝ)} (horth : AreOrthogonal l m)
    {t₀ u₀ t₁ : ℝ} (hpt : geodesicLine m t₀ = geodesicLine l u₀) (ht₁ : t₀ < t₁)
    (hleft : geodesicLine m t₁ ∈ leftHalfPlane l) (t r : ℝ) :
    fermiCoord m (t, r) ∈ leftHalfPlane l ↔ t₀ < t := by
  have hline := ortho_geodesicLine_eq_fermiCoord_pos horth hpt ht₁ hleft
  have hm_eq : m * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) *
      ((rotation (-π / 4) : SL(2, ℝ)) : PSL(2, ℝ)) =
      l * ((dilation u₀ : SL(2, ℝ)) : PSL(2, ℝ)) := by
    have hgeod : ∀ s : ℝ, geodesicLine (m * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) s =
        geodesicLine (l * ((dilation u₀ : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((rotation (π / 4) : SL(2, ℝ)) : PSL(2, ℝ))) s := fun s ↦ by
      rw [geodesicLine_mul_dilation, hline (t₀ + s), add_sub_cancel_left,
        fermiCoord_eq_geodesicLine_rot]
    have hmt := eq_of_geodesicLine_eq' hgeod
    rw [hmt, mul_assoc, ← pslMk_mul', ← rotation_add,
      show π / 4 + -π / 4 = 0 by ring, rotation_zero, pslMk_one', mul_one]
  rw [← leftHalfPlane_mul_dilation l u₀, ← hm_eq,
    ← fermiCoord_fst_gt_iff_mem_leftHalfPlane m t₀ t r]

/-- Reversed orientation version of `ortho_fermiCoord_mem_leftHalfPlane_pos`: if `t₁ < t₀` and
`geodesicLine m t₁ ∈ leftHalfPlane l`, then `fermiCoord m (t, r) ∈ leftHalfPlane l ↔ t < t₀`. -/
theorem ortho_fermiCoord_mem_leftHalfPlane_neg {l m : PSL(2, ℝ)} (horth : AreOrthogonal l m)
    {t₀ u₀ t₁ : ℝ} (hpt : geodesicLine m t₀ = geodesicLine l u₀) (ht₁ : t₁ < t₀)
    (hleft : geodesicLine m t₁ ∈ leftHalfPlane l) (t r : ℝ) :
    fermiCoord m (t, r) ∈ leftHalfPlane l ↔ t < t₀ := by
  have horth' : AreOrthogonal l (m * pslS) :=
    (areOrthogonal_of_range_eq rfl (range_geodesicLine_mul_pslS m).symm).mp horth
  have hpt' : geodesicLine (m * pslS) (-t₀) = geodesicLine l u₀ := by
    rw [geodesicLine_mul_pslS, neg_neg]; exact hpt
  have hleft' : geodesicLine (m * pslS) (-t₁) ∈ leftHalfPlane l := by
    rw [geodesicLine_mul_pslS, neg_neg]; exact hleft
  have hpslS : fermiCoord (m * pslS) (-t, -r) = fermiCoord m (t, r) := by
    have h1 : fermiCoord pslS (-t, -r) = fermiCoord 1 (t, r) := by
      let z := fermiCoord pslS (-t, -r)
      let y := fermiCoord 1 (-t, -r)
      have hz_eq : z = pslS • y := by
        dsimp only [z, y]; rw [← fermiCoord_mul_left, mul_one]
      have hnd := fermiCoord_one_normSq_and_div (-t) (-r)
      change Complex.normSq (y : ℂ) = Real.exp (2 * -t) ∧ y.re / y.im = -Real.sinh (-r) at hnd
      have hw : (z : ℂ) = -1 / (y : ℂ) := by rw [hz_eq]; exact coe_pslS_smul' y
      have hN_pos : 0 < Complex.normSq (y : ℂ) := by
        rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
        nlinarith [UpperHalfPlane.im_pos y]
      have hfrac : -1 / (y : ℂ) = -(starRingEnd ℂ (y : ℂ)) / (Complex.normSq (y : ℂ) : ℂ) := by
        have hmul : (y : ℂ) * starRingEnd ℂ (y : ℂ) = (Complex.normSq (y : ℂ) : ℂ) :=
          Complex.mul_conj _
        have hy0 : (y : ℂ) ≠ 0 := by
          intro h; have him := congrArg Complex.im h
          simp only [Complex.zero_im, UpperHalfPlane.coe_im] at him
          exact (UpperHalfPlane.im_pos y).ne' him
        have hN0 : (Complex.normSq (y : ℂ) : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
        field_simp [hy0, hN0]; linear_combination hmul
      have hre : z.re = -y.re / Complex.normSq (y : ℂ) := by
        have := congrArg Complex.re (hw.trans hfrac)
        simpa [Complex.div_ofReal_re] using this
      have him : z.im = y.im / Complex.normSq (y : ℂ) := by
        have := congrArg Complex.im (hw.trans hfrac)
        simpa [Complex.div_ofReal_im] using this
      have hz_nd : Complex.normSq (z : ℂ) = Real.exp (2 * t) ∧ z.re / z.im = -Real.sinh r := by
        refine ⟨?_, ?_⟩
        · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, him]
          have hN : y.re * y.re + y.im * y.im = Complex.normSq (y : ℂ) :=
            (Complex.normSq_apply (y : ℂ)).symm
          have hcalc : (-y.re / Complex.normSq (y : ℂ)) * (-y.re / Complex.normSq (y : ℂ)) +
              (y.im / Complex.normSq (y : ℂ)) * (y.im / Complex.normSq (y : ℂ)) =
              1 / Complex.normSq (y : ℂ) := by
            field_simp [hN_pos.ne']; linarith
          rw [hcalc, hnd.1, show 2 * (-t) = -(2 * t) by ring, Real.exp_neg, one_div, inv_inv]
        · rw [hre, him, div_div_div_cancel_right₀ hN_pos.ne', neg_div, hnd.2, Real.sinh_neg,
            neg_neg]
      rcases hp : (fermiCoord 1).symm z with ⟨t', r'⟩
      have hze : fermiCoord 1 (t', r') = z := by rw [← hp, Homeomorph.apply_symm_apply]
      have hnd' := fermiCoord_one_normSq_and_div t' r'
      change Complex.normSq (fermiCoord 1 (t', r') : ℂ) = Real.exp (2 * t') ∧
        (fermiCoord 1 (t', r')).re / (fermiCoord 1 (t', r')).im = -Real.sinh r' at hnd'
      rw [hze] at hnd'
      have ht' : t' = t := by linarith [Real.exp_injective (hnd'.1.symm.trans hz_nd.1)]
      have hr' : r' = r := Real.sinh_injective (by linarith [hnd'.2, hz_nd.2])
      exact hze.symm.trans (by rw [ht', hr'])
    rw [fermiCoord_mul_left, h1, ← fermiCoord_mul_left, mul_one]
  rw [← hpslS, ortho_fermiCoord_mem_leftHalfPlane_pos horth' hpt' (neg_lt_neg ht₁) hleft',
    neg_lt_neg_iff]

end OrthogonalFermi

end TauCeti.UpperHalfPlane
