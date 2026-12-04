module

public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Genus 0 and Genus 1 Polygonal Surface Models

This module proves explicit homeomorphisms identifying the standard polygonal surface quotients
for the 2-sphere and the 2-torus with their concrete topological models:

- `Homeomorph.MappingClassGroup.polygonQuotient_sphereWord_homeomorph`:
  `PolygonQuotient sphereWord ≃ₜ OnePoint ℂ`.
- `Homeomorph.MappingClassGroup.polygonQuotient_orientableWord_one_homeomorph`:
  `PolygonQuotient (orientableWord 1) ≃ₜ Circle × Circle`.
-/

public section

open Metric Set Topology

namespace Homeomorph.MappingClassGroup

/-! ### 1. Genus 0: `PolygonQuotient sphereWord ≃ₜ OnePoint ℂ` -/

private lemma disk_sq_le_one (z : closedBall (0 : ℂ) 1) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 ≤ 1 := by
  have h := mem_closedBall_zero_iff.mp z.2
  rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply] at h; linarith

private lemma disk_abs_im_le_sqrt (z : closedBall (0 : ℂ) 1) :
    |(z : ℂ).im| ≤ Real.sqrt (1 - (z : ℂ).re ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [disk_sq_le_one z])

private lemma complex_re_or_im_ne_zero {z : ℂ} (hz : z ≠ 0) : z.re ≠ 0 ∨ z.im ≠ 0 := by
  by_contra h; push Not at h; exact hz (Complex.ext h.1 h.2)

private lemma continuous_sqrt_mul_trig {g : ℝ → ℝ} (hg : Continuous g) (hbd : ∀ t, |g t| ≤ 1) :
    Continuous fun z : closedBall (0 : ℂ) 1 ↦
      if Real.sqrt (1 - (z : ℂ).re ^ 2) = 0 then (0 : ℝ)
      else Real.sqrt (1 - (z : ℂ).re ^ 2) *
        g (Real.pi * (z : ℂ).im / Real.sqrt (1 - (z : ℂ).re ^ 2)) := by
  let h : closedBall (0 : ℂ) 1 → ℝ := fun z ↦ Real.sqrt (1 - (z : ℂ).re ^ 2)
  have hh : Continuous h := Real.continuous_sqrt.comp
    (continuous_const.sub ((Complex.continuous_re.comp continuous_subtype_val).pow 2))
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : h z = 0
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hh.continuousAt ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hyh : h y < ε := by
      have h1 := hclose hy
      rwa [hz, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    change dist (if h y = 0 then 0 else h y * g (Real.pi * (y : ℂ).im / h y))
      (if h z = 0 then 0 else h z * g (Real.pi * (z : ℂ).im / h z)) < ε
    simp only [hz, ↓reduceIte]
    split_ifs with hy0
    · simpa using hε
    · rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (hbd _)).trans_lt hyh
  · let U : Set (closedBall (0 : ℂ) 1) := {y | h y ≠ 0}
    have hU : IsOpen U := isOpen_ne.preimage hh
    have hcont : ContinuousOn (fun y : closedBall (0 : ℂ) 1 ↦
        if h y = 0 then (0 : ℝ) else h y * g (Real.pi * (y : ℂ).im / h y)) U := by
      have hcont' : ContinuousOn (fun y : closedBall (0 : ℂ) 1 ↦
          h y * g (Real.pi * (y : ℂ).im / h y)) U := by
        refine hh.continuousOn.mul (hg.comp_continuousOn ?_)
        exact ((continuous_const.mul
          (Complex.continuous_im.comp continuous_subtype_val)).continuousOn).div
            hh.continuousOn fun _ hy ↦ hy
      exact hcont'.congr fun y hy ↦ by simp only [show h y ≠ 0 from hy, ↓reduceIte]
    exact hcont.continuousAt (hU.mem_nhds hz)

private noncomputable def diskToSphere (z : closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let h : ℝ := Real.sqrt (1 - (z : ℂ).re ^ 2)
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![
    (z : ℂ).re,
    if h = 0 then 0 else h * Real.sin (Real.pi * (z : ℂ).im / h),
    if h = 0 then 0 else h * Real.cos (Real.pi * (z : ℂ).im / h)]
  ⟨v, by
    rw [mem_sphere_zero_iff_norm]
    have hre : 0 ≤ 1 - (z : ℂ).re ^ 2 := by linarith [disk_sq_le_one z, sq_nonneg (z : ℂ).im]
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [v, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases hh : h = 0
      · simp only [hh, ↓reduceIte, zero_pow two_ne_zero, add_zero]
        have h0 : 1 - (z : ℂ).re ^ 2 = 0 := by
          have := congrArg (· ^ 2) hh; rwa [Real.sq_sqrt hre, zero_pow two_ne_zero] at this
        linarith
      · simp only [hh, ↓reduceIte]
        have htr : (h * Real.sin (Real.pi * (z : ℂ).im / h)) ^ 2 +
            (h * Real.cos (Real.pi * (z : ℂ).im / h)) ^ 2 = h ^ 2 := by
          rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
        rw [add_assoc, htr, Real.sq_sqrt hre]; ring
    nlinarith [norm_nonneg v]⟩

private lemma continuous_diskToSphere : Continuous diskToSphere := by
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_subtype_val
  · exact continuous_sqrt_mul_trig Real.continuous_sin Real.abs_sin_le_one
  · exact continuous_sqrt_mul_trig Real.continuous_cos Real.abs_cos_le_one

private lemma surjective_diskToSphere : Function.Surjective diskToSphere := fun u ↦ by
  have hu : (u.1 0) ^ 2 + (u.1 1) ^ 2 + (u.1 2) ^ 2 = 1 := by
    have h1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq : ‖u.1‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  let x : ℝ := u.1 0
  let h : ℝ := Real.sqrt (1 - x ^ 2)
  have h1x : 1 - x ^ 2 = (u.1 1) ^ 2 + (u.1 2) ^ 2 := by linarith
  by_cases hh : h = 0
  · have hsum0 : (u.1 1) ^ 2 + (u.1 2) ^ 2 = 0 := by
      have := congrArg (· ^ 2) hh
      rw [Real.sq_sqrt (by linarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2)]),
        zero_pow two_ne_zero] at this
      linarith
    have hu1 : u.1 1 = 0 := by nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2)]
    have hu2 : u.1 2 = 0 := by nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2)]
    refine ⟨⟨⟨x, 0⟩, by
      rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
      dsimp only; linarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2)]⟩, ?_⟩
    apply Subtype.ext; ext i; fin_cases i
    · simp [diskToSphere, x]
    · simp [diskToSphere, x, h, hh, hu1]
    · simp [diskToSphere, x, h, hh, hu2]
  · let c : ℂ := ⟨u.1 2, u.1 1⟩
    have hc_norm : ‖c‖ = h := by
      rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [c, h]; congr 1; linarith
    have hpos : 0 < h := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hh)
    let y : ℝ := h * Complex.arg c / Real.pi
    have hy_le : |y| ≤ h := by
      rw [abs_div, abs_mul, abs_of_pos hpos, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
      have harg : |Complex.arg c| ≤ Real.pi :=
        abs_le.mpr ⟨(Complex.neg_pi_lt_arg c).le, Complex.arg_le_pi c⟩
      nlinarith
    have hsq_y : x ^ 2 + y ^ 2 ≤ 1 := by
      have : y ^ 2 ≤ h ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
      rw [Real.sq_sqrt (by linarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2)])] at this; linarith
    refine ⟨⟨⟨x, y⟩, by
      rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
      dsimp only; linarith⟩, ?_⟩
    have harg_eq : Real.pi * y / h = Complex.arg c := by
      dsimp only [y]; field_simp [Real.pi_ne_zero, hh]
    apply Subtype.ext; ext i; fin_cases i
    · simp [diskToSphere, x]
    · change (if h = 0 then 0 else h * Real.sin (Real.pi * y / h)) = u.1 1
      simp only [hh, ↓reduceIte]
      rw [harg_eq, ← hc_norm, Complex.norm_mul_sin_arg]
    · change (if h = 0 then 0 else h * Real.cos (Real.pi * y / h)) = u.1 2
      simp only [hh, ↓reduceIte]
      rw [harg_eq, ← hc_norm, Complex.norm_mul_cos_arg]

private lemma diskToSphere_eq_iff {z₁ z₂ : closedBall (0 : ℂ) 1} :
    diskToSphere z₁ = diskToSphere z₂ ↔
      z₁ = z₂ ∨ (‖(z₁ : ℂ)‖ = 1 ∧ ‖(z₂ : ℂ)‖ = 1 ∧ (z₂ : ℂ) = starRingEnd ℂ (z₁ : ℂ)) := by
  let h₁ : ℝ := Real.sqrt (1 - (z₁ : ℂ).re ^ 2)
  let h₂ : ℝ := Real.sqrt (1 - (z₂ : ℂ).re ^ 2)
  constructor
  · intro heq
    have h0 : (z₁ : ℂ).re = (z₂ : ℂ).re := by
      have := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1 0) heq
      simpa [diskToSphere] using this
    have hh : h₁ = h₂ := by dsimp only [h₁, h₂]; rw [h0]
    by_cases h10 : h₁ = 0
    · left
      have hy1 : (z₁ : ℂ).im = 0 := abs_nonpos_iff.mp (h10 ▸ disk_abs_im_le_sqrt z₁)
      have hy2 : (z₂ : ℂ).im = 0 :=
        abs_nonpos_iff.mp ((hh.symm.trans h10) ▸ disk_abs_im_le_sqrt z₂)
      exact Subtype.ext (Complex.ext h0 (hy1.trans hy2.symm))
    · have h1pos : 0 < h₁ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h10)
      have hsin : Real.sin (Real.pi * (z₁ : ℂ).im / h₁) =
          Real.sin (Real.pi * (z₂ : ℂ).im / h₁) := by
        have hv := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1 1) heq
        change (if h₁ = 0 then 0 else h₁ * Real.sin (Real.pi * (z₁ : ℂ).im / h₁)) =
          (if h₂ = 0 then 0 else h₂ * Real.sin (Real.pi * (z₂ : ℂ).im / h₂)) at hv
        rw [← hh] at hv; simp only [h10, ↓reduceIte] at hv
        exact mul_left_cancel₀ h10 hv
      have hcos : Real.cos (Real.pi * (z₁ : ℂ).im / h₁) =
          Real.cos (Real.pi * (z₂ : ℂ).im / h₁) := by
        have hv := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u.1 2) heq
        change (if h₁ = 0 then 0 else h₁ * Real.cos (Real.pi * (z₁ : ℂ).im / h₁)) =
          (if h₂ = 0 then 0 else h₂ * Real.cos (Real.pi * (z₂ : ℂ).im / h₂)) at hv
        rw [← hh] at hv; simp only [h10, ↓reduceIte] at hv
        exact mul_left_cancel₀ h10 hv
      have hexp : Circle.exp (Real.pi * (z₁ : ℂ).im / h₁) =
          Circle.exp (Real.pi * (z₂ : ℂ).im / h₁) := by
        apply Circle.ext; rw [Circle.coe_exp, Circle.coe_exp]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, hcos]
        · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, hsin]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
      have hdiff : (z₁ : ℂ).im - (z₂ : ℂ).im = (m : ℝ) * (2 * h₁) := by
        have hmul := congrArg (· * h₁) hm
        field_simp [h10] at hmul; linarith
      have hb1 : -h₁ ≤ (z₁ : ℂ).im ∧ (z₁ : ℂ).im ≤ h₁ := abs_le.mp (disk_abs_im_le_sqrt z₁)
      have hb2 : -h₁ ≤ (z₂ : ℂ).im ∧ (z₂ : ℂ).im ≤ h₁ := by
        have h := abs_le.mp (disk_abs_im_le_sqrt z₂)
        change -h₂ ≤ _ ∧ _ ≤ h₂ at h; rwa [← hh] at h
      have hm_bd : -1 ≤ m ∧ m ≤ 1 := by
        constructor
        · by_contra hlt; push Not at hlt
          have : (m : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith
        · by_contra hgt; push Not at hgt
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith
      have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · right
        have hy1 : (z₁ : ℂ).im = -h₁ := by push_cast at hdiff; linarith
        have hy2 : (z₂ : ℂ).im = h₁ := by push_cast at hdiff; linarith
        have hre : 0 ≤ 1 - (z₁ : ℂ).re ^ 2 := by
          linarith [disk_sq_le_one z₁, sq_nonneg (z₁ : ℂ).im]
        have hh1 : (z₁ : ℂ).re ^ 2 + h₁ ^ 2 = 1 := by
          dsimp only [h₁]; rw [Real.sq_sqrt hre]; ring
        refine ⟨?_, ?_, Complex.ext h0.symm (by simp [hy1, hy2])⟩
        · rw [Complex.norm_def, Complex.normSq_apply, hy1,
            show (z₁ : ℂ).re * (z₁ : ℂ).re + -h₁ * -h₁ = 1 by nlinarith]; simp
        · rw [Complex.norm_def, Complex.normSq_apply, ← h0, hy2,
            show (z₁ : ℂ).re * (z₁ : ℂ).re + h₁ * h₁ = 1 by nlinarith]; simp
      · left; push_cast at hdiff
        exact Subtype.ext (Complex.ext h0 (by linarith))
      · right
        have hy1 : (z₁ : ℂ).im = h₁ := by push_cast at hdiff; linarith
        have hy2 : (z₂ : ℂ).im = -h₁ := by push_cast at hdiff; linarith
        have hre : 0 ≤ 1 - (z₁ : ℂ).re ^ 2 := by
          linarith [disk_sq_le_one z₁, sq_nonneg (z₁ : ℂ).im]
        have hh1 : (z₁ : ℂ).re ^ 2 + h₁ ^ 2 = 1 := by
          dsimp only [h₁]; rw [Real.sq_sqrt hre]; ring
        refine ⟨?_, ?_, Complex.ext h0.symm (by simp [hy1, hy2])⟩
        · rw [Complex.norm_def, Complex.normSq_apply, hy1,
            show (z₁ : ℂ).re * (z₁ : ℂ).re + h₁ * h₁ = 1 by nlinarith]; simp
        · rw [Complex.norm_def, Complex.normSq_apply, ← h0, hy2,
            show (z₁ : ℂ).re * (z₁ : ℂ).re + -h₁ * -h₁ = 1 by nlinarith]; simp
  · rintro (rfl | ⟨hn1, _, hconj⟩)
    · rfl
    · have hre : (z₂ : ℂ).re = (z₁ : ℂ).re := by rw [hconj]; simp
      have him : (z₂ : ℂ).im = -(z₁ : ℂ).im := by rw [hconj]; simp
      have hh : h₂ = h₁ := by dsimp only [h₁, h₂]; rw [hre]
      apply Subtype.ext; ext i; fin_cases i
      · simp [diskToSphere, hre]
      · change (if h₁ = 0 then 0 else h₁ * Real.sin (Real.pi * (z₁ : ℂ).im / h₁)) =
          (if h₂ = 0 then 0 else h₂ * Real.sin (Real.pi * (z₂ : ℂ).im / h₂))
        rw [hh]; by_cases h10 : h₁ = 0
        · simp [h10]
        · simp only [h10, ↓reduceIte]
          have hsq1 : (z₁ : ℂ).re ^ 2 + (z₁ : ℂ).im ^ 2 = 1 := by
            have := congrArg (· ^ 2) hn1
            rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply,
              one_pow] at this
            linarith
          have habs : |(z₁ : ℂ).im| = h₁ := by
            rw [← Real.sqrt_sq_eq_abs]; dsimp only [h₁]; congr 1; linarith
          rcases eq_or_eq_neg_of_abs_eq habs with hp | hm
          · rw [him, hp, mul_div_cancel_right₀ _ h10, mul_neg, neg_div,
              mul_div_cancel_right₀ _ h10, Real.sin_neg, Real.sin_pi, neg_zero]
          · rw [him, hm, neg_neg, mul_neg, neg_div, mul_div_cancel_right₀ _ h10,
              Real.sin_neg, Real.sin_pi, neg_zero]
      · change (if h₁ = 0 then 0 else h₁ * Real.cos (Real.pi * (z₁ : ℂ).im / h₁)) =
          (if h₂ = 0 then 0 else h₂ * Real.cos (Real.pi * (z₂ : ℂ).im / h₂))
        rw [hh]; by_cases h10 : h₁ = 0
        · simp [h10]
        · simp only [h10, ↓reduceIte, him, mul_neg, neg_div, Real.cos_neg]

/-- **Genus-0 model identification**: the 2-gon sphere quotient `PolygonQuotient sphereWord` is
homeomorphic to the Riemann sphere `OnePoint ℂ`. -/
theorem polygonQuotient_sphereWord_homeomorph :
    Nonempty (PolygonQuotient sphereWord ≃ₜ OnePoint ℂ) := by
  have hD : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hqS : IsQuotientMap diskToSphere :=
    IsQuotientMap.of_surjective_continuous surjective_diskToSphere continuous_diskToSphere
  have harc0 : ∀ s : Icc (0 : ℝ) 1,
      (polygonArc sphereWord.length ⟨0, by simp⟩ s : ℂ) =
        Complex.exp (↑(Real.pi * s.1) * Complex.I) := fun s ↦ by
    rw [polygonArc_eq_circlePt, polygonCirclePt_val]; simp only [sphereWord_length]
    congr 1; push_cast; ring
  have harc1 : ∀ s : Icc (0 : ℝ) 1,
      (polygonArc sphereWord.length ⟨1, by simp⟩ (flipUnit s) : ℂ) =
        starRingEnd ℂ (Complex.exp (↑(Real.pi * s.1) * Complex.I)) := fun s ↦ by
    rw [polygonArc_eq_circlePt, polygonCirclePt_val, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    simp only [sphereWord_length, flipUnit_val]
    have harg : (↑(2 * Real.pi * ((↑(1 : ℕ) + (1 - s.1)) / ↑(2 : ℕ))) * Complex.I : ℂ) =
        ↑(Real.pi * s.1) * (-Complex.I) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hker : ∀ z₁ z₂ : closedBall (0 : ℂ) 1,
      polygonQuotientMk sphereWord z₁ = polygonQuotientMk sphereWord z₂ ↔
        diskToSphere z₁ = diskToSphere z₂ := by
    intro z₁ z₂
    rw [polygonQuotientMk_eq_iff, diskToSphere_eq_iff]
    constructor
    · intro h
      induction h with
      | refl _ => exact Or.inl rfl
      | symm _ _ _ ih =>
        rcases ih with rfl | ⟨h1, h2, hc⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1, by rw [hc, Complex.conj_conj]⟩
      | trans _ _ _ _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨h1, h2, hc1⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨_, _, hc2⟩
          · exact Or.inr ⟨h1, h2, hc1⟩
          · exact Or.inl (Subtype.ext (by rw [hc2, hc1, Complex.conj_conj]))
      | rel _ _ hab =>
        rcases (polygonRel_def _ _ _).mp hab with ⟨k₁, k₂, t, hne, _, rfl, rfl⟩
        have hpair : (k₁.1 = 0 ∧ k₂.1 = 1) ∨ (k₁.1 = 1 ∧ k₂.1 = 0) := by
          have hk1 := k₁.2; have hk2 := k₂.2; simp only [sphereWord_length] at hk1 hk2
          have hv : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h); omega
        right
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hk1 : k₁ = ⟨0, by simp⟩ := Fin.ext h1
          have hk2 : k₂ = ⟨1, by simp⟩ := Fin.ext h2
          subst hk1; subst hk2
          simp only [sphereWord_def, List.getElem_cons_zero, List.getElem_cons_succ,
            Bool.true_eq_false, ite_false]
          rw [harc0 t, harc1 t]
          exact ⟨Complex.norm_exp_ofReal_mul_I _,
            by rw [Complex.norm_conj, Complex.norm_exp_ofReal_mul_I], rfl⟩
        · have hk1 : k₁ = ⟨1, by simp⟩ := Fin.ext h1
          have hk2 : k₂ = ⟨0, by simp⟩ := Fin.ext h2
          subst hk1; subst hk2
          simp only [sphereWord_def, List.getElem_cons_zero, List.getElem_cons_succ,
            Bool.false_eq_true, ite_false]
          have h1' := harc1 (flipUnit t); rw [flipUnit_flipUnit] at h1'
          rw [h1', harc0 (flipUnit t)]
          exact ⟨by rw [Complex.norm_conj, Complex.norm_exp_ofReal_mul_I],
            Complex.norm_exp_ofReal_mul_I _, (Complex.conj_conj _).symm⟩
    · rintro (rfl | ⟨hn1, hn2, hconj⟩)
      · exact Relation.EqvGen.refl _
      · have hmk : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → 0 ≤ (w : ℂ).im →
            ∃ t : Icc (0 : ℝ) 1, w = polygonArc sphereWord.length ⟨0, by simp⟩ t ∧
              conjDiskHomeomorph w = polygonArc sphereWord.length ⟨1, by simp⟩ (flipUnit t) := by
          intro w hwn hwim
          let t : ℝ := Complex.arg (w : ℂ) / Real.pi
          have ht0 : 0 ≤ t := div_nonneg (Complex.arg_nonneg_iff.mpr hwim) Real.pi_pos.le
          have ht1 : t ≤ 1 := (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi _)
          have hw_eq : w = polygonArc sphereWord.length ⟨0, by simp⟩ ⟨t, ht0, ht1⟩ := by
            apply Subtype.ext; rw [harc0]
            have harg : Real.pi * t = Complex.arg (w : ℂ) := mul_div_cancel₀ _ Real.pi_ne_zero
            rw [harg]; simpa [hwn] using (Complex.norm_mul_exp_arg_mul_I (w : ℂ)).symm
          refine ⟨⟨t, ht0, ht1⟩, hw_eq, ?_⟩
          rw [hw_eq]
          simpa [sphereWord_length] using
            conjDiskHomeomorph_polygonArc sphereWord.length ⟨0, by simp⟩ ⟨t, ht0, ht1⟩
        rcases le_total 0 (z₁ : ℂ).im with him1 | him1
        · obtain ⟨t, ht1, ht2⟩ := hmk z₁ hn1 him1
          have hz2 : z₂ = conjDiskHomeomorph z₁ :=
            Subtype.ext (by rw [conjDiskHomeomorph_val, hconj])
          refine Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
            ⟨⟨0, by simp⟩, ⟨1, by simp⟩, t, by simp, by simp [sphereWord_def], ht1, ?_⟩)
          simp [sphereWord_def, hz2, ht2]
        · have him2 : 0 ≤ (z₂ : ℂ).im := by rw [hconj]; simp; linarith
          obtain ⟨t, ht1, ht2⟩ := hmk z₂ hn2 him2
          have hz1 : z₁ = conjDiskHomeomorph z₂ :=
            Subtype.ext (by rw [conjDiskHomeomorph_val, hconj, Complex.conj_conj])
          exact (Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
            ⟨⟨0, by simp⟩, ⟨1, by simp⟩, t, by simp, by simp [sphereWord_def], ht1,
              by simp [sphereWord_def, hz1, ht2]⟩)).symm
  have eSphere : PolygonQuotient sphereWord ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    homeomorphOfQuotientMaps (isQuotientMap_polygonQuotientMk sphereWord) hqS hker
  have eOnePt : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])
  exact ⟨eSphere.trans eOnePt.symm⟩

/-! ### 2. Genus 1: `PolygonQuotient (orientableWord 1) ≃ₜ Circle × Circle` -/

private lemma max_abs_pos {z : ℂ} (hz : z ≠ 0) : 0 < max |z.re| |z.im| := by
  rcases complex_re_or_im_ne_zero hz with hr | hi
  · exact (abs_pos.mpr hr).trans_le (le_max_left _ _)
  · exact (abs_pos.mpr hi).trans_le (le_max_right _ _)

private noncomputable def diskToSquare (z : closedBall (0 : ℂ) 1) :
    Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 := by
  classical
  let m : ℝ := max |(z : ℂ).re| |(z : ℂ).im|
  exact if hz : (z : ℂ) = 0 then (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)
  else
    have hm : 0 < m := max_abs_pos hz
    have hbd : ∀ a : ℝ, |a| ≤ m → |‖(z : ℂ)‖ / m * a| ≤ 1 := fun a ha ↦ by
      rw [abs_mul, abs_div, abs_of_nonneg (norm_nonneg _), abs_of_pos hm]
      calc ‖(z : ℂ)‖ / m * |a| ≤ ‖(z : ℂ)‖ / m * m :=
            mul_le_mul_of_nonneg_left ha (div_nonneg (norm_nonneg _) hm.le)
        _ = ‖(z : ℂ)‖ := div_mul_cancel₀ _ hm.ne'
        _ ≤ 1 := mem_closedBall_zero_iff.mp z.2
    (⟨‖(z : ℂ)‖ / m * (z : ℂ).re, abs_le.mp (hbd _ (le_max_left _ _))⟩,
     ⟨‖(z : ℂ)‖ / m * (z : ℂ).im, abs_le.mp (hbd _ (le_max_right _ _))⟩)

private lemma diskToSquare_zero {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 0) :
    (diskToSquare z).1.1 = 0 ∧ (diskToSquare z).2.1 = 0 := by simp [diskToSquare, hz]

private lemma diskToSquare_ne_zero {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ≠ 0) :
    (diskToSquare z).1.1 = ‖(z : ℂ)‖ / max |(z : ℂ).re| |(z : ℂ).im| * (z : ℂ).re ∧
    (diskToSquare z).2.1 = ‖(z : ℂ)‖ / max |(z : ℂ).re| |(z : ℂ).im| * (z : ℂ).im := by
  simp [diskToSquare, hz]

private noncomputable def squareToDisk (p : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1) :
    closedBall (0 : ℂ) 1 := by
  classical
  let c : ℂ := ⟨p.1.1, p.2.1⟩
  let M : ℝ := max |p.1.1| |p.2.1|
  exact if hc : c = 0 then ⟨0, mem_closedBall_self zero_le_one⟩
  else ⟨(M / ‖c‖) • c, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc)]
    exact max_le (abs_le.mpr p.1.2) (abs_le.mpr p.2.2)⟩

private lemma squareToDisk_zero {p : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1}
    (hc : (⟨p.1.1, p.2.1⟩ : ℂ) = 0) : (squareToDisk p : ℂ) = 0 := by simp [squareToDisk, hc]

private lemma squareToDisk_ne_zero {p : Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1}
    (hc : (⟨p.1.1, p.2.1⟩ : ℂ) ≠ 0) :
    (squareToDisk p : ℂ) =
      (max |p.1.1| |p.2.1| / ‖(⟨p.1.1, p.2.1⟩ : ℂ)‖) • (⟨p.1.1, p.2.1⟩ : ℂ) := by
  simp [squareToDisk, hc]

private lemma continuous_diskToSquare : Continuous diskToSquare := by
  let m : closedBall (0 : ℂ) 1 → ℝ := fun z ↦ max |(z : ℂ).re| |(z : ℂ).im|
  have hm_cont : Continuous m :=
    ((Complex.continuous_re.comp continuous_subtype_val).abs).max
      ((Complex.continuous_im.comp continuous_subtype_val).abs)
  have hcoord : ∀ (f : closedBall (0 : ℂ) 1 → ℝ) (g : closedBall (0 : ℂ) 1 → ℝ),
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = 0 → f z = 0) →
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ 0 → f z = ‖(z : ℂ)‖ / m z * g z) →
      (∀ z : closedBall (0 : ℂ) 1, |g z| ≤ m z) → Continuous g → Continuous f := by
    intro f g hf0 hfne hbd hg
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : (z : ℂ) = 0
    · rw [Metric.continuousAt_iff]; refine fun ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
      rw [hf0 z hz, Real.dist_eq, sub_zero]
      have hfy : |f y| ≤ ‖(y : ℂ)‖ := by
        by_cases hy0 : (y : ℂ) = 0
        · simp [hf0 y hy0]
        · have hmp := max_abs_pos hy0
          rw [hfne y hy0, abs_mul, abs_div, abs_of_nonneg (norm_nonneg _), abs_of_pos hmp]
          exact (mul_le_mul_of_nonneg_left (hbd y)
            (div_nonneg (norm_nonneg _) hmp.le)).trans (div_mul_cancel₀ _ hmp.ne').le
      exact hfy.trans_lt (by simpa [Subtype.dist_eq, hz, dist_zero_right] using hy)
    · let U : Set (closedBall (0 : ℂ) 1) := {y | (y : ℂ) ≠ 0}
      have hU : IsOpen U := isOpen_ne.preimage continuous_subtype_val
      have hcont : ContinuousOn (fun y : closedBall (0 : ℂ) 1 ↦ ‖(y : ℂ)‖ / m y * g y) U :=
        ((continuous_subtype_val.norm.continuousOn).div hm_cont.continuousOn
          fun _ hy ↦ (max_abs_pos hy).ne').mul hg.continuousOn
      exact (hcont.congr fun y hy ↦ hfne y hy).continuousAt (hU.mem_nhds hz)
  have h1 : Continuous fun z ↦ (diskToSquare z).1.1 :=
    hcoord _ (fun z ↦ (z : ℂ).re) (fun _ h ↦ (diskToSquare_zero h).1)
      (fun _ h ↦ (diskToSquare_ne_zero h).1) (fun _ ↦ le_max_left _ _)
      (Complex.continuous_re.comp continuous_subtype_val)
  have h2 : Continuous fun z ↦ (diskToSquare z).2.1 :=
    hcoord _ (fun z ↦ (z : ℂ).im) (fun _ h ↦ (diskToSquare_zero h).2)
      (fun _ h ↦ (diskToSquare_ne_zero h).2) (fun _ ↦ le_max_right _ _)
      (Complex.continuous_im.comp continuous_subtype_val)
  exact (Continuous.subtype_mk h1 _).prodMk (Continuous.subtype_mk h2 _)

private lemma bijective_diskToSquare : Function.Bijective diskToSquare := by
  refine Function.bijective_iff_has_inverse.mpr ⟨squareToDisk, fun z ↦ ?_, fun p ↦ ?_⟩
  · apply Subtype.ext
    by_cases hz : (z : ℂ) = 0
    · have h0 := diskToSquare_zero hz
      rw [squareToDisk_zero (Complex.ext h0.1 h0.2), hz]
    · set m : ℝ := max |(z : ℂ).re| |(z : ℂ).im|
      have hm : 0 < m := max_abs_pos hz
      have hsc : 0 < ‖(z : ℂ)‖ / m := div_pos (norm_pos_iff.mpr hz) hm
      have hd := diskToSquare_ne_zero hz
      have hc : (⟨(diskToSquare z).1.1, (diskToSquare z).2.1⟩ : ℂ) = (‖(z : ℂ)‖ / m) • (z : ℂ) := by
        apply Complex.ext <;> simp [hd.1, hd.2, m]
      have hcne : (⟨(diskToSquare z).1.1, (diskToSquare z).2.1⟩ : ℂ) ≠ 0 := by
        rw [hc]; exact smul_ne_zero hsc.ne' hz
      have hmax : max |(diskToSquare z).1.1| |(diskToSquare z).2.1| = ‖(z : ℂ)‖ := by
        rw [hd.1, hd.2, abs_mul, abs_mul, abs_of_pos hsc, ← mul_max_of_nonneg _ _ hsc.le]
        exact div_mul_cancel₀ _ hm.ne'
      rw [squareToDisk_ne_zero hcne, hmax, hc, norm_smul, Real.norm_eq_abs, abs_of_pos hsc,
        smul_smul]
      have h1 : ‖(z : ℂ)‖ / (‖(z : ℂ)‖ / m * ‖(z : ℂ)‖) * (‖(z : ℂ)‖ / m) = 1 := by
        field_simp [norm_ne_zero_iff.mpr hz, hm.ne']
      rw [h1, one_smul]
  · rcases p with ⟨u, v⟩
    let c : ℂ := ⟨u.1, v.1⟩
    by_cases hc : c = 0
    · have hu : u.1 = 0 := congrArg Complex.re hc
      have hv : v.1 = 0 := congrArg Complex.im hc
      have h0 := diskToSquare_zero (squareToDisk_zero (p := (u, v)) hc)
      exact Prod.ext (Subtype.ext (h0.1.trans hu.symm)) (Subtype.ext (h0.2.trans hv.symm))
    · set M : ℝ := max |u.1| |v.1|
      have hM : 0 < M := max_abs_pos hc
      have hsc : 0 < M / ‖c‖ := div_pos hM (norm_pos_iff.mpr hc)
      have hz_val : (squareToDisk (u, v) : ℂ) = (M / ‖c‖) • c := squareToDisk_ne_zero hc
      have hzne : (squareToDisk (u, v) : ℂ) ≠ 0 := by rw [hz_val]; exact smul_ne_zero hsc.ne' hc
      have hd := diskToSquare_ne_zero hzne
      have hznorm : ‖(squareToDisk (u, v) : ℂ)‖ = M := by
        rw [hz_val, norm_smul, Real.norm_eq_abs, abs_of_pos hsc,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hc)]
      have hzre : (squareToDisk (u, v) : ℂ).re = M / ‖c‖ * u.1 := by rw [hz_val]; simp [c]
      have hzim : (squareToDisk (u, v) : ℂ).im = M / ‖c‖ * v.1 := by rw [hz_val]; simp [c]
      have hzmax : max |(squareToDisk (u, v) : ℂ).re| |(squareToDisk (u, v) : ℂ).im| =
          M / ‖c‖ * M := by
        rw [hzre, hzim, abs_mul, abs_mul, abs_of_pos hsc, ← mul_max_of_nonneg _ _ hsc.le]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · rw [hd.1, hznorm, hzmax, hzre]; field_simp [hM.ne', norm_ne_zero_iff.mpr hc]
      · rw [hd.2, hznorm, hzmax, hzim]; field_simp [hM.ne', norm_ne_zero_iff.mpr hc]

private lemma squareEdgeParam (s : Icc (-1 : ℝ) 1) :
    ∃ ts : Icc (0 : ℝ) 1,
      Real.cos (Real.pi / 4 + Real.pi * ts.1 / 2) = s.1 / Real.sqrt (s.1 ^ 2 + 1) ∧
      Real.sin (Real.pi / 4 + Real.pi * ts.1 / 2) = 1 / Real.sqrt (s.1 ^ 2 + 1) := by
  have hden : 0 < Real.sqrt (s.1 ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsbd : -1 ≤ s.1 / Real.sqrt (s.1 ^ 2 + 1) ∧ s.1 / Real.sqrt (s.1 ^ 2 + 1) ≤ 1 := by
    rw [← abs_le, abs_div, abs_of_pos hden, div_le_one hden, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcos_le : Real.cos (3 * Real.pi / 4) ≤ s.1 / Real.sqrt (s.1 ^ 2 + 1) ∧
      s.1 / Real.sqrt (s.1 ^ 2 + 1) ≤ Real.cos (Real.pi / 4) := by
    have hsq2 : s.1 ^ 2 ≤ (s.1 ^ 2 + 1) / 2 := by nlinarith [s.2.1, s.2.2]
    have h1 : |s.1 / Real.sqrt (s.1 ^ 2 + 1)| ≤ Real.sqrt 2 / 2 := by
      rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, ← Real.sqrt_sq_eq_abs]
      have h2 : Real.sqrt 2 / 2 = Real.sqrt (1 / 2) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
        have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]; linarith
      rw [h2, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hcos3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    rw [hcos3, Real.cos_pi_div_four]; exact abs_le.mp h1
  let t : ℝ := (Real.arccos (s.1 / Real.sqrt (s.1 ^ 2 + 1)) - Real.pi / 4) / (Real.pi / 2)
  have ht0 : 0 ≤ t := div_nonneg (by
    have := Real.arccos_le_arccos hcos_le.2
    rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at this; linarith)
    (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by
    have := Real.arccos_le_arccos hcos_le.1
    rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at this; linarith)
  have hθ : Real.pi / 4 + Real.pi * t / 2 = Real.arccos (s.1 / Real.sqrt (s.1 ^ 2 + 1)) := by
    dsimp only [t]; field_simp [Real.pi_ne_zero]; ring
  refine ⟨⟨t, ht0, ht1⟩, by rw [hθ, Real.cos_arccos hsbd.1 hsbd.2], ?_⟩
  rw [hθ, Real.sin_arccos]
  have h1 : 1 - (s.1 / Real.sqrt (s.1 ^ 2 + 1)) ^ 2 = (1 / Real.sqrt (s.1 ^ 2 + 1)) ^ 2 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ s.1 ^ 2 + 1)]
    field_simp [show s.1 ^ 2 + 1 ≠ 0 by positivity]; ring
  rw [h1, Real.sqrt_sq (by positivity)]

private lemma abs_cos_le_sin_quarter (t : Icc (0 : ℝ) 1) :
    |Real.cos (Real.pi / 4 + Real.pi * t.1 / 2)| ≤
      Real.sin (Real.pi / 4 + Real.pi * t.1 / 2) := by
  rw [abs_le]
  have hsub : Real.sin (Real.pi / 4 + Real.pi * t.1 / 2) -
      Real.cos (Real.pi / 4 + Real.pi * t.1 / 2) =
      Real.sqrt 2 * Real.sin (Real.pi * t.1 / 2) := by
    rw [Real.sin_add, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hadd : Real.sin (Real.pi / 4 + Real.pi * t.1 / 2) +
      Real.cos (Real.pi / 4 + Real.pi * t.1 / 2) =
      Real.sqrt 2 * Real.cos (Real.pi * t.1 / 2) := by
    rw [Real.sin_add, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hs0 : 0 ≤ Real.sin (Real.pi * t.1 / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, t.2.1])
      (by nlinarith [Real.pi_pos, t.2.2])
  have hc0 : 0 ≤ Real.cos (Real.pi * t.1 / 2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, t.2.1], by nlinarith [Real.pi_pos, t.2.2]⟩
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

/-- **Genus-1 model identification**: the 4-gon torus quotient `PolygonQuotient (orientableWord 1)`
is homeomorphic to `Circle × Circle`. -/
theorem polygonQuotient_orientableWord_one_homeomorph :
    Nonempty (PolygonQuotient (orientableWord 1) ≃ₜ Circle × Circle) := by
  let rot : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 := rotDiskHomeomorph (1 / 8)
  let sq : closedBall (0 : ℂ) 1 → Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1 := fun z ↦ diskToSquare (rot z)
  let qT : closedBall (0 : ℂ) 1 → Circle × Circle := fun z ↦
    (Circle.exp (Real.pi * (sq z).1.1), Circle.exp (Real.pi * (sq z).2.1))
  have hsq_bij : Function.Bijective sq := bijective_diskToSquare.comp rot.bijective
  have hD : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hqT_cont : Continuous qT :=
    (Circle.exp.continuous.comp (continuous_const.mul
      (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_diskToSquare.comp rot.continuous))))).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul
      (continuous_subtype_val.comp
        (continuous_snd.comp (continuous_diskToSquare.comp rot.continuous)))))
  have hqT_surj : Function.Surjective qT := fun ⟨c₁, c₂⟩ ↦ by
    obtain ⟨θ₁, hθ₁, hc₁⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ c₁)
    obtain ⟨θ₂, hθ₂, hc₂⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ c₂)
    let u₁ : Icc (-1 : ℝ) 1 := ⟨θ₁ / Real.pi,
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [hθ₁.1]),
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [hθ₁.2])⟩
    let u₂ : Icc (-1 : ℝ) 1 := ⟨θ₂ / Real.pi,
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [hθ₂.1]),
      (div_le_iff₀ Real.pi_pos).mpr (by linarith [hθ₂.2])⟩
    obtain ⟨z, hz⟩ := hsq_bij.2 (u₁, u₂)
    refine ⟨z, Prod.ext ?_ ?_⟩
    · dsimp only [qT]; rw [hz]; simp only [u₁, mul_div_cancel₀ _ Real.pi_ne_zero, hc₁]
    · dsimp only [qT]; rw [hz]; simp only [u₂, mul_div_cancel₀ _ Real.pi_ne_zero, hc₂]
  have hqT_quot : IsQuotientMap qT := IsQuotientMap.of_surjective_continuous hqT_surj hqT_cont
  have hexp_iff : ∀ a b : Icc (-1 : ℝ) 1,
      Circle.exp (Real.pi * a.1) = Circle.exp (Real.pi * b.1) ↔
        a = b ∨ (a.1 = -1 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = -1) := fun a b ↦ by
    rw [Circle.exp_eq_exp]
    constructor
    · rintro ⟨m, hm⟩
      have hdiff : a.1 - b.1 = 2 * (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have hm_bd : -1 ≤ m ∧ m ≤ 1 := by
        constructor
        · by_contra hlt; push Not at hlt
          have : (m : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          linarith [a.2.1, b.2.2]
        · by_contra hgt; push Not at hgt
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          linarith [a.2.2, b.2.1]
      have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · right; left; push_cast at hdiff
        exact ⟨by linarith [a.2.1, b.2.2], by linarith [a.2.1, b.2.2]⟩
      · left; push_cast at hdiff; exact Subtype.ext (by linarith)
      · right; right; push_cast at hdiff
        exact ⟨by linarith [a.2.2, b.2.1], by linarith [a.2.2, b.2.1]⟩
    · rintro (rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨0, by ring⟩
      · exact ⟨-1, by rw [ha, hb]; push_cast; ring⟩
      · exact ⟨1, by rw [ha, hb]; push_cast; ring⟩
  have hor1 : orientableWord 1 = [(0, true), (1, true), (0, false), (1, false)] := by
    simp [orientableWord_def]
  have hsq_unit : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 →
      ((w : ℂ).im ≥ |(w : ℂ).re| → (diskToSquare w).2.1 = 1 ∧
          (diskToSquare w).1.1 = (w : ℂ).re / (w : ℂ).im) ∧
      (-(w : ℂ).im ≥ |(w : ℂ).re| → (diskToSquare w).2.1 = -1 ∧
          (diskToSquare w).1.1 = (w : ℂ).re / (-(w : ℂ).im)) ∧
      (-(w : ℂ).re ≥ |(w : ℂ).im| → (diskToSquare w).1.1 = -1 ∧
          (diskToSquare w).2.1 = (w : ℂ).im / (-(w : ℂ).re)) ∧
      ((w : ℂ).re ≥ |(w : ℂ).im| → (diskToSquare w).1.1 = 1 ∧
          (diskToSquare w).2.1 = (w : ℂ).im / (w : ℂ).re) := by
    intro w hwn
    have hwne : (w : ℂ) ≠ 0 := fun h ↦ by simp [h] at hwn
    have hd := diskToSquare_ne_zero hwne
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hpos : 0 < (w : ℂ).im := by
        by_contra hle; push Not at hle
        have h0 : (w : ℂ).im = 0 := le_antisymm hle (le_trans (abs_nonneg _) h)
        exact hwne (Complex.ext (abs_nonpos_iff.mp (h0 ▸ h)) h0)
      have hmax : max |(w : ℂ).re| |(w : ℂ).im| = (w : ℂ).im := by
        rw [abs_of_pos hpos, max_eq_right h]
      rw [hd.2, hd.1, hwn, hmax]
      exact ⟨by field_simp [hpos.ne'], by ring⟩
    · have hpos : 0 < -(w : ℂ).im := by
        by_contra hle; push Not at hle
        have h0 : (w : ℂ).im = 0 := by linarith [abs_nonneg (w : ℂ).re]
        exact hwne (Complex.ext (abs_nonpos_iff.mp (by linarith)) h0)
      have hne : (w : ℂ).im ≠ 0 := by linarith
      have hmax : max |(w : ℂ).re| |(w : ℂ).im| = -(w : ℂ).im := by
        rw [show |(w : ℂ).im| = -(w : ℂ).im from abs_of_neg (by linarith), max_eq_right h]
      rw [hd.2, hd.1, hwn, hmax]
      exact ⟨by field_simp [hne], by ring⟩
    · have hpos : 0 < -(w : ℂ).re := by
        by_contra hle; push Not at hle
        have h0 : (w : ℂ).re = 0 := by linarith [abs_nonneg (w : ℂ).im]
        exact hwne (Complex.ext h0 (abs_nonpos_iff.mp (by linarith)))
      have hne : (w : ℂ).re ≠ 0 := by linarith
      have hmax : max |(w : ℂ).re| |(w : ℂ).im| = -(w : ℂ).re := by
        rw [show |(w : ℂ).re| = -(w : ℂ).re from abs_of_neg (by linarith), max_eq_left h]
      rw [hd.1, hd.2, hwn, hmax]
      exact ⟨by field_simp [hne], by ring⟩
    · have hpos : 0 < (w : ℂ).re := by
        by_contra hle; push Not at hle
        have h0 : (w : ℂ).re = 0 := le_antisymm hle (le_trans (abs_nonneg _) h)
        exact hwne (Complex.ext h0 (abs_nonpos_iff.mp (h0 ▸ h)))
      have hmax : max |(w : ℂ).re| |(w : ℂ).im| = (w : ℂ).re := by
        rw [abs_of_pos hpos, max_eq_left h]
      rw [hd.1, hd.2, hwn, hmax]
      exact ⟨by field_simp [hpos.ne'], by ring⟩
  have hrot_arc : ∀ (k : Fin (orientableWord 1).length) (t : Icc (0 : ℝ) 1),
      rot (polygonArc (orientableWord 1).length k t) =
        polygonCirclePt ((1 / 8 : ℝ) + ((k.1 : ℝ) + t.1) / 4) := fun k t ↦ by
    rw [polygonArc_eq_circlePt, rotDiskHomeomorph_circlePt]
    simp only [orientableWord_length, mul_one]; congr 1; ring
  have hrel_02 : ∀ t : Icc (0 : ℝ) 1,
      qT (polygonArc (orientableWord 1).length ⟨0, by simp⟩ t) =
        qT (polygonArc (orientableWord 1).length ⟨2, by simp⟩ (flipUnit t)) := fun t ↦ by
    have h0 := hrot_arc ⟨0, by simp⟩ t
    have h2 := hrot_arc ⟨2, by simp⟩ (flipUnit t)
    set w₀ := rot (polygonArc (orientableWord 1).length ⟨0, by simp⟩ t)
    set w₂ := rot (polygonArc (orientableWord 1).length ⟨2, by simp⟩ (flipUnit t))
    have hθ : 2 * Real.pi * (1 / 8 + (↑(0 : ℕ) + t.1) / 4) =
        Real.pi / 4 + Real.pi * t.1 / 2 := by simp; ring
    have hw₀_re : (w₀ : ℂ).re = Real.cos (Real.pi / 4 + Real.pi * t.1 / 2) := by
      rw [h0, polygonCirclePt_val, Complex.exp_ofReal_mul_I_re, hθ]
    have hw₀_im : (w₀ : ℂ).im = Real.sin (Real.pi / 4 + Real.pi * t.1 / 2) := by
      rw [h0, polygonCirclePt_val, Complex.exp_ofReal_mul_I_im, hθ]
    have hw₂_conj : (w₂ : ℂ) = starRingEnd ℂ (w₀ : ℂ) := by
      rw [h0, h2, polygonCirclePt_val, polygonCirclePt_val, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      simp only [flipUnit_val]
      have harg : (↑(2 * Real.pi * (1 / 8 + (↑(2 : ℕ) + (1 - t.1)) / 4)) * Complex.I : ℂ) =
          ↑(2 * Real.pi * (1 / 8 + (↑(0 : ℕ) + t.1) / 4)) * (-Complex.I) +
            2 * Real.pi * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hge : |(w₀ : ℂ).re| ≤ (w₀ : ℂ).im := by rw [hw₀_re, hw₀_im]; exact abs_cos_le_sin_quarter t
    have hn0 : ‖(w₀ : ℂ)‖ = 1 := by rw [h0, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
    have hn2 : ‖(w₂ : ℂ)‖ = 1 := by rw [hw₂_conj, Complex.norm_conj, hn0]
    have h0' := (hsq_unit w₀ hn0).1 hge
    have h2' := (hsq_unit w₂ hn2).2.1 (by rw [hw₂_conj]; simpa using hge)
    have hre2 : (w₂ : ℂ).re = (w₀ : ℂ).re := by rw [hw₂_conj]; simp
    have him2 : (w₂ : ℂ).im = -(w₀ : ℂ).im := by rw [hw₂_conj]; simp
    change (Circle.exp (Real.pi * (diskToSquare w₀).1.1),
        Circle.exp (Real.pi * (diskToSquare w₀).2.1)) =
      (Circle.exp (Real.pi * (diskToSquare w₂).1.1),
        Circle.exp (Real.pi * (diskToSquare w₂).2.1))
    refine Prod.ext ?_ ?_
    · rw [h0'.2, h2'.2, hre2, him2, neg_neg]
    · exact (hexp_iff (diskToSquare w₀).2 (diskToSquare w₂).2).mpr (Or.inr (Or.inr ⟨h0'.1, h2'.1⟩))
  have hrel_13 : ∀ t : Icc (0 : ℝ) 1,
      qT (polygonArc (orientableWord 1).length ⟨1, by simp⟩ t) =
        qT (polygonArc (orientableWord 1).length ⟨3, by simp⟩ (flipUnit t)) := fun t ↦ by
    have h1 := hrot_arc ⟨1, by simp⟩ t
    have h3 := hrot_arc ⟨3, by simp⟩ (flipUnit t)
    set w₁ := rot (polygonArc (orientableWord 1).length ⟨1, by simp⟩ t)
    set w₃ := rot (polygonArc (orientableWord 1).length ⟨3, by simp⟩ (flipUnit t))
    have hθ : 2 * Real.pi * (1 / 8 + (↑(1 : ℕ) + t.1) / 4) =
        (Real.pi / 4 + Real.pi * t.1 / 2) + Real.pi / 2 := by simp; ring
    have hw₁_re : (w₁ : ℂ).re = -Real.sin (Real.pi / 4 + Real.pi * t.1 / 2) := by
      rw [h1, polygonCirclePt_val, Complex.exp_ofReal_mul_I_re, hθ, Real.cos_add_pi_div_two]
    have hw₁_im : (w₁ : ℂ).im = Real.cos (Real.pi / 4 + Real.pi * t.1 / 2) := by
      rw [h1, polygonCirclePt_val, Complex.exp_ofReal_mul_I_im, hθ, Real.sin_add_pi_div_two]
    have hw₃_ref : (w₃ : ℂ) = -starRingEnd ℂ (w₁ : ℂ) := by
      rw [h1, h3, polygonCirclePt_val, polygonCirclePt_val, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      simp only [flipUnit_val]
      have harg : (↑(2 * Real.pi * (1 / 8 + (↑(3 : ℕ) + (1 - t.1)) / 4)) * Complex.I : ℂ) =
          ↑(2 * Real.pi * (1 / 8 + (↑(1 : ℕ) + t.1) / 4)) * (-Complex.I) +
            Real.pi * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    have hge : |(w₁ : ℂ).im| ≤ -(w₁ : ℂ).re := by
      rw [hw₁_re, hw₁_im, neg_neg]; exact abs_cos_le_sin_quarter t
    have hn1 : ‖(w₁ : ℂ)‖ = 1 := by rw [h1, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
    have hn3 : ‖(w₃ : ℂ)‖ = 1 := by rw [hw₃_ref, norm_neg, Complex.norm_conj, hn1]
    have h1' := (hsq_unit w₁ hn1).2.2.1 hge
    have h3' := (hsq_unit w₃ hn3).2.2.2 (by rw [hw₃_ref]; simpa using hge)
    have hre3 : (w₃ : ℂ).re = -(w₁ : ℂ).re := by rw [hw₃_ref]; simp
    have him3 : (w₃ : ℂ).im = (w₁ : ℂ).im := by rw [hw₃_ref]; simp
    change (Circle.exp (Real.pi * (diskToSquare w₁).1.1),
        Circle.exp (Real.pi * (diskToSquare w₁).2.1)) =
      (Circle.exp (Real.pi * (diskToSquare w₃).1.1),
        Circle.exp (Real.pi * (diskToSquare w₃).2.1))
    refine Prod.ext ?_ ?_
    · exact (hexp_iff (diskToSquare w₁).1 (diskToSquare w₃).1).mpr (Or.inr (Or.inl ⟨h1'.1, h3'.1⟩))
    · rw [h1'.2, h3'.2, hre3, him3]
  have htop_bot : ∀ (u : Icc (-1 : ℝ) 1) (z₁ z₂ : closedBall (0 : ℂ) 1),
      sq z₁ = (u, ⟨1, by norm_num⟩) → sq z₂ = (u, ⟨-1, by norm_num⟩) →
        Relation.EqvGen (polygonRel (orientableWord 1)) z₁ z₂ := by
    intro u z₁ z₂ hz₁ hz₂
    obtain ⟨ts, hcos_t, hsin_t⟩ := squareEdgeParam u
    have hden : 0 < Real.sqrt (u.1 ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hz1_eq : z₁ = polygonArc (orientableWord 1).length ⟨0, by simp⟩ ts := by
      apply hsq_bij.1; rw [hz₁]
      set a₀ := rot (polygonArc (orientableWord 1).length ⟨0, by simp⟩ ts)
      have ha₀ : a₀ = polygonCirclePt (1 / 8 + ts.1 / 4) := by
        simpa [a₀] using hrot_arc ⟨0, by simp⟩ ts
      have hre : (a₀ : ℂ).re = u.1 / Real.sqrt (u.1 ^ 2 + 1) := by
        rw [ha₀, polygonCirclePt_val, Complex.exp_ofReal_mul_I_re,
          show 2 * Real.pi * (1 / 8 + ts.1 / 4) = Real.pi / 4 + Real.pi * ts.1 / 2 by ring, hcos_t]
      have him : (a₀ : ℂ).im = 1 / Real.sqrt (u.1 ^ 2 + 1) := by
        rw [ha₀, polygonCirclePt_val, Complex.exp_ofReal_mul_I_im,
          show 2 * Real.pi * (1 / 8 + ts.1 / 4) = Real.pi / 4 + Real.pi * ts.1 / 2 by ring, hsin_t]
      have hge : |(a₀ : ℂ).re| ≤ (a₀ : ℂ).im := by
        rw [hre, him, abs_div, abs_of_pos hden]
        exact div_le_div_of_nonneg_right (abs_le.mpr u.2) hden.le
      have hn : ‖(a₀ : ℂ)‖ = 1 := by rw [ha₀, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
      have hu' := (hsq_unit a₀ hn).1 hge
      ext <;> dsimp only [sq]
      · rw [hu'.2, hre, him]; field_simp [hden.ne']
      · exact hu'.1.symm
    have hz2_eq : z₂ = polygonArc (orientableWord 1).length ⟨2, by simp⟩ (flipUnit ts) := by
      apply hsq_bij.1; rw [hz₂]
      set a₂ := rot (polygonArc (orientableWord 1).length ⟨2, by simp⟩ (flipUnit ts))
      have ha₂ : a₂ = polygonCirclePt (7 / 8 - ts.1 / 4) := by
        have h := hrot_arc ⟨2, by simp⟩ (flipUnit ts)
        simp only [flipUnit_val] at h; convert h using 2; push_cast; ring
      have hre : (a₂ : ℂ).re = u.1 / Real.sqrt (u.1 ^ 2 + 1) := by
        rw [ha₂, polygonCirclePt_val, Complex.exp_ofReal_mul_I_re,
          show 2 * Real.pi * (7 / 8 - ts.1 / 4) = 2 * Real.pi - (Real.pi / 4 + Real.pi * ts.1 / 2)
            by ring, Real.cos_two_pi_sub, hcos_t]
      have him : (a₂ : ℂ).im = -(1 / Real.sqrt (u.1 ^ 2 + 1)) := by
        rw [ha₂, polygonCirclePt_val, Complex.exp_ofReal_mul_I_im,
          show 2 * Real.pi * (7 / 8 - ts.1 / 4) = 2 * Real.pi - (Real.pi / 4 + Real.pi * ts.1 / 2)
            by ring, Real.sin_two_pi_sub, hsin_t]
      have hge : |(a₂ : ℂ).re| ≤ -(a₂ : ℂ).im := by
        rw [hre, him, neg_neg, abs_div, abs_of_pos hden]
        exact div_le_div_of_nonneg_right (abs_le.mpr u.2) hden.le
      have hn : ‖(a₂ : ℂ)‖ = 1 := by rw [ha₂, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
      have hu' := (hsq_unit a₂ hn).2.1 hge
      ext <;> dsimp only [sq]
      · rw [hu'.2, hre, him, neg_neg]; field_simp [hden.ne']
      · exact hu'.1.symm
    refine Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
      ⟨⟨0, by simp⟩, ⟨2, by simp⟩, ts, by simp, by simp [hor1], hz1_eq, ?_⟩)
    simp [hor1, hz2_eq]
  have hleft_right : ∀ (v : Icc (-1 : ℝ) 1) (z₁ z₂ : closedBall (0 : ℂ) 1),
      sq z₁ = (⟨-1, by norm_num⟩, v) → sq z₂ = (⟨1, by norm_num⟩, v) →
        Relation.EqvGen (polygonRel (orientableWord 1)) z₁ z₂ := by
    intro v z₁ z₂ hz₁ hz₂
    obtain ⟨ts, hcos_t, hsin_t⟩ := squareEdgeParam v
    have hden : 0 < Real.sqrt (v.1 ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hz1_eq : z₁ = polygonArc (orientableWord 1).length ⟨1, by simp⟩ ts := by
      apply hsq_bij.1; rw [hz₁]
      set a₁ := rot (polygonArc (orientableWord 1).length ⟨1, by simp⟩ ts)
      have ha₁ : a₁ = polygonCirclePt (3 / 8 + ts.1 / 4) := by
        have h := hrot_arc ⟨1, by simp⟩ ts; convert h using 2; push_cast; ring
      have hre : (a₁ : ℂ).re = -(1 / Real.sqrt (v.1 ^ 2 + 1)) := by
        rw [ha₁, polygonCirclePt_val, Complex.exp_ofReal_mul_I_re,
          show 2 * Real.pi * (3 / 8 + ts.1 / 4) =
            (Real.pi / 4 + Real.pi * ts.1 / 2) + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two, hsin_t]
      have him : (a₁ : ℂ).im = v.1 / Real.sqrt (v.1 ^ 2 + 1) := by
        rw [ha₁, polygonCirclePt_val, Complex.exp_ofReal_mul_I_im,
          show 2 * Real.pi * (3 / 8 + ts.1 / 4) =
            (Real.pi / 4 + Real.pi * ts.1 / 2) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two, hcos_t]
      have hge : |(a₁ : ℂ).im| ≤ -(a₁ : ℂ).re := by
        rw [hre, him, neg_neg, abs_div, abs_of_pos hden]
        exact div_le_div_of_nonneg_right (abs_le.mpr v.2) hden.le
      have hn : ‖(a₁ : ℂ)‖ = 1 := by rw [ha₁, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
      have hv' := (hsq_unit a₁ hn).2.2.1 hge
      ext <;> dsimp only [sq]
      · exact hv'.1.symm
      · rw [hv'.2, hre, him, neg_neg]; field_simp [hden.ne']
    have hz2_eq : z₂ = polygonArc (orientableWord 1).length ⟨3, by simp⟩ (flipUnit ts) := by
      apply hsq_bij.1; rw [hz₂]
      set a₃ := rot (polygonArc (orientableWord 1).length ⟨3, by simp⟩ (flipUnit ts))
      have ha₃ : a₃ = polygonCirclePt (1 / 8 - ts.1 / 4) := by
        have h : a₃ = polygonCirclePt (1 / 8 + ((3 : ℕ) + (1 - ts.1)) / 4) := by
          simpa [a₃] using hrot_arc ⟨3, by simp⟩ (flipUnit ts)
        rw [h, show (1 / 8 : ℝ) + (↑(3 : ℕ) + (1 - ts.1)) / 4 = (1 / 8 - ts.1 / 4) + 1 by
          push_cast; ring, polygonCirclePt_add_one]
      have hre : (a₃ : ℂ).re = 1 / Real.sqrt (v.1 ^ 2 + 1) := by
        rw [ha₃, polygonCirclePt_val, Complex.exp_ofReal_mul_I_re,
          show 2 * Real.pi * (1 / 8 - ts.1 / 4) =
            Real.pi / 2 - (Real.pi / 4 + Real.pi * ts.1 / 2) by ring,
          Real.cos_pi_div_two_sub, hsin_t]
      have him : (a₃ : ℂ).im = v.1 / Real.sqrt (v.1 ^ 2 + 1) := by
        rw [ha₃, polygonCirclePt_val, Complex.exp_ofReal_mul_I_im,
          show 2 * Real.pi * (1 / 8 - ts.1 / 4) =
            Real.pi / 2 - (Real.pi / 4 + Real.pi * ts.1 / 2) by ring,
          Real.sin_pi_div_two_sub, hcos_t]
      have hge : |(a₃ : ℂ).im| ≤ (a₃ : ℂ).re := by
        rw [hre, him, abs_div, abs_of_pos hden]
        exact div_le_div_of_nonneg_right (abs_le.mpr v.2) hden.le
      have hn : ‖(a₃ : ℂ)‖ = 1 := by rw [ha₃, polygonCirclePt_val, Complex.norm_exp_ofReal_mul_I]
      have hv' := (hsq_unit a₃ hn).2.2.2 hge
      ext <;> dsimp only [sq]
      · exact hv'.1.symm
      · rw [hv'.2, hre, him]; field_simp [hden.ne']
    refine Relation.EqvGen.rel _ _ ((polygonRel_def _ _ _).mpr
      ⟨⟨1, by simp⟩, ⟨3, by simp⟩, ts, by simp, by simp [hor1], hz1_eq, ?_⟩)
    simp [hor1, hz2_eq]
  refine ⟨homeomorphOfQuotientMaps (isQuotientMap_polygonQuotientMk (orientableWord 1)) hqT_quot
    fun z₁ z₂ ↦ ?_⟩
  rw [polygonQuotientMk_eq_iff]
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel _ _ hab =>
      rcases (polygonRel_def _ _ _).mp hab with ⟨k₁, k₂, t, hne, hlab, rfl, rfl⟩
      have hk1 := k₁.2; have hk2 := k₂.2; simp only [orientableWord_length, mul_one] at hk1 hk2
      have hne' : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
      have hcases : (k₁.1 = 0 ∧ k₂.1 = 2) ∨ (k₁.1 = 2 ∧ k₂.1 = 0) ∨
          (k₁.1 = 1 ∧ k₂.1 = 3) ∨ (k₁.1 = 3 ∧ k₂.1 = 1) := by
        have h1 : k₁.1 = 0 ∨ k₁.1 = 1 ∨ k₁.1 = 2 ∨ k₁.1 = 3 := by omega
        have h2 : k₂.1 = 0 ∨ k₂.1 = 1 ∨ k₂.1 = 2 ∨ k₂.1 = 3 := by omega
        rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
          simp [hor1, h1, h2] at hlab hne' ⊢
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : k₁ = ⟨0, by simp⟩ := Fin.ext h1; have e2 : k₂ = ⟨2, by simp⟩ := Fin.ext h2
        subst e1; subst e2; simpa [hor1] using hrel_02 t
      · have e1 : k₁ = ⟨2, by simp⟩ := Fin.ext h1; have e2 : k₂ = ⟨0, by simp⟩ := Fin.ext h2
        subst e1; subst e2; simpa [hor1] using (hrel_02 (flipUnit t)).symm
      · have e1 : k₁ = ⟨1, by simp⟩ := Fin.ext h1; have e2 : k₂ = ⟨3, by simp⟩ := Fin.ext h2
        subst e1; subst e2; simpa [hor1] using hrel_13 t
      · have e1 : k₁ = ⟨3, by simp⟩ := Fin.ext h1; have e2 : k₂ = ⟨1, by simp⟩ := Fin.ext h2
        subst e1; subst e2; simpa [hor1] using (hrel_13 (flipUnit t)).symm
  · intro hq
    have hq1 := (hexp_iff _ _).mp (congrArg Prod.fst hq)
    have hq2 := (hexp_iff _ _).mp (congrArg Prod.snd hq)
    obtain ⟨zmid, hzmid⟩ := hsq_bij.2 ((sq z₁).1, (sq z₂).2)
    have hm1 : (sq zmid).1 = (sq z₁).1 := by rw [hzmid]
    have hm2 : (sq zmid).2 = (sq z₂).2 := by rw [hzmid]
    have h1 : Relation.EqvGen (polygonRel (orientableWord 1)) z₁ zmid := by
      rcases hq2 with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : z₁ = zmid := hsq_bij.1 (Prod.ext hm1.symm (heq.trans hm2.symm))
        rw [this]; exact Relation.EqvGen.refl _
      · exact (htop_bot (sq z₁).1 zmid z₁
          (Prod.ext hm1 (hm2.trans (Subtype.ext hb))) (Prod.ext rfl (Subtype.ext ha))).symm
      · exact htop_bot (sq z₁).1 z₁ zmid
          (Prod.ext rfl (Subtype.ext ha)) (Prod.ext hm1 (hm2.trans (Subtype.ext hb)))
    have h2 : Relation.EqvGen (polygonRel (orientableWord 1)) zmid z₂ := by
      rcases hq1 with heq | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have : zmid = z₂ := hsq_bij.1 (Prod.ext (hm1.trans heq) hm2)
        rw [this]; exact Relation.EqvGen.refl _
      · exact hleft_right (sq z₂).2 zmid z₂
          (Prod.ext (hm1.trans (Subtype.ext ha)) hm2) (Prod.ext (Subtype.ext hb) rfl)
      · exact (hleft_right (sq z₂).2 z₂ zmid
          (Prod.ext (Subtype.ext hb) rfl) (Prod.ext (hm1.trans (Subtype.ext ha)) hm2)).symm
    exact h1.trans _ _ _ h2

end Homeomorph.MappingClassGroup
