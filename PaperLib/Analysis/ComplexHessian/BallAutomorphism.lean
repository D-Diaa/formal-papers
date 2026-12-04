/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.BedfordTaylor
public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Unit Ball Möbius Automorphisms and Complex Monge–Ampère Invariance

Standard Lean axioms for unit ball Möbius automorphisms, complex and real Jacobian determinants,
and holomorphic pullback invariance of the complex Monge–Ampère operator and pluripotential
subsolutions, supersolutions, and solutions on `EuclideanSpace ℂ (Fin n)`.

## Main declarations

* **Unit ball Möbius automorphisms**: `Complex.ballMoebius`,
  `Complex.ballMoebiusPartialBiholomorphism`, `Complex.one_sub_norm_sq_ballMoebius`,
  `Complex.mapsTo_ballMoebius_ball`, `Complex.mapsTo_ballMoebius_closedBall`,
  `Complex.mapsTo_ballMoebius_sphere`, `Complex.ballMoebius_neg_apply`,
  `Complex.ballMoebius_apply_neg_apply`, `Complex.contDiffAt_ballMoebius`, and
  `Complex.differentiableOn_ballMoebius_ball`.
* **Jacobian determinants**: `Complex.fderiv_ballMoebius_det`,
  `Complex.normSq_fderiv_ballMoebius_det`, and `Complex.abs_det_fderiv_real_eq_normSq`.
* **Holomorphic pullback of complex Hessians and Monge–Ampère solutions**:
  `Complex.leviMatrix_comp_contDiffAt`, `Complex.complexHessianOp_comp_contDiffAt`,
  `Complex.contDiffOn_comp_partialBiholomorphism_of_contDiffOn`,
  `Complex.isPlurisubharmonicOn_comp_partialBiholomorphism_of_contDiffOn`,
  `Complex.isPluripotentialMASub_comp_partialBiholomorphism_of_contDiffOn`,
  `Complex.isPluripotentialMASuper_comp_partialBiholomorphism_of_contDiffOn`, and
  `Complex.isPluripotentialMASol_comp_partialBiholomorphism_of_contDiffOn`.
-/

public section

noncomputable section

open ComplexConjugate Filter Function Matrix MeasureTheory Metric Set
open scoped BigOperators CompactlySupported ComplexOrder ContDiff ENNReal InnerProductSpace Real
  Topology

namespace Complex

/-! ### Unit Ball Möbius Automorphisms -/

section BallMoebius

variable {n : ℕ}

/-- The Möbius automorphism `Φ_a` of the unit ball in `EuclideanSpace ℂ (Fin n)` centered at `a`,
sending `0 ↦ a` and `-a ↦ 0` via
`(1 + ⟪a, z⟫_ℂ)⁻¹ • (a + √(1 - ‖a‖²) • z + (1 + √(1 - ‖a‖²))⁻¹ ⟪a, z⟫_ℂ • a)`. -/
def ballMoebius (a z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  (1 + ⟪a, z⟫_ℂ)⁻¹ • (a + (s : ℂ) • z + (((1 + s)⁻¹ : ℝ) : ℂ) • (⟪a, z⟫_ℂ • a))

/-- Definitional unfolding of `Complex.ballMoebius`. -/
theorem ballMoebius_def (a : EuclideanSpace ℂ (Fin n)) :
    ballMoebius a = fun z ↦
      let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
      (1 + ⟪a, z⟫_ℂ)⁻¹ • (a + (s : ℂ) • z + (((1 + s)⁻¹ : ℝ) : ℂ) • (⟪a, z⟫_ℂ • a)) := by
  rfl

/-- Pointwise evaluation of `Complex.ballMoebius`. -/
theorem ballMoebius_apply (a z : EuclideanSpace ℂ (Fin n)) :
    ballMoebius a z =
      let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
      (1 + ⟪a, z⟫_ℂ)⁻¹ • (a + (s : ℂ) • z + (((1 + s)⁻¹ : ℝ) : ℂ) • (⟪a, z⟫_ℂ • a)) := by
  rfl

/-- `ballMoebius 0` is the identity map. -/
@[simp]
theorem ballMoebius_zero_left (z : EuclideanSpace ℂ (Fin n)) : ballMoebius 0 z = z := by
  simp [ballMoebius_apply]

/-- `ballMoebius a` sends `0` to `a`. -/
@[simp]
theorem ballMoebius_zero (a : EuclideanSpace ℂ (Fin n)) : ballMoebius a 0 = a := by
  simp [ballMoebius_apply]

/-- `ballMoebius a` sends `-a` to `0` when `‖a‖ < 1`. -/
@[simp]
theorem ballMoebius_neg_self {a : EuclideanSpace ℂ (Fin n)} (ha : ‖a‖ < 1) :
    ballMoebius a (-a) = 0 := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : (1 : ℂ) + (s : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (0 : ℝ) < 1 + s).ne'
  have hs2 : (s : ℂ) ^ 2 = (1 : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt h1a.le
  rw [ballMoebius_apply]
  dsimp only
  have hinner : ⟪a, -a⟫_ℂ = -((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_neg_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hinner]
  have hnum : a + (s : ℂ) • (-a) + (((1 + s)⁻¹ : ℝ) : ℂ) • (-((‖a‖ ^ 2 : ℝ) : ℂ) • a) = 0 := by
    have hcoeff : (1 : ℂ) - (s : ℂ) - ((1 + (s : ℂ))⁻¹ * ((‖a‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [show ((‖a‖ ^ 2 : ℝ) : ℂ) = 1 - (s : ℂ) ^ 2 by rw [hs2]; ring]
      field_simp [hs1]
      ring
    calc a + (s : ℂ) • (-a) + (((1 + s)⁻¹ : ℝ) : ℂ) • (-((‖a‖ ^ 2 : ℝ) : ℂ) • a)
        = ((1 : ℂ) - (s : ℂ) - ((1 + (s : ℂ))⁻¹ * ((‖a‖ ^ 2 : ℝ) : ℂ))) • a := by
          simp only [smul_neg, smul_smul, Complex.ofReal_inv, Complex.ofReal_add,
            Complex.ofReal_one]
          module
      _ = 0 := by rw [hcoeff, zero_smul]
  rw [hnum, smul_zero]

/-- Nonvanishing of `1 + ⟪a, z⟫_ℂ` whenever `‖a‖ < 1` and `‖z‖ ≤ 1`. -/
theorem one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one
    {a z : EuclideanSpace ℂ (Fin n)} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + ⟪a, z⟫_ℂ ≠ 0 := by
  intro h
  have h1 : ‖⟪a, z⟫_ℂ‖ = 1 := by
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
  have hle : ‖⟪a, z⟫_ℂ‖ ≤ ‖a‖ * ‖z‖ := norm_inner_le_norm a z
  have hmul : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
  linarith

/-- Exact ball identity for `Complex.ballMoebius`: for `‖a‖ < 1` and `1 + ⟪a, z⟫_ℂ ≠ 0`,
`1 - ‖ballMoebius a z‖² = (1 - ‖a‖²)(1 - ‖z‖²) / ‖1 + ⟪a, z⟫_ℂ‖²`. -/
theorem one_sub_norm_sq_ballMoebius {a z : EuclideanSpace ℂ (Fin n)}
    (ha : ‖a‖ < 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0) :
    1 - ‖ballMoebius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + ⟪a, z⟫_ℂ‖ ^ 2 := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) + s ≠ 0 := by linarith
  have hs2 : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt h1a.le
  set c : ℝ := (1 + s)⁻¹
  set w : ℂ := ⟪a, z⟫_ℂ
  set α : ℂ := 1 + (c : ℂ) * w
  set N : EuclideanSpace ℂ (Fin n) := α • a + (s : ℂ) • z
  have hN_eq : a + (s : ℂ) • z + (((1 + s)⁻¹ : ℝ) : ℂ) • (w • a) = N := by
    simp only [N, α, c, add_smul, one_smul, smul_smul]
    abel
  have hN_norm : ‖N‖ ^ 2 = ‖1 + w‖ ^ 2 - (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [@norm_add_sq ℂ]
    have hα_norm : ‖α • a‖ ^ 2 = Complex.normSq α * ‖a‖ ^ 2 := by
      rw [norm_smul, mul_pow, Complex.normSq_eq_norm_sq]
    have hz_norm : ‖(s : ℂ) • z‖ ^ 2 = s ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcross : RCLike.re ⟪α • a, (s : ℂ) • z⟫_ℂ = s * (w.re + c * Complex.normSq w) := by
      rw [inner_smul_left, inner_smul_right]
      have hre : ((s : ℂ) * (starRingEnd ℂ α * w)).re = s * (starRingEnd ℂ α * w).re := by
        simp
      rw [RCLike.re_to_complex, mul_left_comm, hre]
      congr 1
      have hmul : starRingEnd ℂ α * w = w + (c : ℂ) * ((Complex.normSq w : ℝ) : ℂ) := by
        have hcw : starRingEnd ℂ w * w = ((Complex.normSq w : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.normSq_eq_norm_sq]
          push_cast
          rfl
        simp only [α, map_add, map_one, map_mul, Complex.conj_ofReal, add_mul, one_mul, mul_assoc]
        rw [hcw]
      rw [hmul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have hα_sq : Complex.normSq α = 1 + 2 * c * w.re + c ^ 2 * Complex.normSq w := by
      simp only [α, Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
        Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add]
      ring
    have h1w_sq : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + Complex.normSq w := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add]
      ring
    rw [hα_norm, hz_norm, hcross, hα_sq, h1w_sq]
    have ha_sq : ‖a‖ ^ 2 = 1 - s ^ 2 := by linarith [hs2]
    rw [ha_sq]
    dsimp only [c]
    field_simp [hs1]
    ring
  rw [ballMoebius_apply]
  dsimp only
  change 1 - ‖(1 + w)⁻¹ • (a + (s : ℂ) • z + (((1 + s)⁻¹ : ℝ) : ℂ) • (w • a))‖ ^ 2 =
    (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + w‖ ^ 2
  rw [hN_eq, norm_smul, norm_inv, mul_pow, inv_pow, hN_norm]
  have hd_pos : 0 < ‖1 + w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  field_simp [hd_pos.ne']
  ring

/-- For `a ∈ ball 0 1`, `ballMoebius a` maps `ball 0 1` into `ball 0 1`. -/
theorem mapsTo_ballMoebius_ball {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    MapsTo (ballMoebius a) (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
      (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at ha hz ⊢
  have hd := one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one ha hz.le
  have hid := one_sub_norm_sq_ballMoebius ha hd
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hd2 : 0 < ‖1 + ⟪a, z⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hpos : 0 < 1 - ‖ballMoebius a z‖ ^ 2 := by
    rw [hid]
    exact div_pos (mul_pos h1a h1z) hd2
  nlinarith [norm_nonneg (ballMoebius a z)]

/-- For `a ∈ ball 0 1`, `ballMoebius a` maps `closedBall 0 1` into `closedBall 0 1`. -/
theorem mapsTo_ballMoebius_closedBall {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    MapsTo (ballMoebius a) (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1)
      (closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at ha
  rw [mem_closedBall_zero_iff] at hz ⊢
  have hd := one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one ha hz
  have hid := one_sub_norm_sq_ballMoebius ha hd
  have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hd2 : 0 ≤ ‖1 + ⟪a, z⟫_ℂ‖ ^ 2 := sq_nonneg _
  have hnn : 0 ≤ 1 - ‖ballMoebius a z‖ ^ 2 := by
    rw [hid]
    exact div_nonneg (mul_nonneg h1a h1z) hd2
  nlinarith [norm_nonneg (ballMoebius a z)]

/-- For `a ∈ ball 0 1`, `ballMoebius a` maps `sphere 0 1` into `sphere 0 1`. -/
theorem mapsTo_ballMoebius_sphere {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    MapsTo (ballMoebius a) (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
      (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at ha
  rw [mem_sphere_zero_iff_norm] at hz ⊢
  have hd := one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one ha hz.le
  have hid := one_sub_norm_sq_ballMoebius ha hd
  rw [hz, one_pow, sub_self, mul_zero, zero_div] at hid
  nlinarith [norm_nonneg (ballMoebius a z)]

/-- Denominator transformation identity for `ballMoebius`: when `‖a‖ < 1` and `1 + ⟪a, z⟫_ℂ ≠ 0`,
`1 + ⟪-a, ballMoebius a z⟫_ℂ = (1 - ‖a‖ ^ 2) / (1 + ⟪a, z⟫_ℂ)`. -/
private lemma one_add_inner_neg_ballMoebius {a z : EuclideanSpace ℂ (Fin n)}
    (ha : ‖a‖ < 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0) :
    1 + ⟪-a, ballMoebius a z⟫_ℂ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + ⟪a, z⟫_ℂ) := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs1 : (1 : ℂ) + (s : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [Real.sqrt_nonneg (1 - ‖a‖ ^ 2)] : (0 : ℝ) < 1 + s).ne'
  have hs2 : (s : ℂ) ^ 2 = 1 - (‖a‖ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt h1a.le
  rw [ballMoebius_apply]
  change 1 + ⟪-a, (1 + ⟪a, z⟫_ℂ)⁻¹ •
      (a + (s : ℂ) • z + (((1 + s)⁻¹ : ℝ) : ℂ) • (⟪a, z⟫_ℂ • a))⟫_ℂ =
    ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + ⟪a, z⟫_ℂ)
  rw [inner_neg_left, inner_smul_right, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  push_cast
  field_simp [hd, hs1]
  linear_combination -⟪a, z⟫_ℂ * hs2

private lemma ballMoebius_neg_vec_algebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s c d w : ℂ} (hs : s ≠ 0) (hd : d ≠ 0) (hwd : d = 1 + w) (hc : (1 + s) * c = 1) (a z : E) :
    (s ^ 2 / d)⁻¹ • (-a + s • (d⁻¹ • (a + s • z + c • (w • a))) +
      c • ((s ^ 2 / d - 1) • (-a))) = z := by
  have hs1 : 1 + s ≠ 0 := fun h ↦ by simp [h] at hc
  have h1w : 1 + w ≠ 0 := hwd ▸ hd
  have hc_eq : c = (1 + s)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hc)
  have hz_coeff : (s ^ 2 / d)⁻¹ * (s * (d⁻¹ * s)) = 1 := by field_simp [hd, hs]
  have ha_coeff : (s ^ 2 / d)⁻¹ *
      (-1 + s * d⁻¹ + s * (d⁻¹ * (c * w)) - c * (s ^ 2 / d - 1)) = 0 := by
    rw [hc_eq, hwd]
    field_simp [h1w, hs1, hs]
    ring
  calc (s ^ 2 / d)⁻¹ • (-a + s • (d⁻¹ • (a + s • z + c • (w • a))) +
        c • ((s ^ 2 / d - 1) • (-a)))
      = ((s ^ 2 / d)⁻¹ * (s * (d⁻¹ * s))) • z +
          ((s ^ 2 / d)⁻¹ * (-1 + s * d⁻¹ + s * (d⁻¹ * (c * w)) - c * (s ^ 2 / d - 1))) • a := by
          simp only [smul_add, smul_neg, smul_smul]
          module
    _ = (1 : ℂ) • z + (0 : ℂ) • a := by rw [hz_coeff, ha_coeff]
    _ = z := by simp

/-- General involution identity for `ballMoebius` whenever `‖a‖ < 1` and `1 + ⟪a, z⟫_ℂ ≠ 0`. -/
private lemma ballMoebius_neg_apply_of_ne_zero {a z : EuclideanSpace ℂ (Fin n)}
    (ha : ‖a‖ < 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0) :
    ballMoebius (-a) (ballMoebius a z) = z := by
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_ne : (s : ℂ) ≠ 0 := by
    have : 0 < s := Real.sqrt_pos.mpr h1a
    exact_mod_cast this.ne'
  have hs1 : (1 : ℝ) + s ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖a‖ ^ 2)]
  have hs2 : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = (s : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt h1a.le).symm
  have hc : (1 + (s : ℂ)) * (((1 + s)⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hs1
  have hden := one_add_inner_neg_ballMoebius ha hd
  have hin : ⟪-a, ballMoebius a z⟫_ℂ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + ⟪a, z⟫_ℂ) - 1 :=
    eq_sub_of_add_eq' hden
  rw [ballMoebius_apply (-a)]
  dsimp only
  simp only [norm_neg]
  rw [hden, hin, hs2, ballMoebius_apply a z]
  exact ballMoebius_neg_vec_algebra hs_ne hd rfl hc a z

/-- Involution law on the closed unit ball: `ballMoebius (-a) (ballMoebius a z) = z` for
`a ∈ ball 0 1` and `z ∈ closedBall 0 1`. -/
@[simp]
theorem ballMoebius_neg_apply {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ballMoebius (-a) (ballMoebius a z) = z := by
  rw [mem_ball_zero_iff] at ha
  rw [mem_closedBall_zero_iff] at hz
  exact ballMoebius_neg_apply_of_ne_zero ha
    (one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one ha hz)

/-- Involution law in the opposite order: `ballMoebius a (ballMoebius (-a) z) = z` for
`a ∈ ball 0 1` and `z ∈ closedBall 0 1`. -/
@[simp]
theorem ballMoebius_apply_neg_apply {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hz : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) 1) :
    ballMoebius a (ballMoebius (-a) z) = z := by
  have hna : -a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using ha
  simpa only [neg_neg] using ballMoebius_neg_apply hna hz

/-- `ballMoebius a` is complex-smooth (`ContDiffAt ℂ ⊤`) at every `z` with `‖a‖ < 1` and
`1 + ⟪a, z⟫_ℂ ≠ 0`. -/
theorem contDiffAt_ballMoebius {a z : EuclideanSpace ℂ (Fin n)}
    (_ha : ‖a‖ < 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0) :
    ContDiffAt ℂ ⊤ (ballMoebius a) z := by
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  let c : ℂ := (((1 + s)⁻¹ : ℝ) : ℂ)
  have hinner : ContDiff ℂ ⊤ (fun w : EuclideanSpace ℂ (Fin n) ↦ ⟪a, w⟫_ℂ) :=
    (innerSL ℂ a).contDiff
  have hden : ContDiffAt ℂ ⊤ (fun w : EuclideanSpace ℂ (Fin n) ↦ (1 + ⟪a, w⟫_ℂ)⁻¹) z :=
    (contDiff_const.add hinner).contDiffAt.inv hd
  have h1 : ContDiff ℂ ⊤ (fun w : EuclideanSpace ℂ (Fin n) ↦ a + (s : ℂ) • w) :=
    contDiff_const.add (contDiff_id.const_smul (s : ℂ))
  have h2 : ContDiff ℂ ⊤ (fun w : EuclideanSpace ℂ (Fin n) ↦ c • (⟪a, w⟫_ℂ • a)) :=
    (hinner.smul contDiff_const).const_smul c
  have hnum : ContDiffAt ℂ ⊤ (fun w : EuclideanSpace ℂ (Fin n) ↦
      a + (s : ℂ) • w + c • (⟪a, w⟫_ℂ • a)) z := (h1.add h2).contDiffAt
  exact (hden.smul hnum).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
    rw [ballMoebius_apply]; rfl)

/-- For `a ∈ ball 0 1`, `ballMoebius a` is complex differentiable on `ball 0 1`. -/
theorem differentiableOn_ballMoebius_ball {a : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    DifferentiableOn ℂ (ballMoebius a) (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff] at ha hz
  have hd := one_add_inner_ne_zero_of_norm_lt_one_of_norm_le_one ha hz.le
  exact ((contDiffAt_ballMoebius ha hd).differentiableAt (by simp)).differentiableWithinAt

/-- Bundled partial biholomorphism of the open unit ball `ball (0 : EuclideanSpace ℂ (Fin n)) 1`
given by `ballMoebius a` with inverse `ballMoebius (-a)`. -/
def ballMoebiusPartialBiholomorphism (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    PartialBiholomorphism (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
  have hna : -a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using ha
  PartialBiholomorphism.mkOfOpen (ballMoebius a) (ballMoebius (-a))
    (ball (0 : EuclideanSpace ℂ (Fin n)) 1) (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    isOpen_ball isOpen_ball
    (mapsTo_ballMoebius_ball ha) (mapsTo_ballMoebius_ball hna)
    (fun _ hz ↦ ballMoebius_neg_apply ha (ball_subset_closedBall hz))
    (fun _ hz ↦ ballMoebius_apply_neg_apply ha (ball_subset_closedBall hz))
    (differentiableOn_ballMoebius_ball ha) (differentiableOn_ballMoebius_ball hna)

/-- Forward evaluation of `Complex.ballMoebiusPartialBiholomorphism`. -/
@[simp]
theorem ballMoebiusPartialBiholomorphism_apply (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) (z : EuclideanSpace ℂ (Fin n)) :
    ballMoebiusPartialBiholomorphism a ha z = ballMoebius a z := by
  exact PartialBiholomorphism.mkOfOpen_apply _ _ _ _ _ _ _ _ _ _ _ _ z

/-- Inverse evaluation of `Complex.ballMoebiusPartialBiholomorphism`. -/
@[simp]
theorem ballMoebiusPartialBiholomorphism_symm_apply (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) (w : EuclideanSpace ℂ (Fin n)) :
    (ballMoebiusPartialBiholomorphism a ha).symm w = ballMoebius (-a) w := by
  exact PartialBiholomorphism.mkOfOpen_symm_apply _ _ _ _ _ _ _ _ _ _ _ _ w

/-- Source set of `Complex.ballMoebiusPartialBiholomorphism` is `ball 0 1`. -/
@[simp]
theorem ballMoebiusPartialBiholomorphism_source (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (ballMoebiusPartialBiholomorphism a ha).source = ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  exact PartialBiholomorphism.mkOfOpen_source _ _ _ _ _ _ _ _ _ _ _ _

/-- Target set of `Complex.ballMoebiusPartialBiholomorphism` is `ball 0 1`. -/
@[simp]
theorem ballMoebiusPartialBiholomorphism_target (a : EuclideanSpace ℂ (Fin n))
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (ballMoebiusPartialBiholomorphism a ha).target = ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  exact PartialBiholomorphism.mkOfOpen_target _ _ _ _ _ _ _ _ _ _ _ _

end BallMoebius

/-! ### Complex and Real Jacobian Determinants and Monge–Ampère Transformation -/

section JacobianAndMA

variable {n : ℕ}

/-- Algebraic identity equating the product-rule Fréchet derivative of `ballMoebius a` to the
rank-one perturbation `(s / d) (I - u ⊗ v)`. -/
private lemma fderiv_ballMoebius_vec_algebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s c d w t : ℂ} (hc : (1 + s) * c = 1) (hwd : d = 1 + w) (a z v : E) :
    d⁻¹ • (s • v + c • (t • a)) + (-(d ^ 2)⁻¹ * t) • (a + s • z + c • (w • a)) =
      (s / d) • (v - (d⁻¹ * t) • (z + c • a)) := by
  have hs1 : 1 + s ≠ 0 := fun h ↦ by simp [h] at hc
  have hc_eq : c = (1 + s)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hc)
  have hv_coeff : d⁻¹ * s = s / d := by ring
  have hz_coeff : -(d ^ 2)⁻¹ * t * s = (s / d) * (-(d⁻¹ * t)) := by ring
  have ha_coeff : d⁻¹ * (c * t) + (-(d ^ 2)⁻¹ * t) * (1 + c * w) =
      (s / d) * (-(d⁻¹ * t) * c) := by
    rw [hc_eq, hwd]
    field_simp [hs1]
    ring
  calc d⁻¹ • (s • v + c • (t • a)) + (-(d ^ 2)⁻¹ * t) • (a + s • z + c • (w • a))
      = (d⁻¹ * s) • v + (-(d ^ 2)⁻¹ * t * s) • z +
          (d⁻¹ * (c * t) + (-(d ^ 2)⁻¹ * t) * (1 + c * w)) • a := by
          simp only [smul_add, smul_smul]
          module
    _ = (s / d) • v + ((s / d) * (-(d⁻¹ * t))) • z + ((s / d) * (-(d⁻¹ * t) * c)) • a := by
          rw [hv_coeff, hz_coeff, ha_coeff]
    _ = (s / d) • (v - (d⁻¹ * t) • (z + c • a)) := by
          simp only [smul_add, smul_smul, sub_eq_add_neg]
          module

/-- Explicit complex Fréchet derivative of `ballMoebius a` at `z` when `‖a‖ < 1` and
`1 + ⟪a, z⟫_ℂ ≠ 0`. -/
private lemma hasFDerivAt_ballMoebius {a z : EuclideanSpace ℂ (Fin n)}
    (_ha : ‖a‖ < 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0) :
    let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    let c : ℝ := (1 + s)⁻¹
    let d : ℂ := 1 + ⟪a, z⟫_ℂ
    HasFDerivAt (ballMoebius a)
      (((s : ℂ) / d) •
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) -
          (d⁻¹ • innerSL ℂ a).smulRight (z + ((c : ℝ) : ℂ) • a)))
      z := by
  intro s c d
  have hs1 : (1 : ℝ) + s ≠ 0 := by linarith [Real.sqrt_nonneg (1 - ‖a‖ ^ 2)]
  have hc : (1 + (s : ℂ)) * ((c : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hs1
  have hden_fn : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ 1 + ⟪a, w⟫_ℂ)
      (innerSL ℂ a) z := by
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℂ (Fin n) ↦ (1 : ℂ))
        (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) z := hasFDerivAt_const (1 : ℂ) z
    have hadd := hconst.add ((innerSL ℂ a).hasFDerivAt (x := z))
    rw [zero_add] at hadd
    exact hadd
  have hinv : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ (1 + ⟪a, w⟫_ℂ)⁻¹)
      (-(d ^ 2)⁻¹ • innerSL ℂ a) z := by
    refine ((hasFDerivAt_inv hd).comp z hden_fn).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [d, mul_comm]
  have hnum : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦
      a + (s : ℂ) • w + ((c : ℝ) : ℂ) • (⟪a, w⟫_ℂ • a))
      ((s : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) +
        ((c : ℝ) : ℂ) • ((innerSL ℂ a).smulRight a)) z := by
    have h1 := (hasFDerivAt_const a z).add ((hasFDerivAt_id (𝕜 := ℂ) z).const_smul (s : ℂ))
    rw [zero_add] at h1
    have h2 := (((innerSL ℂ a).smulRight a).hasFDerivAt (x := z)).const_smul ((c : ℝ) : ℂ)
    exact h1.add h2
  have hsmul : HasFDerivAt (ballMoebius a)
      (d⁻¹ • ((s : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) +
          ((c : ℝ) : ℂ) • ((innerSL ℂ a).smulRight a)) +
        (-(d ^ 2)⁻¹ • innerSL ℂ a).smulRight
          (a + (s : ℂ) • z + ((c : ℝ) : ℂ) • (⟪a, z⟫_ℂ • a))) z := by
    refine (hinv.smul hnum).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    rw [ballMoebius_apply]
    rfl
  refine hsmul.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, innerSL_apply_apply, smul_eq_mul]
  dsimp only [d]
  exact fderiv_ballMoebius_vec_algebra (w := ⟪a, z⟫_ℂ) (t := ⟪a, v⟫_ℂ) hc rfl a z v

/-- **Complex Jacobian determinant of `ballMoebius a`**: for `a ∈ ball 0 1` and `1 + ⟪a, z⟫_ℂ ≠ 0`,
`det (D_ℂ (ballMoebius a) z) = (√(1 - ‖a‖²) / (1 + ⟪a, z⟫_ℂ)) ^ (n + 1)`. -/
theorem fderiv_ballMoebius_det {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0) :
    (fderiv ℂ (ballMoebius a) z).det =
      ((Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) / (1 + ⟪a, z⟫_ℂ)) ^ (n + 1) := by
  rw [mem_ball_zero_iff] at ha
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  set c : ℝ := (1 + s)⁻¹
  set d : ℂ := 1 + ⟪a, z⟫_ℂ
  have hs1 : (1 : ℂ) + (s : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [Real.sqrt_nonneg (1 - ‖a‖ ^ 2)] : (0 : ℝ) < 1 + s).ne'
  have hs2 : (s : ℂ) ^ 2 = 1 - (‖a‖ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt h1a.le
  have hfd := hasFDerivAt_ballMoebius ha hd
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    ((s : ℂ) / d) •
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) -
        (d⁻¹ • innerSL ℂ a).smulRight (z + ((c : ℝ) : ℂ) • a))
  have hL : (fderiv ℂ (ballMoebius a) z).det = L.toLinearMap.det := by
    rw [hfd.fderiv]
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let u : Fin n → ℂ := fun i ↦ (z + ((c : ℝ) : ℂ) • a).ofLp i
  let v : Fin n → ℂ := fun j ↦ d⁻¹ * conj (a.ofLp j)
  have hmat : LinearMap.toMatrix b b (L.toLinearMap) =
      ((s : ℂ) / d) • (1 - Matrix.vecMulVec u v) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    have hbj : b j = EuclideanSpace.single j (1 : ℂ) := by
      simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    have hrepr : ∀ x : EuclideanSpace ℂ (Fin n), b.repr x i = x.ofLp i := fun x ↦ by
      simp [b]
    rw [hrepr]
    simp only [L, ContinuousLinearMap.coe_coe, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul, PiLp.smul_apply, PiLp.sub_apply]
    rw [hbj, EuclideanSpace.inner_single_right]
    simp only [PiLp.single_apply, one_mul]
    simp only [u, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring
  have hvu : v ⬝ᵥ u = d⁻¹ * (⟪a, z⟫_ℂ + ((c : ℝ) : ℂ) * ((‖a‖ : ℂ) ^ 2)) := by
    simp only [dotProduct, v, u, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h_az : ⟪a, z⟫_ℂ = ∑ j : Fin n, conj (a.ofLp j) * z.ofLp j := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, mul_comm]
    have h_aa : ((‖a‖ : ℂ) ^ 2) = ∑ j : Fin n, conj (a.ofLp j) * a.ofLp j := by
      have ha_self : (⟪a, a⟫_ℂ : ℂ) = ((‖a‖ : ℂ) ^ 2) := by
        rw [inner_self_eq_norm_sq_to_K]; rfl
      rw [← ha_self, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, mul_comm]
    rw [h_az, h_aa]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdet_mat : (1 - Matrix.vecMulVec u v).det = (s : ℂ) / d := by
    rw [TauCeti.det_one_sub_vecMulVec, hvu]
    have hinner_d : ⟪a, z⟫_ℂ = d - 1 := eq_sub_of_add_eq' rfl
    have ha_sq : (‖a‖ : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by rw [hs2]; ring
    rw [hinner_d, ha_sq]
    dsimp only [c]
    push_cast
    field_simp [hd, hs1]
    ring
  rw [hL, show (L : _ →ₗ[ℂ] _) = L.toLinearMap from rfl, ← LinearMap.det_toMatrix b L.toLinearMap,
    hmat, Matrix.det_smul, Fintype.card_fin, hdet_mat, pow_succ]

/-- **Squared modulus of the complex Jacobian determinant of `ballMoebius a`**: for `a ∈ ball 0 1`
and `1 + ⟪a, z⟫_ℂ ≠ 0`,
`‖det (D_ℂ (ballMoebius a) z)‖² = ((1 - ‖a‖²) / ‖1 + ⟪a, z⟫_ℂ‖²) ^ (n + 1)`. -/
theorem normSq_fderiv_ballMoebius_det {a z : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) (hd : 1 + ⟪a, z⟫_ℂ ≠ 0) :
    Complex.normSq (fderiv ℂ (ballMoebius a) z).det =
      ((1 - ‖a‖ ^ 2) / ‖1 + ⟪a, z⟫_ℂ‖ ^ 2) ^ (n + 1) := by
  rw [fderiv_ballMoebius_det ha hd, map_pow, Complex.normSq_div, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq]
  rw [mem_ball_zero_iff] at ha
  have h1a : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [← sq, Real.sq_sqrt h1a]

/-- **Complex Hessian (Levi) matrix transformation rule under holomorphic maps**:
for `hΦ : ContDiffAt ℂ 2 Φ z` and `hv : ContDiffAt ℝ 2 v (Φ z)`,
`leviMatrix (v ∘ Φ) z = J* * leviMatrix v (Φ z) * J`. -/
theorem leviMatrix_comp_contDiffAt
    {Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {v : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hv : ContDiffAt ℝ 2 v (Φ z)) (hΦ : ContDiffAt ℂ 2 Φ z) :
    let J := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis (fderiv ℂ Φ z : _)
    leviMatrix (fun w ↦ v (Φ w)) z = star J * leviMatrix v (Φ z) * J := by
  intro J
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have hbasis : ∀ k : Fin n,
      fderiv ℂ Φ z (EuclideanSpace.single k (1 : ℂ)) =
        ∑ a : Fin n, J a k • EuclideanSpace.single a (1 : ℂ) := fun k ↦ by
    have hsum := b.sum_repr (fderiv ℂ Φ z (b k))
    rw [← EuclideanSpace.basisFun_apply (ι := Fin n) (𝕜 := ℂ) k, ← hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcoeff : (b.repr (fderiv ℂ Φ z (b k))).ofLp a = J a k := by
      dsimp only [J]
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]
      rfl
    rw [hcoeff, EuclideanSpace.basisFun_apply]
  ext i j
  rw [leviMatrix_apply]
  change TauCeti.leviForm (v ∘ Φ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [TauCeti.leviForm_comp_apply hv hΦ, hbasis i, hbasis j]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply,
    smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.star_apply, RCLike.star_def, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [leviMatrix_apply]
  ring

/-- **Complex Monge–Ampère operator transformation rule under holomorphic maps**:
for `hΦ : ContDiffAt ℂ 2 Φ z` and `hv : ContDiffAt ℝ 2 v (Φ z)`,
`H_n[v ∘ Φ](z) = ‖det(D_ℂ Φ(z))‖² * H_n[v](Φ(z))`. -/
theorem complexHessianOp_comp_contDiffAt
    {Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {v : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hv : ContDiffAt ℝ 2 v (Φ z)) (hΦ : ContDiffAt ℂ 2 Φ z) :
    complexHessianOp n (fun w ↦ v (Φ w)) z =
      Complex.normSq (fderiv ℂ Φ z).det * complexHessianOp n v (Φ z) := by
  let J := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis (fderiv ℂ Φ z : _)
  rw [complexHessianOp_def, hermitianElemSymm_self, leviMatrix_comp_contDiffAt hv hΦ,
    Matrix.det_mul, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
  have hJ : J.det = (fderiv ℂ Φ z).det :=
    LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis _
  rw [hJ, RCLike.star_def]
  have hmul : conj (fderiv ℂ Φ z).det * (leviMatrix v (Φ z)).det * (fderiv ℂ Φ z).det =
      ((Complex.normSq (fderiv ℂ Φ z).det : ℝ) : ℂ) * (leviMatrix v (Φ z)).det := by
    have hconj : conj (fderiv ℂ Φ z).det * (fderiv ℂ Φ z).det =
        ((Complex.normSq (fderiv ℂ Φ z).det : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    calc conj (fderiv ℂ Φ z).det * (leviMatrix v (Φ z)).det * (fderiv ℂ Φ z).det
        = (conj (fderiv ℂ Φ z).det * (fderiv ℂ Φ z).det) * (leviMatrix v (Φ z)).det := by ring
      _ = ((Complex.normSq (fderiv ℂ Φ z).det : ℝ) : ℂ) * (leviMatrix v (Φ z)).det := by
          rw [hconj]
  rw [hmul, Complex.re_ofReal_mul, ← hermitianElemSymm_self, ← complexHessianOp_def]

/-- Composition of a `C²` function on `e.target` with a `C²` partial biholomorphism `e` is `C²` on
`e.source`. -/
theorem contDiffOn_comp_partialBiholomorphism_of_contDiffOn
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (e : PartialBiholomorphism E₁ E₂) {v : E₂ → ℝ}
    (he : ContDiffOn ℂ 2 e e.source) (hv : ContDiffOn ℝ 2 v e.target) :
    ContDiffOn ℝ 2 (fun z ↦ v (e z)) e.source :=
  hv.comp (he.restrict_scalars ℝ) fun _ hz ↦ e.map_source hz

/-- **Plurisubharmonic invariance under `C²` partial biholomorphisms**:
if `v ∈ C²(e.target) ∩ PSH(e.target)` and `ContDiffOn ℂ 2 e e.source`, then
`v ∘ e ∈ PSH(e.source)`. -/
theorem isPlurisubharmonicOn_comp_partialBiholomorphism_of_contDiffOn
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (e : PartialBiholomorphism E₁ E₂) {v : E₂ → ℝ}
    (he : ContDiffOn ℂ 2 e e.source) (hv_c2 : ContDiffOn ℝ 2 v e.target)
    (hv_psh : IsPlurisubharmonicOn (fun w ↦ (v w : EReal)) e.target) :
    IsPlurisubharmonicOn (fun z ↦ (v (e z) : EReal)) e.source := by
  have hcomp_c2 := contDiffOn_comp_partialBiholomorphism_of_contDiffOn e he hv_c2
  rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg e.open_source hcomp_c2]
  have hlevi_nn :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg e.open_target hv_c2).1 hv_psh
  intro z hz w
  have he_at : ContDiffAt ℂ 2 e z := he.contDiffAt (e.open_source.mem_nhds hz)
  have hv_at : ContDiffAt ℝ 2 v (e z) := hv_c2.contDiffAt (e.open_target.mem_nhds (e.map_source hz))
  change 0 ≤ (TauCeti.leviForm (v ∘ e) z w w).re
  rw [TauCeti.leviForm_comp_apply hv_at he_at w w]
  exact hlevi_nn (e z) (e.map_source hz) (fderiv ℂ e z w)

/-- The absolute value of the real Jacobian determinant of a complex-differentiable map equals
`Complex.normSq (fderiv ℂ Φ z).det`. -/
theorem abs_det_fderiv_real_eq_normSq
    {Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {z : EuclideanSpace ℂ (Fin n)}
    (hΦ : DifferentiableAt ℂ Φ z) :
    |(fderiv ℝ Φ z).det| = Complex.normSq (fderiv ℂ Φ z).det := by
  have hf : fderiv ℝ Φ z = (fderiv ℂ Φ z).restrictScalars ℝ := hΦ.fderiv_restrictScalars ℝ
  rw [hf]
  change |((fderiv ℂ Φ z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin n)).restrictScalars ℝ).det| = _
  rw [LinearMap.det_restrictScalars_eq_normSq, abs_of_nonneg (Complex.normSq_nonneg _)]

/-- **Pullback invariance of `IsPluripotentialMASub`** under `C²` partial biholomorphisms for `C²`
plurisubharmonic functions. -/
theorem isPluripotentialMASub_comp_partialBiholomorphism_of_contDiffOn
    (e : PartialBiholomorphism (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)))
    (he : ContDiffOn ℂ 2 e e.source) {g : EuclideanSpace ℂ (Fin n) → ℝ → ℝ}
    {v : EuclideanSpace ℂ (Fin n) → ℝ} (hv_c2 : ContDiffOn ℝ 2 v e.target)
    (hv_sub : IsPluripotentialMASub e.target g v) :
    IsPluripotentialMASub e.source
      (fun z r ↦ Complex.normSq (fderiv ℂ e z).det * g (e z) r) (fun z ↦ v (e z)) := by
  rcases (isPluripotentialMASub_iff e.target g v).mp hv_sub with ⟨_, hv_psh, hmeas⟩
  have hcomp_c2 := contDiffOn_comp_partialBiholomorphism_of_contDiffOn e he hv_c2
  have hcomp_psh := isPlurisubharmonicOn_comp_partialBiholomorphism_of_contDiffOn e he hv_c2 hv_psh
  refine ⟨hcomp_c2.continuousOn, hcomp_psh, ?_⟩
  rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn e.open_source hcomp_c2 hcomp_psh,
    Measure.restrict_restrict e.open_source.measurableSet, inter_self]
  rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn e.open_target hv_c2 hv_psh,
    Measure.restrict_restrict e.open_target.measurableSet, inter_self] at hmeas
  rw [Measure.le_iff]
  intro s hs
  let s₀ := s ∩ e.source
  have hs₀ : MeasurableSet s₀ := hs.inter e.open_source.measurableSet
  have he_fderiv : ∀ z ∈ s₀, HasFDerivWithinAt e (fderiv ℝ e z) s₀ z := fun z hz ↦
    ((e.differentiableAt hz.2).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have he_inj : InjOn e s₀ := e.bijOn.injOn.mono inter_subset_right
  have himg_sub : e '' s₀ ⊆ e.target := fun w hw ↦ by
    rcases hw with ⟨z, hz, rfl⟩
    exact e.map_source hz.2
  have himg_meas : MeasurableSet (e '' s₀) :=
    measurable_image_of_fderivWithin hs₀ he_fderiv he_inj
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    withDensity_apply _ hs₀, withDensity_apply _ hs₀]
  have hlhs : (∫⁻ z in s₀, ENNReal.ofReal (Complex.normSq (fderiv ℂ e z).det *
        g (e z) (v (e z))) ∂volume) =
      ∫⁻ w in e '' s₀, ENNReal.ofReal (g w (v w)) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs₀ he_fderiv he_inj]
    refine setLIntegral_congr_fun hs₀ fun z hz ↦ ?_
    rw [abs_det_fderiv_real_eq_normSq (e.differentiableAt hz.2),
      ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  have hrhs : (∫⁻ z in s₀, ENNReal.ofReal ((2 : ℝ) ^ n *
        complexHessianOp n (fun w ↦ v (e w)) z) ∂volume) =
      ∫⁻ w in e '' s₀, ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n v w) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs₀ he_fderiv he_inj]
    refine setLIntegral_congr_fun hs₀ fun z hz ↦ ?_
    have he_at : ContDiffAt ℂ 2 e z := he.contDiffAt (e.open_source.mem_nhds hz.2)
    have hv_at : ContDiffAt ℝ 2 v (e z) :=
      hv_c2.contDiffAt (e.open_target.mem_nhds (e.map_source hz.2))
    rw [abs_det_fderiv_real_eq_normSq (e.differentiableAt hz.2),
      ← ENNReal.ofReal_mul (Complex.normSq_nonneg _),
      complexHessianOp_comp_contDiffAt hv_at he_at]
    ring_nf
  rw [hlhs, hrhs]
  have hstep := Measure.le_iff.mp hmeas (e '' s₀) himg_meas
  rwa [Measure.restrict_apply himg_meas, Measure.restrict_apply himg_meas,
    inter_eq_left.mpr himg_sub, withDensity_apply _ himg_meas,
    withDensity_apply _ himg_meas] at hstep

/-- **Pullback invariance of `IsPluripotentialMASuper`** under `C²` partial biholomorphisms for
`C²` plurisubharmonic functions. -/
theorem isPluripotentialMASuper_comp_partialBiholomorphism_of_contDiffOn
    (e : PartialBiholomorphism (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)))
    (he : ContDiffOn ℂ 2 e e.source) {g : EuclideanSpace ℂ (Fin n) → ℝ → ℝ}
    {v : EuclideanSpace ℂ (Fin n) → ℝ} (hv_c2 : ContDiffOn ℝ 2 v e.target)
    (hv_super : IsPluripotentialMASuper e.target g v) :
    IsPluripotentialMASuper e.source
      (fun z r ↦ Complex.normSq (fderiv ℂ e z).det * g (e z) r) (fun z ↦ v (e z)) := by
  rcases (isPluripotentialMASuper_iff e.target g v).mp hv_super with ⟨_, hv_psh, hmeas⟩
  have hcomp_c2 := contDiffOn_comp_partialBiholomorphism_of_contDiffOn e he hv_c2
  have hcomp_psh := isPlurisubharmonicOn_comp_partialBiholomorphism_of_contDiffOn e he hv_c2 hv_psh
  refine ⟨hcomp_c2.continuousOn, hcomp_psh, ?_⟩
  rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn e.open_source hcomp_c2 hcomp_psh,
    Measure.restrict_restrict e.open_source.measurableSet, inter_self]
  rw [bedfordTaylorMeasure_eq_withDensity_of_contDiffOn e.open_target hv_c2 hv_psh,
    Measure.restrict_restrict e.open_target.measurableSet, inter_self] at hmeas
  rw [Measure.le_iff]
  intro s hs
  let s₀ := s ∩ e.source
  have hs₀ : MeasurableSet s₀ := hs.inter e.open_source.measurableSet
  have he_fderiv : ∀ z ∈ s₀, HasFDerivWithinAt e (fderiv ℝ e z) s₀ z := fun z hz ↦
    ((e.differentiableAt hz.2).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have he_inj : InjOn e s₀ := e.bijOn.injOn.mono inter_subset_right
  have himg_sub : e '' s₀ ⊆ e.target := fun w hw ↦ by
    rcases hw with ⟨z, hz, rfl⟩
    exact e.map_source hz.2
  have himg_meas : MeasurableSet (e '' s₀) :=
    measurable_image_of_fderivWithin hs₀ he_fderiv he_inj
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    withDensity_apply _ hs₀, withDensity_apply _ hs₀]
  have hlhs : (∫⁻ z in s₀, ENNReal.ofReal ((2 : ℝ) ^ n *
        complexHessianOp n (fun w ↦ v (e w)) z) ∂volume) =
      ∫⁻ w in e '' s₀, ENNReal.ofReal ((2 : ℝ) ^ n * complexHessianOp n v w) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs₀ he_fderiv he_inj]
    refine setLIntegral_congr_fun hs₀ fun z hz ↦ ?_
    have he_at : ContDiffAt ℂ 2 e z := he.contDiffAt (e.open_source.mem_nhds hz.2)
    have hv_at : ContDiffAt ℝ 2 v (e z) :=
      hv_c2.contDiffAt (e.open_target.mem_nhds (e.map_source hz.2))
    rw [abs_det_fderiv_real_eq_normSq (e.differentiableAt hz.2),
      ← ENNReal.ofReal_mul (Complex.normSq_nonneg _),
      complexHessianOp_comp_contDiffAt hv_at he_at]
    ring_nf
  have hrhs : (∫⁻ z in s₀, ENNReal.ofReal (Complex.normSq (fderiv ℂ e z).det *
        g (e z) (v (e z))) ∂volume) =
      ∫⁻ w in e '' s₀, ENNReal.ofReal (g w (v w)) ∂volume := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs₀ he_fderiv he_inj]
    refine setLIntegral_congr_fun hs₀ fun z hz ↦ ?_
    rw [abs_det_fderiv_real_eq_normSq (e.differentiableAt hz.2),
      ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
  rw [hlhs, hrhs]
  have hstep := Measure.le_iff.mp hmeas (e '' s₀) himg_meas
  rwa [Measure.restrict_apply himg_meas, Measure.restrict_apply himg_meas,
    inter_eq_left.mpr himg_sub, withDensity_apply _ himg_meas,
    withDensity_apply _ himg_meas] at hstep

/-- **Pullback invariance of `IsPluripotentialMASol`** under `C²` partial biholomorphisms for `C²`
plurisubharmonic functions. -/
theorem isPluripotentialMASol_comp_partialBiholomorphism_of_contDiffOn
    (e : PartialBiholomorphism (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)))
    (he : ContDiffOn ℂ 2 e e.source) {g : EuclideanSpace ℂ (Fin n) → ℝ → ℝ}
    {v : EuclideanSpace ℂ (Fin n) → ℝ} (hv_c2 : ContDiffOn ℝ 2 v e.target)
    (hv_sol : IsPluripotentialMASol e.target g v) :
    IsPluripotentialMASol e.source
      (fun z r ↦ Complex.normSq (fderiv ℂ e z).det * g (e z) r) (fun z ↦ v (e z)) := by
  rw [isPluripotentialMASol_iff_sub_and_super] at hv_sol ⊢
  exact ⟨isPluripotentialMASub_comp_partialBiholomorphism_of_contDiffOn e he hv_c2 hv_sol.1,
    isPluripotentialMASuper_comp_partialBiholomorphism_of_contDiffOn e he hv_c2 hv_sol.2⟩

end JacobianAndMA

end Complex
