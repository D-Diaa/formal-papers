/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockComplexIBP
public import PaperLib.Probability.RandomMatrixUniversality.BlockExtStieltjes
public import PaperLib.Probability.RandomMatrixUniversality.BlockResMoment
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRigidity
public import PaperLib.Probability.RandomMatrixUniversality.OUMomentBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Localized Stieltjes Transform and Complex Loop Identity for Block Resolvents

Constructs the `C¹` localized block Stieltjes transform and establishes the exact localized
complex loop identity and pointwise remainder bounds used for block resolvent moment estimates:
1. `locBump`, `locM`, `locX`: `C¹` localized Stieltjes transform around `E_z` at scale
   `δ = (1 / 16) * N ^ (-(3 / 4 : ℝ))` and pointwise upper bound `imResBlk_le_locX`.
2. `invDiff`, `locPhi`, `locB0`, `locMTail`, `locB`: smooth commutator helpers, effective linear
   coefficient, imaginary-part lower bound `norm_locB_add_locM_ge`, and coordinate derivatives
   `hasDerivAt_locM_update`, `hasDerivAt_locB_update`.
3. `locMExt`, `locCRem`, `neg_two_div_sq_mul_blockDiv0Complex_eq`, `norm_locCRem_le`: exterior
   Stieltjes transform, exact localized complex loop identity for `blockDiv0Complex`, and
   pointwise norm bound on the remainder `locCRem`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. Smooth local bump and localized Stieltjes transform -/

/-- `C¹` smooth bump supported in `(E_z - 2δ, E_z + 2δ)` and equal to `1` on
`[E_z - δ, E_z + δ]`. -/
@[expose] def locBump (E_z δ t : ℝ) : ℝ :=
  smoothStepOneTwo ((t - E_z) / δ + 3) * smoothStepOneTwo ((E_z - t) / δ + 3)

/-- Derivative of `locBump E_z δ` with respect to `t`. -/
@[expose] def locBumpDeriv (E_z δ t : ℝ) : ℝ :=
  (1 / δ) * smoothStepOneTwoDeriv ((t - E_z) / δ + 3) * smoothStepOneTwo ((E_z - t) / δ + 3) -
    smoothStepOneTwo ((t - E_z) / δ + 3) * (1 / δ) * smoothStepOneTwoDeriv ((E_z - t) / δ + 3)

theorem locBump_nonneg (E_z δ t : ℝ) : 0 ≤ locBump E_z δ t :=
  mul_nonneg (smoothStepOneTwo_nonneg _) (smoothStepOneTwo_nonneg _)

theorem locBump_le_one (E_z δ t : ℝ) : locBump E_z δ t ≤ 1 := by
  calc locBump E_z δ t ≤ 1 * 1 :=
      mul_le_mul (smoothStepOneTwo_le_one _) (smoothStepOneTwo_le_one _)
        (smoothStepOneTwo_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem locBump_eq_one_of_abs_le {E_z δ t : ℝ} (hδ : 0 < δ) (ht : |t - E_z| ≤ δ) :
    locBump E_z δ t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have ha : 2 ≤ (t - E_z) / δ + 3 := by
    have : -1 ≤ (t - E_z) / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  have hb : 2 ≤ (E_z - t) / δ + 3 := by
    have : -1 ≤ (E_z - t) / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  dsimp only [locBump]
  rw [smoothStepOneTwo_eq_one_of_two_le ha, smoothStepOneTwo_eq_one_of_two_le hb, mul_one]

theorem locBump_eq_zero_of_le_abs {E_z δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ |t - E_z|) :
    locBump E_z δ t = 0 := by
  dsimp only [locBump]
  rcases le_abs.mp ht with h | h
  · have hb : (E_z - t) / δ + 3 ≤ 1 := by
      have : (E_z - t) / δ ≤ -2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    rw [smoothStepOneTwo_eq_zero_of_le_one hb, mul_zero]
  · have ha : (t - E_z) / δ + 3 ≤ 1 := by
      have : (t - E_z) / δ ≤ -2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    rw [smoothStepOneTwo_eq_zero_of_le_one ha, zero_mul]

theorem hasDerivAt_locBump {E_z δ : ℝ} (_hδ : δ ≠ 0) (t : ℝ) :
    HasDerivAt (locBump E_z δ) (locBumpDeriv E_z δ t) t := by
  have hL_arg : HasDerivAt (fun s : ℝ ↦ (s - E_z) / δ + 3) (1 / δ) t := by
    have h1 := ((hasDerivAt_id' t).sub_const E_z).div_const δ
    simpa [one_div] using h1.add_const 3
  have hR_arg : HasDerivAt (fun s : ℝ ↦ (E_z - s) / δ + 3) (-(1 / δ)) t := by
    have h1 := ((hasDerivAt_const t E_z).fun_sub (hasDerivAt_id' t)).div_const δ
    simpa [one_div, neg_div] using h1.add_const 3
  have hL := (hasDerivAt_smoothStepOneTwo ((t - E_z) / δ + 3)).comp t hL_arg
  have hR := (hasDerivAt_smoothStepOneTwo ((E_z - t) / δ + 3)).comp t hR_arg
  exact (hL.mul hR).congr_deriv
    (by simp only [locBumpDeriv, Function.comp_apply]; ring)

theorem continuous_locBump {E_z δ : ℝ} (hδ : δ ≠ 0) : Continuous (locBump E_z δ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_locBump hδ t).continuousAt

theorem continuous_locBumpDeriv (E_z δ : ℝ) : Continuous (locBumpDeriv E_z δ) := by
  have hstep : Continuous smoothStepOneTwo :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_smoothStepOneTwo x).continuousAt
  have hderiv : Continuous smoothStepOneTwoDeriv := by
    have hc : Continuous (fun y : ℝ ↦
        6 * (max (y - 1) 0 - max (y - 2) 0) *
          (1 - (max (y - 1) 0 - max (y - 2) 0))) := by
      have hclamp : Continuous (fun y : ℝ ↦ max (y - 1) 0 - max (y - 2) 0) :=
        ((continuous_id.sub continuous_const).max continuous_const).sub
          ((continuous_id.sub continuous_const).max continuous_const)
      exact (continuous_const.mul hclamp).mul (continuous_const.sub hclamp)
    have hs : smoothStepOneTwoDeriv = fun y : ℝ ↦
        6 * (max (y - 1) 0 - max (y - 2) 0) *
          (1 - (max (y - 1) 0 - max (y - 2) 0)) := by
      ext y
      rw [smoothStepOneTwoDeriv_def]
      split_ifs with h1 h2
      · rw [max_eq_right (by linarith : y - 1 ≤ 0),
          max_eq_right (by linarith : y - 2 ≤ 0)]
        ring
      · rw [max_eq_left (by linarith : 0 ≤ y - 1),
          max_eq_right (by linarith : y - 2 ≤ 0)]
        ring
      · rw [max_eq_left (by linarith : 0 ≤ y - 1), max_eq_left (by linarith : 0 ≤ y - 2)]
        ring
    rw [hs]; exact hc
  have hL : Continuous (fun t : ℝ ↦ (t - E_z) / δ + 3) :=
    ((continuous_id.sub continuous_const).div_const δ).add continuous_const
  have hR : Continuous (fun t : ℝ ↦ (E_z - t) / δ + 3) :=
    ((continuous_const.sub continuous_id).div_const δ).add continuous_const
  change Continuous fun t ↦
    (1 / δ) * smoothStepOneTwoDeriv ((t - E_z) / δ + 3) * smoothStepOneTwo ((E_z - t) / δ + 3) -
      smoothStepOneTwo ((t - E_z) / δ + 3) * (1 / δ) * smoothStepOneTwoDeriv ((E_z - t) / δ + 3)
  exact (((continuous_const.mul (hderiv.comp hL)).mul (hstep.comp hR)).sub
    (((hstep.comp hL).mul continuous_const).mul (hderiv.comp hR)))

theorem locBumpDeriv_eq_zero_of_abs_le {E_z δ t : ℝ} (hδ : 0 < δ) (ht : |t - E_z| ≤ δ) :
    locBumpDeriv E_z δ t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have ha : 2 ≤ (t - E_z) / δ + 3 := by
    have : -1 ≤ (t - E_z) / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  have hb : 2 ≤ (E_z - t) / δ + 3 := by
    have : -1 ≤ (E_z - t) / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  dsimp only [locBumpDeriv]
  rw [smoothStepOneTwoDeriv_eq_zero_of_two_le ha, smoothStepOneTwoDeriv_eq_zero_of_two_le hb]
  ring

theorem locBumpDeriv_eq_zero_of_le_abs {E_z δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ |t - E_z|) :
    locBumpDeriv E_z δ t = 0 := by
  dsimp only [locBumpDeriv]
  rcases le_abs.mp ht with h | h
  · have hb : (E_z - t) / δ + 3 ≤ 1 := by
      have : (E_z - t) / δ ≤ -2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    rw [smoothStepOneTwo_eq_zero_of_le_one hb, smoothStepOneTwoDeriv_eq_zero_of_le_one hb]
    ring
  · have ha : (t - E_z) / δ + 3 ≤ 1 := by
      have : (t - E_z) / δ ≤ -2 := by rw [div_le_iff₀ hδ]; linarith
      linarith
    rw [smoothStepOneTwo_eq_zero_of_le_one ha, smoothStepOneTwoDeriv_eq_zero_of_le_one ha]
    ring

theorem abs_locBumpDeriv_le {E_z δ t : ℝ} (hδ : 0 < δ) :
    |locBumpDeriv E_z δ t| ≤ 2 / δ := by
  have ha0 := smoothStepOneTwoDeriv_nonneg ((t - E_z) / δ + 3)
  have ha2 := smoothStepOneTwoDeriv_le_two ((t - E_z) / δ + 3)
  have hb0 := smoothStepOneTwoDeriv_nonneg ((E_z - t) / δ + 3)
  have hb2 := smoothStepOneTwoDeriv_le_two ((E_z - t) / δ + 3)
  have hsa0 := smoothStepOneTwo_nonneg ((t - E_z) / δ + 3)
  have hsa1 := smoothStepOneTwo_le_one ((t - E_z) / δ + 3)
  have hsb0 := smoothStepOneTwo_nonneg ((E_z - t) / δ + 3)
  have hsb1 := smoothStepOneTwo_le_one ((E_z - t) / δ + 3)
  have hL_nn : 0 ≤ (1 / δ) * smoothStepOneTwoDeriv ((t - E_z) / δ + 3) *
      smoothStepOneTwo ((E_z - t) / δ + 3) := by positivity
  have hL_le : (1 / δ) * smoothStepOneTwoDeriv ((t - E_z) / δ + 3) *
      smoothStepOneTwo ((E_z - t) / δ + 3) ≤ 2 / δ := by
    calc (1 / δ) * smoothStepOneTwoDeriv ((t - E_z) / δ + 3) *
          smoothStepOneTwo ((E_z - t) / δ + 3)
        ≤ (1 / δ) * 2 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by positivity))
            hsb1 hsb0 (by positivity)
      _ = 2 / δ := by ring
  have hR_nn : 0 ≤ smoothStepOneTwo ((t - E_z) / δ + 3) * (1 / δ) *
      smoothStepOneTwoDeriv ((E_z - t) / δ + 3) := by positivity
  have hR_le : smoothStepOneTwo ((t - E_z) / δ + 3) * (1 / δ) *
      smoothStepOneTwoDeriv ((E_z - t) / δ + 3) ≤ 2 / δ := by
    calc smoothStepOneTwo ((t - E_z) / δ + 3) * (1 / δ) *
          smoothStepOneTwoDeriv ((E_z - t) / δ + 3)
        ≤ 1 * (1 / δ) * 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hsa1 (by positivity))
            hb2 hb0 (by positivity)
      _ = 2 / δ := by ring
  dsimp only [locBumpDeriv]
  rw [abs_le]
  constructor <;> linarith

/-- Localized block Stieltjes transform at spectral parameter `z`. -/
@[expose] def locM (N K : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin K → ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z)

/-- Imaginary part of `locM`, non-negative for `0 < z.im`. -/
@[expose] def locX (N K : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin K → ℝ) : ℝ :=
  (locM N K E_z δ z u).im

theorem im_inv_ofReal_sub_complex {t : ℝ} {z : ℂ} :
    (1 / ((t : ℂ) - z)).im = z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
  have hc : ((t : ℂ) - z) * star ((t : ℂ) - z) =
      (((t - z.re) ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [sq]
    · rw [Complex.ofReal_im]; simp [Complex.mul_im]; ring
  by_cases h0 : (t : ℂ) - z = 0
  · have him : z.im = 0 := by
      have := congrArg Complex.im h0; simp at this; linarith
    simp [h0, him]
  · have hmul : 1 / ((t : ℂ) - z) =
        star ((t : ℂ) - z) / (((t - z.re) ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
      rw [eq_div_iff (by
        intro hd
        have := congrArg Complex.re hd
        simp only [Complex.ofReal_re, Complex.zero_re] at this
        have hre : t - z.re = 0 ∧ z.im = 0 := by
          constructor <;> nlinarith
        exact h0 (Complex.ext (by simp [hre.1]) (by simp [hre.2])))]
      rw [one_div, inv_mul_eq_div, div_eq_iff h0, ← hc]
      ring
    rw [hmul, div_ofReal_im]
    simp

theorem locX_eq_sum (N K : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin K → ℝ) :
    locX N K E_z δ z u =
      (N : ℝ)⁻¹ * ∑ j : Fin K, locBump E_z δ (u j) *
        (z.im / ((u j - z.re) ^ 2 + z.im ^ 2)) := by
  dsimp only [locX, locM]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [div_eq_mul_one_div, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, im_inv_ofReal_sub_complex]

theorem locX_nonneg {N K : ℕ} {E_z δ : ℝ} {z : ℂ} (hz : 0 ≤ z.im) (u : Fin K → ℝ) :
    0 ≤ locX N K E_z δ z u := by
  rw [locX_eq_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (locBump_nonneg _ _ _) (div_nonneg hz (by positivity))

theorem norm_locM_le {N K : ℕ} (hN : 1 ≤ N) {E_z δ : ℝ} {z : ℂ} (hz : 0 < z.im)
    (u : Fin K → ℝ) : ‖locM N K E_z δ z u‖ ≤ (K : ℝ) / ((N : ℝ) * z.im) := by
  dsimp only [locM]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ j : Fin K,
      ‖(locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖ ≤ 1 / z.im := fun j ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _)]
    have hden : z.im ≤ ‖(u j : ℂ) - z‖ := by
      have him : |((u j : ℂ) - z).im| = z.im := by
        simp [abs_of_nonneg hz.le]
      rw [← him]
      exact Complex.abs_im_le_norm _
    exact div_le_div₀ zero_le_one (locBump_le_one _ _ _) hz hden
  calc (N : ℝ)⁻¹ * ‖∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖
      ≤ (N : ℝ)⁻¹ * ∑ j : Fin K, ‖(locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin K, (1 / z.im) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
    _ = (K : ℝ) / ((N : ℝ) * z.im) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

theorem imResBlk_le_locX {ρ₀ η x_val E' : ℝ} {N K : ℕ}
    (hN : 1 ≤ N) (hρ : 0 < ρ₀) (hη : 0 < η) (hK : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (u : Fin K → ℝ) :
    let η₁ : ℝ := max η (10 * ρ₀)
    let η₀ : ℝ := η₁ / ((N : ℝ) * ρ₀)
    let E_z : ℝ := E' + x_val / ((N : ℝ) * ρ₀)
    let z : ℂ := (E_z : ℂ) + Complex.I * (η₀ : ℂ)
    let δ : ℝ := (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
    imResBlk ρ₀ N K x_val η E' u ≤
      (η₁ / η) * (locX N K E_z δ z u + 256 * η₁ / ρ₀) := by
  intro η₁ η₀ E_z z δ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hη₁_ge : η ≤ η₁ := le_max_left _ _
  have hη₁_pos : 0 < η₁ := lt_of_lt_of_le hη hη₁_ge
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hz_re : z.re = E_z := by simp [z]
  have hz_im : z.im = η₀ := by simp [z]
  have hlorentz : ∀ t : ℝ, lorentzTerm ρ₀ N x_val η E' t ≤
      (η₁ / η) * ((N : ℝ)⁻¹ * (z.im / ((t - z.re) ^ 2 + z.im ^ 2))) := fun t ↦ by
    rw [lorentzTerm_def, hz_re, hz_im]
    set A : ℝ := x_val - (N : ℝ) * ρ₀ * (t - E')
    have hA_eq : (N : ℝ) * ρ₀ * (t - E_z) = -A := by
      dsimp only [A, E_z]; field_simp [hN_pos.ne', hρ.ne']; ring
    have hη₀_eq : (N : ℝ) * ρ₀ * η₀ = η₁ := by
      dsimp only [η₀]; field_simp [hN_pos.ne', hρ.ne']
    have hden_eq : ((N : ℝ) * ρ₀) ^ 2 * ((t - E_z) ^ 2 + η₀ ^ 2) = A ^ 2 + η₁ ^ 2 := by
      calc ((N : ℝ) * ρ₀) ^ 2 * ((t - E_z) ^ 2 + η₀ ^ 2)
          = ((N : ℝ) * ρ₀ * (t - E_z)) ^ 2 + ((N : ℝ) * ρ₀ * η₀) ^ 2 := by ring
        _ = (-A) ^ 2 + η₁ ^ 2 := by rw [hA_eq, hη₀_eq]
        _ = A ^ 2 + η₁ ^ 2 := by ring
    have hrhs : (η₁ / η) * ((N : ℝ)⁻¹ * (η₀ / ((t - E_z) ^ 2 + η₀ ^ 2))) =
        (η₁ / η) * (ρ₀ * η₁ / (A ^ 2 + η₁ ^ 2)) := by
      congr 1
      rw [← hden_eq, show η₀ = η₁ / ((N : ℝ) * ρ₀) from rfl]
      field_simp [hN_pos.ne', hρ.ne']
    rw [hrhs]
    have hcmp : η / (A ^ 2 + η ^ 2) ≤ (η₁ / η) * (η₁ / (A ^ 2 + η₁ ^ 2)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hη_sq : η ^ 2 ≤ η₁ ^ 2 := sq_le_sq' (by linarith) hη₁_ge
      nlinarith [sq_nonneg A, hη_sq]
    calc ρ₀ * η / (A ^ 2 + η ^ 2)
        = ρ₀ * (η / (A ^ 2 + η ^ 2)) := by ring
      _ ≤ ρ₀ * ((η₁ / η) * (η₁ / (A ^ 2 + η₁ ^ 2))) :=
          mul_le_mul_of_nonneg_left hcmp hρ.le
      _ = (η₁ / η) * (ρ₀ * η₁ / (A ^ 2 + η₁ ^ 2)) := by ring
  have hsum_blk : imResBlk ρ₀ N K x_val η E' u ≤
      (η₁ / η) * ∑ j : Fin K, (N : ℝ)⁻¹ * (z.im / ((u j - z.re) ^ 2 + z.im ^ 2)) := by
    rw [imResBlk_def, Finset.mul_sum]
    calc ∑ j ∈ blkInSet K, lorentzTerm ρ₀ N x_val η E' (u j)
        ≤ ∑ j : Fin K, lorentzTerm ρ₀ N x_val η E' (u j) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦
            lorentzTerm_nonneg hρ.le hη.le N x_val E' (u j)
      _ ≤ ∑ j : Fin K,
            (η₁ / η) * ((N : ℝ)⁻¹ * (z.im / ((u j - z.re) ^ 2 + z.im ^ 2))) :=
          Finset.sum_le_sum fun j _ ↦ hlorentz (u j)
  have hsplit : ∑ j : Fin K, (N : ℝ)⁻¹ * (z.im / ((u j - z.re) ^ 2 + z.im ^ 2)) ≤
      locX N K E_z δ z u + 256 * η₁ / ρ₀ := by
    have hpt : ∀ j : Fin K, (N : ℝ)⁻¹ * (z.im / ((u j - z.re) ^ 2 + z.im ^ 2)) ≤
        (N : ℝ)⁻¹ * (locBump E_z δ (u j) * (z.im / ((u j - z.re) ^ 2 + z.im ^ 2))) +
          (N : ℝ)⁻¹ * (η₀ / δ ^ 2) := fun j ↦ by
      by_cases hj : |u j - E_z| ≤ δ
      · rw [locBump_eq_one_of_abs_le hδ_pos hj, one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · push Not at hj
        have h1 : (N : ℝ)⁻¹ * (z.im / ((u j - z.re) ^ 2 + z.im ^ 2)) ≤
            (N : ℝ)⁻¹ * (η₀ / δ ^ 2) := by
          rw [hz_re, hz_im]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine div_le_div_of_nonneg_left hη₀_pos.le (sq_pos_of_pos hδ_pos) ?_
          have hsq : δ ^ 2 ≤ (u j - E_z) ^ 2 := by
            nlinarith [sq_abs (u j - E_z), hδ_pos]
          linarith [sq_nonneg η₀]
        have hloc_nn : 0 ≤ (N : ℝ)⁻¹ * (locBump E_z δ (u j) *
            (z.im / ((u j - z.re) ^ 2 + z.im ^ 2))) := by
          refine mul_nonneg (by positivity) (mul_nonneg (locBump_nonneg _ _ _) ?_)
          exact div_nonneg (hz_im.symm ▸ hη₀_pos.le) (by positivity)
        linarith [h1, hloc_nn]
    have htail : (K : ℝ) * ((N : ℝ)⁻¹ * (η₀ / δ ^ 2)) ≤ 256 * η₁ / ρ₀ := by
      have hNpow : (N : ℝ) ^ (1 / 4 : ℝ) *
          ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2)⁻¹) =
          (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 4 : ℝ))) 2,
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le, ← Real.rpow_neg_one,
          ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        congr 1; norm_num
      have hN14_le : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
      have heq_rhs : (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ)⁻¹ * (η₀ / δ ^ 2)) =
          (256 * η₁ / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        dsimp only [η₀, δ]
        calc (N : ℝ) ^ (1 / 4 : ℝ) *
              ((N : ℝ)⁻¹ * (η₁ / ((N : ℝ) * ρ₀) /
                ((1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2))
            = (256 * η₁ / ρ₀) *
                ((N : ℝ) ^ (1 / 4 : ℝ) *
                  ((N : ℝ)⁻¹ * (N : ℝ)⁻¹ *
                    (((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2)⁻¹)) := by ring
          _ = (256 * η₁ / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hNpow]
      calc (K : ℝ) * ((N : ℝ)⁻¹ * (η₀ / δ ^ 2))
          ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ)⁻¹ * (η₀ / δ ^ 2)) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
        _ = (256 * η₁ / ρ₀) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := heq_rhs
        _ ≤ (256 * η₁ / ρ₀) * 1 := mul_le_mul_of_nonneg_left hN14_le (by positivity)
        _ = 256 * η₁ / ρ₀ := mul_one _
    calc ∑ j : Fin K, (N : ℝ)⁻¹ * (z.im / ((u j - z.re) ^ 2 + z.im ^ 2))
        ≤ ∑ j : Fin K, ((N : ℝ)⁻¹ * (locBump E_z δ (u j) *
            (z.im / ((u j - z.re) ^ 2 + z.im ^ 2))) +
            (N : ℝ)⁻¹ * (η₀ / δ ^ 2)) := Finset.sum_le_sum fun j _ ↦ hpt j
      _ = locX N K E_z δ z u + (K : ℝ) * ((N : ℝ)⁻¹ * (η₀ / δ ^ 2)) := by
          rw [Finset.sum_add_distrib, locX_eq_sum, Finset.mul_sum, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
      _ ≤ locX N K E_z δ z u + 256 * η₁ / ρ₀ := add_le_add le_rfl htail
  exact hsum_blk.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))

/-! ### 2. Smooth commutator helper `invDiff`, `B_loc`, and coordinate derivatives -/

/-- `C¹` smooth function `t ↦ (1 - locBump E_z δ t) / (E_z - t)` extended by `0` on
`[E_z - δ, E_z + δ]`. -/
@[expose] def invDiff (E_z δ t : ℝ) : ℝ :=
  if |t - E_z| ≤ δ then 0 else (1 - locBump E_z δ t) / (E_z - t)

/-- Derivative of `invDiff E_z δ` with respect to `t`. -/
@[expose] def invDiffDeriv (E_z δ t : ℝ) : ℝ :=
  if |t - E_z| ≤ δ then 0
  else (-locBumpDeriv E_z δ t * (E_z - t) + (1 - locBump E_z δ t)) / (E_z - t) ^ 2

theorem abs_invDiff_le {E_z δ t : ℝ} (hδ : 0 < δ) :
    |invDiff E_z δ t| ≤ 1 / δ := by
  dsimp only [invDiff]
  split_ifs with h
  · rw [abs_zero]; positivity
  · have ht : δ < |t - E_z| := lt_of_not_ge h
    have h1 : |1 - locBump E_z δ t| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [locBump_le_one E_z δ t], by linarith [locBump_nonneg E_z δ t]⟩
    have h2 : δ ≤ |E_z - t| := by rw [abs_sub_comm]; exact ht.le
    rw [abs_div]
    exact div_le_div₀ zero_le_one h1 hδ h2

theorem abs_invDiffDeriv_le {E_z δ t : ℝ} (hδ : 0 < δ) :
    |invDiffDeriv E_z δ t| ≤ 3 / δ ^ 2 := by
  dsimp only [invDiffDeriv]
  split_ifs with h
  · rw [abs_zero]; positivity
  · have ht : δ < |t - E_z| := lt_of_not_ge h
    have h2 : δ ≤ |E_z - t| := by rw [abs_sub_comm]; exact ht.le
    have hnum : |-locBumpDeriv E_z δ t * (E_z - t) + (1 - locBump E_z δ t)| ≤
        (2 / δ) * |E_z - t| + 1 := by
      calc |-locBumpDeriv E_z δ t * (E_z - t) + (1 - locBump E_z δ t)|
          ≤ |-locBumpDeriv E_z δ t * (E_z - t)| + |1 - locBump E_z δ t| := abs_add_le _ _
        _ = |locBumpDeriv E_z δ t| * |E_z - t| + |1 - locBump E_z δ t| := by
            rw [abs_mul, abs_neg]
        _ ≤ (2 / δ) * |E_z - t| + 1 := add_le_add
            (mul_le_mul_of_nonneg_right (abs_locBumpDeriv_le hδ) (abs_nonneg _))
            (abs_le.mpr ⟨by linarith [locBump_le_one E_z δ t],
              by linarith [locBump_nonneg E_z δ t]⟩)
    rw [abs_div, abs_pow, sq_abs]
    calc |-locBumpDeriv E_z δ t * (E_z - t) + (1 - locBump E_z δ t)| / (E_z - t) ^ 2
        ≤ ((2 / δ) * |E_z - t| + 1) / |E_z - t| ^ 2 := by
          rw [sq_abs]; exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (2 / δ) / |E_z - t| + 1 / |E_z - t| ^ 2 := by
          have hne : |E_z - t| ≠ 0 := (lt_of_lt_of_le hδ h2).ne'
          field_simp [hne]
      _ ≤ (2 / δ) / δ + 1 / δ ^ 2 := add_le_add
          (div_le_div_of_nonneg_left (by positivity) hδ h2)
          (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hδ) (by nlinarith [h2, hδ]))
      _ = 3 / δ ^ 2 := by ring

theorem hasDerivAt_invDiff {E_z δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (invDiff E_z δ) (invDiffDeriv E_z δ t) t := by
  rcases lt_trichotomy |t - E_z| δ with hlt | heq | hgt
  · have hmem : {s : ℝ | |s - E_z| < δ} ∈ 𝓝 t :=
      (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds hlt
    have hev : invDiff E_z δ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      simp only [invDiff, hs.le, ↓reduceIte]
    rw [show invDiffDeriv E_z δ t = 0 by simp only [invDiffDeriv, hlt.le, ↓reduceIte]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show invDiffDeriv E_z δ t = 0 by simp only [invDiffDeriv, heq.le, ↓reduceIte],
      hasDerivAt_iff_tendsto_slope]
    have hbump : Tendsto (slope (locBump E_z δ) t) (𝓝[≠] t) (𝓝 0) := by
      rw [← hasDerivAt_iff_tendsto_slope, ← locBumpDeriv_eq_zero_of_abs_le hδ heq.le]
      exact hasDerivAt_locBump hδ.ne' t
    have hnorm :
        Tendsto (fun s ↦ (1 / δ) * ‖slope (locBump E_z δ) t s‖) (𝓝[≠] t) (𝓝 0) := by
      simpa using (hbump.norm.const_mul (1 / δ))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hnorm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun s ↦ ?_))
    rw [slope_def_module, slope_def_module, Real.norm_eq_abs, Real.norm_eq_abs,
      show invDiff E_z δ t = 0 by simp only [invDiff, heq.le, ↓reduceIte], sub_zero,
      locBump_eq_one_of_abs_le hδ heq.le]
    dsimp only [invDiff]
    split_ifs with hs
    · simp only [smul_zero, abs_zero]; positivity
    · have hds : δ < |E_z - s| := by rw [abs_sub_comm]; exact lt_of_not_ge hs
      have hne : E_z - s ≠ 0 := abs_pos.mp (lt_trans hδ hds)
      rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_mul,
        show (1 - locBump E_z δ s) / (E_z - s) = -(E_z - s)⁻¹ * (locBump E_z δ s - 1) by
          field_simp [hne]; ring,
        abs_mul, abs_neg, abs_inv]
      calc |s - t|⁻¹ * (|(E_z - s)⁻¹| * |locBump E_z δ s - 1|)
          = |E_z - s|⁻¹ * (|s - t|⁻¹ * |locBump E_z δ s - 1|) := by rw [abs_inv]; ring
        _ ≤ (1 / δ) * (|s - t|⁻¹ * |locBump E_z δ s - 1|) := by
            rw [one_div]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hds.le) (by positivity)
  · have hmem : {s : ℝ | δ < |s - E_z|} ∈ 𝓝 t :=
      (isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)).mem_nhds hgt
    have hev : invDiff E_z δ =ᶠ[𝓝 t] fun s ↦ (1 - locBump E_z δ s) / (E_z - s) := by
      filter_upwards [hmem] with s hs
      simp only [invDiff, not_le.mpr hs, ↓reduceIte]
    have hnum : HasDerivAt (fun s ↦ 1 - locBump E_z δ s) (-locBumpDeriv E_z δ t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_locBump hδ.ne' t)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s ↦ E_z - s) (-1) t :=
      ((hasDerivAt_const t E_z).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hne : E_z - t ≠ 0 := by
      have : δ < |E_z - t| := by rw [abs_sub_comm]; exact hgt
      exact abs_pos.mp (lt_trans hδ this)
    have hdiv := hnum.div hden hne
    have hderiv_eq : invDiffDeriv E_z δ t =
        (-locBumpDeriv E_z δ t * (E_z - t) - (1 - locBump E_z δ t) * (-1)) / (E_z - t) ^ 2 := by
      simp only [invDiffDeriv, not_le.mpr hgt, ↓reduceIte]; ring
    rw [hderiv_eq]
    exact hdiv.congr_of_eventuallyEq hev

theorem continuous_invDiffDeriv {E_z δ : ℝ} (hδ : 0 < δ) :
    Continuous (invDiffDeriv E_z δ) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_or_ge |t - E_z| δ with hlt | hge
  · have hmem : {s : ℝ | |s - E_z| < δ} ∈ 𝓝 t :=
      (isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const).mem_nhds hlt
    have hev : invDiffDeriv E_z δ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      simp only [invDiffDeriv, hs.le, ↓reduceIte]
    exact (continuous_const.continuousAt).congr_of_eventuallyEq hev
  · have hgt : δ / 2 < |t - E_z| := lt_of_lt_of_le (by linarith) hge
    have hmem : {s : ℝ | δ / 2 < |s - E_z|} ∈ 𝓝 t :=
      (isOpen_lt continuous_const ((continuous_id.sub continuous_const).abs)).mem_nhds hgt
    have hev : invDiffDeriv E_z δ =ᶠ[𝓝 t]
        fun s ↦ (-locBumpDeriv E_z δ s * (E_z - s) + (1 - locBump E_z δ s)) /
          (E_z - s) ^ 2 := by
      filter_upwards [hmem] with s hs
      dsimp only [invDiffDeriv]
      split_ifs with hle
      · rw [locBump_eq_one_of_abs_le hδ hle, locBumpDeriv_eq_zero_of_abs_le hδ hle]; ring
      · rfl
    have hcont : ContinuousAt (fun s : ℝ ↦
        (-locBumpDeriv E_z δ s * (E_z - s) + (1 - locBump E_z δ s)) / (E_z - s) ^ 2) t := by
      have hne : (E_z - t) ^ 2 ≠ 0 := by
        have : δ / 2 < |E_z - t| := by rw [abs_sub_comm]; exact hgt
        exact pow_ne_zero 2 (abs_pos.mp (lt_trans (by positivity) this))
      refine ContinuousAt.div ?_ ?_ hne
      · exact (((continuous_locBumpDeriv E_z δ).neg.mul (continuous_const.sub continuous_id)).add
          (continuous_const.sub (continuous_locBump hδ.ne'))).continuousAt
      · exact ((continuous_const.sub continuous_id).pow 2).continuousAt
    exact hcont.congr_of_eventuallyEq hev

/-- Complex test function `φ(t) = χ(t) / (t - z)` used in `BlockComplexIBP`. -/
@[expose] def locPhi (E_z δ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (locBump E_z δ t : ℂ) / ((t : ℂ) - z)

/-- Complex derivative `φ'(t)` of `locPhi E_z δ z`. -/
@[expose] def locPhiDeriv (E_z δ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (locBumpDeriv E_z δ t : ℂ) / ((t : ℂ) - z) -
    (locBump E_z δ t : ℂ) / ((t : ℂ) - z) ^ 2

theorem hasDerivAt_locPhi {E_z δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) (t : ℝ) :
    HasDerivAt (locPhi E_z δ z) (locPhiDeriv E_z δ z t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (locBump E_z δ s : ℂ))
      (locBumpDeriv E_z δ t : ℂ) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_locBump hδ.ne' t)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - z) (1 : ℂ) t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_id' t)).sub_const z).congr_deriv (by simp)
  have hne : (t : ℂ) - z ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have hdiv := h1.div h2 hne
  refine hdiv.congr_deriv ?_
  dsimp only [locPhiDeriv]
  rw [mul_one, sub_div]
  congr 1
  rw [sq, mul_div_mul_right _ _ hne]

theorem continuous_locPhi {E_z δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (locPhi E_z δ z) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_locPhi hδ hz t).continuousAt

theorem continuous_locPhiDeriv {E_z δ : ℝ} (_hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (locPhiDeriv E_z δ z) := by
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have hsub : Continuous (fun t : ℝ ↦ (t : ℂ) - z) :=
    Complex.continuous_ofReal.sub continuous_const
  change Continuous (fun t : ℝ ↦
    (locBumpDeriv E_z δ t : ℂ) / ((t : ℂ) - z) -
      (locBump E_z δ t : ℂ) / ((t : ℂ) - z) ^ 2)
  exact ((Complex.continuous_ofReal.comp (continuous_locBumpDeriv E_z δ)).div hsub hne).sub
    ((Complex.continuous_ofReal.comp (continuous_locBump _hδ.ne')).div (hsub.pow 2)
      fun t ↦ pow_ne_zero 2 (hne t))

/-- Real commutator shift `b₀(u) = (2N)⁻¹ ∑_i invDiff E_z δ (u i)`. -/
@[expose] def locB0 (N K : ℕ) (E_z δ : ℝ) (u : Fin K → ℝ) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i : Fin K, invDiff E_z δ (u i)

/-- Exterior-tail part of `m` outside `locBump`: `(1/N) ∑_j (1 - χ(u_j)) / (u_j - z)`. -/
@[expose] def locMTail (N K : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin K → ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j : Fin K, ((1 - locBump E_z δ (u j) : ℝ) : ℂ) / ((u j : ℂ) - z)

/-- Effective linear coefficient `B_loc(u) = z - 2 b₀(u) + locMTail(u) - 2 m_ext`. -/
@[expose] def locB (N K : ℕ) (E_z δ : ℝ) (z m_ext : ℂ) (u : Fin K → ℝ) : ℂ :=
  z - ((2 * locB0 N K E_z δ u : ℝ) : ℂ) + locMTail N K E_z δ z u - 2 * m_ext

theorem im_locB_add_locM_ge {N K : ℕ} (hN : 1 ≤ N) {E_z δ : ℝ} {z m_ext : ℂ}
    (hz : 0 < z.im) (hm_ext : m_ext.im ≤ 0) (u : Fin K → ℝ) :
    locX N K E_z δ z u + z.im ≤ (locB N K E_z δ z m_ext u + locM N K E_z δ z u).im := by
  have htail_im : 0 ≤ (locMTail N K E_z δ z u).im := by
    dsimp only [locMTail]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    rw [div_eq_mul_one_div, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, im_inv_ofReal_sub_complex]
    exact mul_nonneg (sub_nonneg.mpr (locBump_le_one _ _ _)) (div_nonneg hz.le (by positivity))
  have hre : (locB N K E_z δ z m_ext u + locM N K E_z δ z u).im =
      z.im + (locMTail N K E_z δ z u).im + (-2 * m_ext.im) + locX N K E_z δ z u := by
    dsimp only [locB, locX]
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre]
  linarith [htail_im, hm_ext]

theorem norm_locB_add_locM_ge {N K : ℕ} (hN : 1 ≤ N) {E_z δ : ℝ} {z m_ext : ℂ}
    (hz : 0 < z.im) (hm_ext : m_ext.im ≤ 0) (u : Fin K → ℝ) :
    locX N K E_z δ z u + z.im ≤ ‖locB N K E_z δ z m_ext u + locM N K E_z δ z u‖ := by
  have him := im_locB_add_locM_ge (N := N) (K := K) (E_z := E_z) (δ := δ) hN hz hm_ext u
  have hnn : 0 ≤ locX N K E_z δ z u + z.im := add_nonneg (locX_nonneg hz.le u) hz.le
  calc locX N K E_z δ z u + z.im
      ≤ |(locB N K E_z δ z m_ext u + locM N K E_z δ z u).im| :=
        him.trans (le_abs_self _)
    _ ≤ ‖locB N K E_z δ z m_ext u + locM N K E_z δ z u‖ := Complex.abs_im_le_norm _

theorem hasDerivAt_locM_update {N K : ℕ} {E_z δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im)
    (u : Fin K → ℝ) (k : Fin K) :
    HasDerivAt (fun s : ℝ ↦ locM N K E_z δ z (Function.update u k s))
      ((N : ℂ)⁻¹ * locPhiDeriv E_z δ z (u k)) (u k) := by
  have heq : (fun s : ℝ ↦ locM N K E_z δ z (Function.update u k s)) =
      fun s ↦ (N : ℂ)⁻¹ * (locPhi E_z δ z s +
        ∑ j ∈ Finset.univ.erase k, locPhi E_z δ z (u j)) := by
    funext s
    dsimp only [locM, locPhi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  exact (((hasDerivAt_locPhi hδ hz (u k)).add_const _).const_mul (N : ℂ)⁻¹).congr_deriv
    (by ring)

theorem hasDerivAt_locB_update {N K : ℕ} {E_z δ : ℝ} (hδ : 0 < δ) {z m_ext : ℂ}
    (hz : 0 < z.im) (u : Fin K → ℝ) (k : Fin K) :
    let dB : ℂ := -(((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) +
      (N : ℂ)⁻¹ * (-locPhiDeriv E_z δ z (u k) - ((1 : ℂ) / ((u k : ℂ) - z) ^ 2))
    HasDerivAt (fun s : ℝ ↦ locB N K E_z δ z m_ext (Function.update u k s)) dB (u k) := by
  intro dB
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * locB0 N K E_z δ (Function.update u k s))
      ((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k)) (u k) := by
    have heq : (fun s : ℝ ↦ 2 * locB0 N K E_z δ (Function.update u k s)) =
        fun s ↦ (N : ℝ)⁻¹ * (invDiff E_z δ s +
          ∑ i ∈ Finset.univ.erase k, invDiff E_z δ (u i)) := by
      funext s
      dsimp only [locB0]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self, ← mul_assoc,
        show (2 : ℝ) * (2 * (N : ℝ))⁻¹ = (N : ℝ)⁻¹ by
          by_cases hN0 : (N : ℝ) = 0
          · simp [hN0]
          · field_simp [hN0]]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [heq]
    exact ((hasDerivAt_invDiff hδ (u k)).add_const _).const_mul (N : ℝ)⁻¹
  have h1C : HasDerivAt
      (fun s : ℝ ↦ ((2 * locB0 N K E_z δ (Function.update u k s) : ℝ) : ℂ))
      (((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) (u k) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (u k) h1).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ locMTail N K E_z δ z (Function.update u k s))
      ((N : ℂ)⁻¹ * (-locPhiDeriv E_z δ z (u k) - ((1 : ℂ) / ((u k : ℂ) - z) ^ 2)))
      (u k) := by
    let ψ : ℝ → ℂ := fun s ↦ ((1 : ℂ) / ((s : ℂ) - z)) - locPhi E_z δ z s
    have hne : (u k : ℂ) - z ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this; linarith
    have hsub_d : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - z) (1 : ℂ) (u k) :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (u k)
        (hasDerivAt_id' (u k))).sub_const z).congr_deriv (by simp)
    have hinv_d : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) / ((s : ℂ) - z))
        (-((1 : ℂ) / ((u k : ℂ) - z) ^ 2)) (u k) := by
      have hd := (hasDerivAt_const (u k) (1 : ℂ)).div hsub_d hne
      refine hd.congr_deriv ?_
      ring
    have hψ_d : HasDerivAt ψ (-((1 : ℂ) / ((u k : ℂ) - z) ^ 2) - locPhiDeriv E_z δ z (u k))
        (u k) := hinv_d.sub (hasDerivAt_locPhi hδ hz (u k))
    have heq : (fun s : ℝ ↦ locMTail N K E_z δ z (Function.update u k s)) =
        fun s ↦ (N : ℂ)⁻¹ * (ψ s + ∑ j ∈ Finset.univ.erase k, ψ (u j)) := by
      funext s
      dsimp only [locMTail, ψ, locPhi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      congr 2
      · push_cast; ring
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        push_cast; ring
    rw [heq]
    exact ((hψ_d.add_const _).const_mul (N : ℂ)⁻¹).congr_deriv (by ring)
  dsimp only [locB, dB]
  exact (((hasDerivAt_const (u k) z).sub h1C).add h2).sub_const (2 * m_ext) |>.congr_deriv
    (by ring)

/-! ### 3. Exterior Stieltjes transform and exact localized complex loop identity -/

/-- Exterior Stieltjes transform `m_ext(z) = (1/N) ∑_r 1 / (z - y_r)` with `Im(m_ext) ≤ 0` for
`0 ≤ z.im`. -/
@[expose] def locMExt {N a K : ℕ} (z : ℂ) (y : BlockExt N a K → ℝ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ r : BlockExt N a K, (1 : ℂ) / (z - (y r : ℂ))

theorem im_locMExt_nonpos {N a K : ℕ} {z : ℂ} (hz : 0 ≤ z.im) (y : BlockExt N a K → ℝ) :
    (locMExt z y).im ≤ 0 := by
  dsimp only [locMExt]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun r _ ↦ ?_)
  rw [show (1 : ℂ) / (z - (y r : ℂ)) = -(1 / ((y r : ℂ) - z)) by
    by_cases h0 : z - (y r : ℂ) = 0
    · simp [show (y r : ℂ) - z = 0 by rw [← neg_sub, h0, neg_zero], h0]
    · have h0' : (y r : ℂ) - z ≠ 0 := fun h ↦ h0 (by rw [← neg_sub, h, neg_zero])
      field_simp [h0, h0']; ring]
  rw [Complex.neg_im, im_inv_ofReal_sub_complex]
  exact neg_nonpos.mpr (div_nonneg hz (by positivity))

theorem norm_locMExt_eq {N a K : ℕ} (z : ℂ) (y : BlockExt N a K → ℝ) :
    ‖locMExt z y‖ =
      ‖(N : ℂ)⁻¹ * ∑ r : BlockExt N a K, (1 : ℂ) / ((y r : ℂ) - z)‖ := by
  have heq : locMExt z y =
      -((N : ℂ)⁻¹ * ∑ r : BlockExt N a K, (1 : ℂ) / ((y r : ℂ) - z)) := by
    dsimp only [locMExt]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg ((N : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    by_cases h0 : z - (y r : ℂ) = 0
    · simp [show (y r : ℂ) - z = 0 by rw [← neg_sub, h0, neg_zero], h0]
    · have h0' : (y r : ℂ) - z ≠ 0 := fun h ↦ h0 (by rw [← neg_sub, h, neg_zero])
      field_simp [h0, h0']; ring
  rw [heq, norm_neg]

/-- Exact remainder `C_rem(u)` in `-(2 / N^2) * blockDiv0Complex = locM^2 + locB * locM + C_rem`. -/
@[expose] def locCRem (N K : ℕ) {a : ℕ} (y : BlockExt N a K → ℝ) (E_z δ : ℝ) (z : ℂ)
    (u : Fin K → ℝ) : ℂ :=
  let T1 : ℂ := (N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ)
  let T2 : ℂ := -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
    (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)
  let T3 : ℂ := ((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
    (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2
  let T4 : ℂ := -((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
    ((∑ i ∈ Finset.univ.erase j,
      ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) / ((u j : ℂ) - (u i : ℂ))) -
      (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
    ((u j : ℂ) - z)
  let T5 : ℂ := (2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
    (locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))
  T1 + T2 + T3 + T4 + T5

/-- Definitional expansion of `ProbabilityTheory.locM`. -/
theorem locM_def (N K : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin K → ℝ) :
    locM N K E_z δ z u =
      (N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) := rfl

/-- Definitional expansion of `ProbabilityTheory.locX`. -/
theorem locX_def (N K : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin K → ℝ) :
    locX N K E_z δ z u = (locM N K E_z δ z u).im := rfl

/-- Definitional expansion of `ProbabilityTheory.invDiffDeriv`. -/
theorem invDiffDeriv_def (E_z δ t : ℝ) :
    invDiffDeriv E_z δ t =
      if |t - E_z| ≤ δ then 0
      else (-locBumpDeriv E_z δ t * (E_z - t) + (1 - locBump E_z δ t)) / (E_z - t) ^ 2 := rfl

/-- Definitional expansion of `ProbabilityTheory.locPhi`. -/
theorem locPhi_def (E_z δ : ℝ) (z : ℂ) (t : ℝ) :
    locPhi E_z δ z t = (locBump E_z δ t : ℂ) / ((t : ℂ) - z) := rfl

/-- Definitional expansion of `ProbabilityTheory.locPhiDeriv`. -/
theorem locPhiDeriv_def (E_z δ : ℝ) (z : ℂ) (t : ℝ) :
    locPhiDeriv E_z δ z t =
      (locBumpDeriv E_z δ t : ℂ) / ((t : ℂ) - z) -
        (locBump E_z δ t : ℂ) / ((t : ℂ) - z) ^ 2 := rfl

/-- Definitional expansion of `ProbabilityTheory.locB0`. -/
theorem locB0_def (N K : ℕ) (E_z δ : ℝ) (u : Fin K → ℝ) :
    locB0 N K E_z δ u = (2 * (N : ℝ))⁻¹ * ∑ i : Fin K, invDiff E_z δ (u i) := rfl

/-- Definitional expansion of `ProbabilityTheory.locMTail`. -/
theorem locMTail_def (N K : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin K → ℝ) :
    locMTail N K E_z δ z u =
      (N : ℂ)⁻¹ * ∑ j : Fin K, ((1 - locBump E_z δ (u j) : ℝ) : ℂ) / ((u j : ℂ) - z) := rfl

/-- Definitional expansion of `ProbabilityTheory.locB`. -/
theorem locB_def (N K : ℕ) (E_z δ : ℝ) (z m_ext : ℂ) (u : Fin K → ℝ) :
    locB N K E_z δ z m_ext u =
      z - ((2 * locB0 N K E_z δ u : ℝ) : ℂ) + locMTail N K E_z δ z u - 2 * m_ext := rfl

/-- Definitional expansion of `ProbabilityTheory.locCRem`. -/
theorem locCRem_def (N K : ℕ) {a : ℕ} (y : BlockExt N a K → ℝ) (E_z δ : ℝ) (z : ℂ)
    (u : Fin K → ℝ) :
    locCRem N K y E_z δ z u =
      ((N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ)) +
      (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)) +
      (((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
        (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2) +
      (-((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
        ((∑ i ∈ Finset.univ.erase j,
          ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) / ((u j : ℂ) - (u i : ℂ))) -
          (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
        ((u j : ℂ) - z)) +
      ((2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
        (locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))) := rfl

@[simp] theorem locM_zero (N : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin 0 → ℝ) :
    locM N 0 E_z δ z u = 0 := by
  simp [locM]

@[simp] theorem locX_zero (N : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin 0 → ℝ) :
    locX N 0 E_z δ z u = 0 := by
  simp [locX]

@[simp] theorem locB0_zero (N : ℕ) (E_z δ : ℝ) (u : Fin 0 → ℝ) :
    locB0 N 0 E_z δ u = 0 := by
  simp [locB0]

@[simp] theorem locMTail_zero (N : ℕ) (E_z δ : ℝ) (z : ℂ) (u : Fin 0 → ℝ) :
    locMTail N 0 E_z δ z u = 0 := by
  simp [locMTail]

theorem neg_two_div_sq_mul_blockDiv0Complex_eq {N a K : ℕ} (hN : 1 ≤ N)
    {y : BlockExt N a K → ℝ} {E_z δ : ℝ} {z : ℂ} (hz : 0 < z.im) {u : Fin K → ℝ}
    (hu_inj : Function.Injective u) (huy : ∀ j : Fin K, ∀ r : BlockExt N a K, u j ≠ y r)
    (hyz : ∀ r : BlockExt N a K, z - (y r : ℂ) ≠ 0) :
    -(2 / (N : ℂ) ^ 2) *
        blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u =
      locM N K E_z δ z u ^ 2 + locB N K E_z δ z (locMExt z y) u * locM N K E_z δ z u +
        locCRem N K y E_z δ z u := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have huz : ∀ j : Fin K, (u j : ℂ) - z ≠ 0 := fun j h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have huij : ∀ {i j : Fin K}, i ≠ j → (u j : ℂ) - (u i : ℂ) ≠ 0 := fun hij h0 ↦ by
    apply hij; apply hu_inj
    have := congrArg Complex.re h0; simp at this; linarith
  have huyC : ∀ j r, (u j : ℂ) - (y r : ℂ) ≠ 0 := fun j r h0 ↦ by
    apply huy j r; have := congrArg Complex.re h0; simp at this; linarith
  let χ : Fin K → ℂ := fun j ↦ (locBump E_z δ (u j) : ℂ)
  let χ' : Fin K → ℂ := fun j ↦ (locBumpDeriv E_z δ (u j) : ℂ)
  have hdiv_split :
      -(2 / (N : ℂ) ^ 2) *
          blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u =
        (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, locPhiDeriv E_z δ z (u j)) +
        (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
          locPhi E_z δ z (u j) * (-((N : ℂ) / 2 * (u j : ℂ)))) +
        (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
          locPhi E_z δ z (u j) *
            ((∑ i ∈ Finset.univ.erase j, (1 : ℂ) / ((u j : ℂ) - (u i : ℂ))))) +
        (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
          locPhi E_z δ z (u j) *
            (∑ r : BlockExt N a K, (1 : ℂ) / ((u j : ℂ) - (y r : ℂ)))) := by
    rw [blockDiv0Complex_def]
    simp_rw [blockScore0_def]
    push_cast
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [mul_add, mul_add, mul_add]
    simp_rw [show ∀ x : Fin K, -(N : ℂ) / 2 * (u x : ℂ) = -((N : ℂ) / 2 * (u x : ℂ))
      from fun _ ↦ by ring]
    ring
  have hP1 : -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, locPhiDeriv E_z δ z (u j) =
      (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, χ' j / ((u j : ℂ) - z)) +
        2 * (((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, χ j / ((u j : ℂ) - z) ^ 2) := by
    dsimp only [locPhiDeriv, χ, χ']
    rw [Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hP2 : -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        locPhi E_z δ z (u j) * (-((N : ℂ) / 2 * (u j : ℂ))) =
      z * locM N K E_z δ z u + (N : ℂ)⁻¹ * ∑ j : Fin K, χ j := by
    dsimp only [locPhi, locM, χ]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hzj := huz j
    field_simp [hN0, hzj]
    ring
  have hP3 : -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        locPhi E_z δ z (u j) *
          (∑ i ∈ Finset.univ.erase j, (1 : ℂ) / ((u j : ℂ) - (u i : ℂ))) =
      locM N K E_z δ z u * (locM N K E_z δ z u + locMTail N K E_z δ z u) -
        ((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, χ j / ((u j : ℂ) - z) ^ 2 -
        ((2 * locB0 N K E_z δ u : ℝ) : ℂ) * locM N K E_z δ z u +
        (-((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
          ((∑ i ∈ Finset.univ.erase j,
            ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
              ((u j : ℂ) - (u i : ℂ))) -
            χ j * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) / ((u j : ℂ) - z)) := by
    let g : Fin K → Fin K → ℂ :=
      fun j i ↦ χ j / (((u j : ℂ) - z) * ((u j : ℂ) - (u i : ℂ)))
    have hsum_g : ∑ j : Fin K, locPhi E_z δ z (u j) *
          (∑ i ∈ Finset.univ.erase j, (1 : ℂ) / ((u j : ℂ) - (u i : ℂ))) =
        ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, g j i := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [locPhi, g, χ]
      rw [div_mul_div_comm, mul_one]
    have hswap : ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, g i j =
        ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, g j i := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : Fin K, Fin K))
        (fun p hp ↦ by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hp ⊢
          exact ⟨hp.1.symm, trivial⟩)
        (by
          rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
          have h1 : b = d := congrArg Sigma.fst h
          have h2 : a = c := by cases h; rfl
          subst h1; subst h2; rfl)
        (fun q hq ↦ ⟨⟨q.2, q.1⟩, by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hq ⊢
          exact ⟨hq.1.symm, trivial⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsymm : 2 * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, g j i =
        ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, (g j i + g i j) := by
      have hadd := congrArg ((∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, g j i) + ·) hswap.symm
      rw [← two_mul] at hadd
      rw [hadd]
      simp_rw [← Finset.sum_add_distrib]
    have hpair : ∀ j : Fin K, ∀ i ∈ Finset.univ.erase j,
        g j i + g i j =
          ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
            ((u j : ℂ) - (u i : ℂ)) / ((u j : ℂ) - z) -
          χ i / (((u j : ℂ) - z) * ((u i : ℂ) - z)) := fun j i hi ↦ by
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne1 := huij hij
      have hne2 : (u i : ℂ) - (u j : ℂ) ≠ 0 :=
        fun h0 ↦ hne1 (by rw [← neg_sub, h0, neg_zero])
      have hzj := huz j
      have hzi := huz i
      dsimp only [g, χ]
      push_cast
      field_simp [hne1, hne2, hzj, hzi]
      ring
    have hRHS_pair :
        -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, g j i =
        -((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j,
          ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
            ((u j : ℂ) - (u i : ℂ)) / ((u j : ℂ) - z) +
        ((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j,
          χ i / (((u j : ℂ) - z) * ((u i : ℂ) - z)) := by
      calc -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, g j i
          = -((N : ℂ) ^ 2)⁻¹ *
              (2 * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, g j i) := by ring
        _ = -((N : ℂ) ^ 2)⁻¹ *
              ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j, (g j i + g i j) := by
            rw [hsymm]
        _ = -((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j,
              (((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
                ((u j : ℂ) - (u i : ℂ)) / ((u j : ℂ) - z) -
              χ i / (((u j : ℂ) - z) * ((u i : ℂ) - z))) := by
            refine congrArg (-((N : ℂ) ^ 2)⁻¹ * ·)
              (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_)
            exact hpair j i hi
        _ = _ := by
            simp_rw [Finset.sum_sub_distrib, mul_sub]
            ring
    have hprod_term :
        ((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j,
          χ i / (((u j : ℂ) - z) * ((u i : ℂ) - z)) =
        locM N K E_z δ z u * (locM N K E_z δ z u + locMTail N K E_z δ z u) -
          ((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, χ j / ((u j : ℂ) - z) ^ 2 := by
      have hfull : ∑ j : Fin K, ∑ i : Fin K, χ i / (((u j : ℂ) - z) * ((u i : ℂ) - z)) =
          (∑ j : Fin K, (1 : ℂ) / ((u j : ℂ) - z)) *
            (∑ i : Fin K, χ i / ((u i : ℂ) - z)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_mul_div_comm, one_mul]
      have hsplit_diag :
          ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j,
              χ i / (((u j : ℂ) - z) * ((u i : ℂ) - z)) =
          (∑ j : Fin K, ∑ i : Fin K, χ i / (((u j : ℂ) - z) * ((u i : ℂ) - z))) -
            ∑ j : Fin K, χ j / ((u j : ℂ) - z) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sq]
        ring
      have hm_blk : (N : ℂ)⁻¹ * ∑ j : Fin K, (1 : ℂ) / ((u j : ℂ) - z) =
          locM N K E_z δ z u + locMTail N K E_z δ z u := by
        dsimp only [locM, locMTail]
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine congrArg ((N : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        push_cast; ring
      rw [hsplit_diag, hfull, mul_sub]
      congr 1
      rw [← hm_blk, show locM N K E_z δ z u =
        (N : ℂ)⁻¹ * ∑ i : Fin K, χ i / ((u i : ℂ) - z) from rfl]
      ring
    have hb0_term :
        -((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, ∑ i ∈ Finset.univ.erase j,
          ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
            ((u j : ℂ) - (u i : ℂ)) / ((u j : ℂ) - z) =
        -((2 * locB0 N K E_z δ u : ℝ) : ℂ) * locM N K E_z δ z u +
          (-((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
            ((∑ i ∈ Finset.univ.erase j,
              ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
                ((u j : ℂ) - (u i : ℂ))) -
              χ j * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) / ((u j : ℂ) - z)) := by
      have hb0C : ((2 * locB0 N K E_z δ u : ℝ) : ℂ) =
          (N : ℂ)⁻¹ * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ) := by
        dsimp only [locB0]
        push_cast
        rw [show (2 : ℂ) * ((2 * (N : ℂ))⁻¹ * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) =
          (N : ℂ)⁻¹ * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ) by field_simp [hN0]]
      have hprod_b0 : ((2 * locB0 N K E_z δ u : ℝ) : ℂ) * locM N K E_z δ z u =
          ((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
            (χ j * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) / ((u j : ℂ) - z) := by
        rw [hb0C]
        dsimp only [locM, χ]
        rw [show (N : ℂ)⁻¹ * (∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) *
            ((N : ℂ)⁻¹ *
              ∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z)) =
          ((N : ℂ) ^ 2)⁻¹ *
            ((∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z)) *
              ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) by ring]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [show -((2 * locB0 N K E_z δ u : ℝ) : ℂ) * locM N K E_z δ z u =
          -(((2 * locB0 N K E_z δ u : ℝ) : ℂ) * locM N K E_z δ z u) by ring, hprod_b0]
      simp_rw [← Finset.sum_div, sub_div, Finset.sum_sub_distrib]
      ring
    rw [hsum_g, hRHS_pair, hprod_term, hb0_term]
    ring
  have hP4 : -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        locPhi E_z δ z (u j) * (∑ r : BlockExt N a K, (1 : ℂ) / ((u j : ℂ) - (y r : ℂ))) =
      (-2 * locMExt z y) * locM N K E_z δ z u +
        (2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
          χ j / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ))) := by
    have hpt : ∀ j : Fin K, ∀ r : BlockExt N a K,
        locPhi E_z δ z (u j) * ((1 : ℂ) / ((u j : ℂ) - (y r : ℂ))) =
          (χ j / ((u j : ℂ) - z)) * ((1 : ℂ) / (z - (y r : ℂ))) -
          χ j / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ))) := fun j r ↦ by
      have h1 := huz j
      have h2 := huyC j r
      have h3 := hyz r
      dsimp only [locPhi, χ]
      field_simp [h1, h2, h3]
      ring
    calc -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
            locPhi E_z δ z (u j) *
              (∑ r : BlockExt N a K, (1 : ℂ) / ((u j : ℂ) - (y r : ℂ)))
        = -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
            (locPhi E_z δ z (u j) * ((1 : ℂ) / ((u j : ℂ) - (y r : ℂ)))) := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
            ((χ j / ((u j : ℂ) - z)) * ((1 : ℂ) / (z - (y r : ℂ))) -
              χ j / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))) := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ hpt j r
      _ = -(2 / (N : ℂ) ^ 2) * ((∑ j : Fin K, χ j / ((u j : ℂ) - z)) *
              (∑ r : BlockExt N a K, (1 : ℂ) / (z - (y r : ℂ)))) +
            (2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
              χ j / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ))) := by
          simp_rw [Finset.sum_sub_distrib, mul_sub]
          rw [← Finset.sum_mul_sum]
          ring
      _ = (-2 * locMExt z y) * locM N K E_z δ z u +
            (2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
              χ j / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ))) := by
          dsimp only [locMExt, locM, χ]
          ring
  rw [hdiv_split, hP1, hP2, hP3, hP4]
  dsimp only [locB, locCRem, χ, χ']
  ring

theorem norm_locCRem_le {N a K : ℕ} (hN : 1 ≤ N) (hK : (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    {y : BlockExt N a K → ℝ} {E_z δ : ℝ}
    (hδ_eq : δ = (1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))
    {z : ℂ} (hz_re : z.re = E_z) (hz_im : 0 < z.im) (hNz_ge : 10 ≤ (N : ℝ) * z.im)
    {C_sq : ℝ} (hCsq : 0 ≤ C_sq)
    (hsep : ∀ r : BlockExt N a K, (3 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ |y r - E_z|)
    (hsq : ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 ≤ C_sq * (N : ℝ) ^ (7 / 4 : ℝ))
    (u : Fin K → ℝ) :
    ‖locCRem N K y E_z δ z u‖ ≤
      (1 + 1024 + 1536 + 6 * C_sq) + (1 / 10 : ℝ) * locX N K E_z δ z u := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ : 0 < δ := by rw [hδ_eq]; positivity
  have hNδ_sq : (N : ℝ) ^ 2 * δ ^ 2 = (1 / 256 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hδ_eq]
    have hpow : (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 4 : ℝ))) 2,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; norm_num
    calc (N : ℝ) ^ 2 * ((1 / 16 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2
        = (1 / 256 : ℝ) * ((N : ℝ) ^ 2 * ((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) := by ring
      _ = (1 / 256 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hpow]
  have hK_sq : (K : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc (K : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg K) hK 2
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
  have hK_Nδ_sq : (K : ℝ) ^ 2 / ((N : ℝ) ^ 2 * δ ^ 2) ≤ 256 := by
    rw [hNδ_sq]
    calc (K : ℝ) ^ 2 / ((1 / 256 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) / ((1 / 256 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right hK_sq (by positivity)
      _ = 256 := by
          have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_pos _
          field_simp [hpos.ne']
  have hK_le_Ksq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
    by_cases hK0 : K = 0
    · simp [hK0]
    · have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero hK0
      nlinarith
  have hKN_le : (K : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN_pos]
    calc (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := hK
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
      _ = N := Real.rpow_one _
  have hT1 : ‖(N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ j : Fin K, (locBump E_z δ (u j) : ℂ)‖
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin K, ‖(locBump E_z δ (u j) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin K, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          rw [Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _)]
          exact locBump_le_one _ _ _
      _ = (K : ℝ) / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ 1 := hKN_le
  have hT2 : ‖-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖ ≤ 1024 := by
    have hpt : ∀ j : Fin K,
        ‖(locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖ ≤ 2 / δ ^ 2 := by
      intro j
      by_cases hj : |u j - E_z| ≤ δ
      · rw [locBumpDeriv_eq_zero_of_abs_le hδ hj, Complex.ofReal_zero, zero_div, norm_zero]
        positivity
      · push Not at hj
        have hden : δ ≤ ‖(u j : ℂ) - z‖ := by
          have hre : |((u j : ℂ) - z).re| = |u j - E_z| := by simp [hz_re]
          exact hj.le.trans (hre ▸ Complex.abs_re_le_norm _)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        calc |locBumpDeriv E_z δ (u j)| / ‖(u j : ℂ) - z‖
            ≤ (2 / δ) / δ := div_le_div₀ (by positivity) (abs_locBumpDeriv_le hδ) hδ hden
          _ = 2 / δ ^ 2 := by ring
    rw [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    calc (2 / (N : ℝ) ^ 2) *
          ‖∑ j : Fin K, (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖
        ≤ (2 / (N : ℝ) ^ 2) *
            ∑ j : Fin K, ‖(locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (2 / (N : ℝ) ^ 2) * ∑ _j : Fin K, (2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
      _ = 4 * ((K : ℝ) / ((N : ℝ) ^ 2 * δ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ 4 * ((K : ℝ) ^ 2 / ((N : ℝ) ^ 2 * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hK_le_Ksq (by positivity))
            (by norm_num)
      _ ≤ 4 * 256 := mul_le_mul_of_nonneg_left hK_Nδ_sq (by norm_num)
      _ = 1024 := by norm_num
  have hT3 : ‖((N : ℂ) ^ 2)⁻¹ *
        ∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2‖ ≤
      (1 / 10 : ℝ) * locX N K E_z δ z u := by
    have hnorm_sq : ∀ j : Fin K,
        ‖(locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2‖ =
          locBump E_z δ (u j) / ((u j - z.re) ^ 2 + z.im ^ 2) := fun j ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _), norm_pow,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1
      simp [sq]
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc ((N : ℝ) ^ 2)⁻¹ *
          ‖∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2‖
        ≤ ((N : ℝ) ^ 2)⁻¹ *
            ∑ j : Fin K, ‖(locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (1 / ((N : ℝ) * z.im)) * locX N K E_z δ z u := by
          simp_rw [hnorm_sq]
          rw [locX_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hN_pos.ne', hz_im.ne']
      _ ≤ (1 / 10 : ℝ) * locX N K E_z δ z u := by
          refine mul_le_mul_of_nonneg_right ?_ (locX_nonneg hz_im.le u)
          exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hNz_ge
  have hT4 : ‖-((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
        ((∑ i ∈ Finset.univ.erase j,
          ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
            ((u j : ℂ) - (u i : ℂ))) -
          (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
        ((u j : ℂ) - z)‖ ≤ 1536 := by
    have hmvt : ∀ j i : Fin K,
        |(locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i)| ≤ 2 / δ := fun j i ↦ by
      rcases lt_trichotomy (u i) (u j) with hij | heq | hji
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (locBump E_z δ)
          (locBumpDeriv E_z δ) hij (continuous_locBump hδ.ne').continuousOn
          (fun x _ ↦ hasDerivAt_locBump hδ.ne' x)
        rw [← hc]
        exact abs_locBumpDeriv_le hδ
      · rw [heq, sub_self, zero_div, abs_zero]; positivity
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (locBump E_z δ)
          (locBumpDeriv E_z δ) hji (continuous_locBump hδ.ne').continuousOn
          (fun x _ ↦ hasDerivAt_locBump hδ.ne' x)
        rw [show (locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i) =
          (locBump E_z δ (u i) - locBump E_z δ (u j)) / (u i - u j) by
          have hne : u i - u j ≠ 0 := sub_ne_zero.mpr hji.ne'
          field_simp [hne, sub_ne_zero.mpr hji.ne]; ring, ← hc]
        exact abs_locBumpDeriv_le hδ
    have hpt : ∀ j : Fin K,
        ‖((∑ i ∈ Finset.univ.erase j,
            ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
              ((u j : ℂ) - (u i : ℂ))) -
            (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
          ((u j : ℂ) - z)‖ ≤ 6 * (K : ℝ) / δ ^ 2 := fun j ↦ by
      set numR : ℝ :=
        (∑ i ∈ Finset.univ.erase j,
          (locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i)) -
        locBump E_z δ (u j) * ∑ i : Fin K, invDiff E_z δ (u i)
      have hnum_eq :
          (∑ i ∈ Finset.univ.erase j,
            ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
              ((u j : ℂ) - (u i : ℂ))) -
          (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ) =
          (numR : ℂ) := by
        dsimp only [numR]
        push_cast
        rfl
      rw [hnum_eq, norm_div, Complex.norm_real, Real.norm_eq_abs]
      by_cases hj : |u j - E_z| ≤ δ / 2
      · have hleδ : |u j - E_z| ≤ δ := hj.trans (by linarith)
        have hχ1 : locBump E_z δ (u j) = 1 := locBump_eq_one_of_abs_le hδ hleδ
        have hinv_j : invDiff E_z δ (u j) = 0 := by
          simp only [invDiff, hleδ, ↓reduceIte]
        have hsum_inv : ∑ i : Fin K, invDiff E_z δ (u i) =
            ∑ i ∈ Finset.univ.erase j, invDiff E_z δ (u i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hinv_j, zero_add]
        have hnum_eq2 : numR = ∑ i ∈ Finset.univ.erase j,
            ((1 - locBump E_z δ (u i)) / (u j - u i) - invDiff E_z δ (u i)) := by
          dsimp only [numR]
          rw [hχ1, one_mul, hsum_inv, ← Finset.sum_sub_distrib]
        have hterm : ∀ i ∈ Finset.univ.erase j,
            |(1 - locBump E_z δ (u i)) / (u j - u i) - invDiff E_z δ (u i)| ≤
              (2 / δ ^ 2) * |u j - E_z| := fun i _ ↦ by
          by_cases hi : |u i - E_z| ≤ δ
          · rw [locBump_eq_one_of_abs_le hδ hi, sub_self, zero_div,
              show invDiff E_z δ (u i) = 0 by simp only [invDiff, hi, ↓reduceIte],
              sub_zero, abs_zero]
            positivity
          · push Not at hi
            have hinv_i : invDiff E_z δ (u i) = (1 - locBump E_z δ (u i)) / (E_z - u i) := by
              simp only [invDiff, not_le.mpr hi, ↓reduceIte]
            have hji_dist : δ / 2 ≤ |u j - u i| := by
              have htri : |u i - E_z| ≤ |u i - u j| + |u j - E_z| := by
                simpa [sub_add_sub_cancel] using abs_sub_le (u i) (u j) E_z
              rw [abs_sub_comm (u i) (u j)] at htri
              linarith
            have h1χ : |1 - locBump E_z δ (u i)| ≤ 1 := by
              rw [abs_le]
              exact ⟨by linarith [locBump_le_one E_z δ (u i)],
                by linarith [locBump_nonneg E_z δ (u i)]⟩
            have hne1 : u j - u i ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hji_dist)
            have hne2 : E_z - u i ≠ 0 := by
              have : δ < |E_z - u i| := by rw [abs_sub_comm]; exact hi
              exact abs_pos.mp (lt_trans hδ this)
            rw [hinv_i, show (1 - locBump E_z δ (u i)) / (u j - u i) -
                (1 - locBump E_z δ (u i)) / (E_z - u i) =
                (1 - locBump E_z δ (u i)) * (E_z - u j) / ((u j - u i) * (E_z - u i)) by
              field_simp [hne1, hne2]; ring]
            rw [abs_div, abs_mul, abs_mul, abs_sub_comm E_z (u j), abs_sub_comm E_z (u i)]
            calc |1 - locBump E_z δ (u i)| * |u j - E_z| / (|u j - u i| * |u i - E_z|)
                ≤ (1 * |u j - E_z|) / ((δ / 2) * δ) := by
                  refine div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _)) (by positivity)
                    (mul_le_mul hji_dist hi.le hδ.le (abs_nonneg _))
              _ = (2 / δ ^ 2) * |u j - E_z| := by ring
        have hnum_bd : |numR| ≤ (K : ℝ) * ((2 / δ ^ 2) * |u j - E_z|) := by
          rw [hnum_eq2]
          calc |∑ i ∈ Finset.univ.erase j,
                  ((1 - locBump E_z δ (u i)) / (u j - u i) - invDiff E_z δ (u i))|
              ≤ ∑ i ∈ Finset.univ.erase j,
                  |(1 - locBump E_z δ (u i)) / (u j - u i) - invDiff E_z δ (u i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.univ.erase j, ((2 / δ ^ 2) * |u j - E_z|) :=
                Finset.sum_le_sum fun i hi ↦ hterm i hi
            _ ≤ ∑ _i : Fin K, ((2 / δ ^ 2) * |u j - E_z|) :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
            _ = (K : ℝ) * ((2 / δ ^ 2) * |u j - E_z|) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hden : |u j - E_z| ≤ ‖(u j : ℂ) - z‖ := by
          have hre : |((u j : ℂ) - z).re| = |u j - E_z| := by simp [hz_re]
          exact hre ▸ Complex.abs_re_le_norm _
        have hnorm_pos : 0 < ‖(u j : ℂ) - z‖ := by
          have him : |((u j : ℂ) - z).im| = z.im := by simp [abs_of_nonneg hz_im.le]
          exact lt_of_lt_of_le hz_im (him ▸ Complex.abs_im_le_norm _)
        by_cases huz0 : u j - E_z = 0
        · rw [huz0, abs_zero, mul_zero, mul_zero] at hnum_bd
          rw [le_antisymm hnum_bd (abs_nonneg _), zero_div]; positivity
        · have huz_pos : 0 < |u j - E_z| := abs_pos.mpr huz0
          calc |numR| / ‖(u j : ℂ) - z‖
              ≤ ((K : ℝ) * ((2 / δ ^ 2) * |u j - E_z|)) / |u j - E_z| :=
                div_le_div₀ (by positivity) hnum_bd huz_pos hden
            _ = 2 * (K : ℝ) / δ ^ 2 := by field_simp [huz_pos.ne']
            _ ≤ 6 * (K : ℝ) / δ ^ 2 := by
                refine div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K])
                  (sq_nonneg _)
      · push Not at hj
        have hden : δ / 2 ≤ ‖(u j : ℂ) - z‖ := by
          have hre : |((u j : ℂ) - z).re| = |u j - E_z| := by simp [hz_re]
          exact hj.le.trans (hre ▸ Complex.abs_re_le_norm _)
        have hs1 : |∑ i ∈ Finset.univ.erase j,
              (locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i)| ≤
            (K : ℝ) * (2 / δ) := by
          calc |∑ i ∈ Finset.univ.erase j,
                  (locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i)|
              ≤ ∑ i ∈ Finset.univ.erase j,
                  |(locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.univ.erase j, (2 / δ) :=
                Finset.sum_le_sum fun i _ ↦ hmvt j i
            _ ≤ ∑ _i : Fin K, (2 / δ) :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)
            _ = (K : ℝ) * (2 / δ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hs2 : |locBump E_z δ (u j) * ∑ i : Fin K, invDiff E_z δ (u i)| ≤
            (K : ℝ) * (1 / δ) := by
          rw [abs_mul, abs_of_nonneg (locBump_nonneg _ _ _)]
          calc locBump E_z δ (u j) * |∑ i : Fin K, invDiff E_z δ (u i)|
              ≤ 1 * ∑ i : Fin K, |invDiff E_z δ (u i)| :=
                mul_le_mul (locBump_le_one _ _ _) (Finset.abs_sum_le_sum_abs _ _)
                  (abs_nonneg _) zero_le_one
            _ ≤ ∑ _i : Fin K, (1 / δ) := by
                rw [one_mul]; exact Finset.sum_le_sum fun i _ ↦ abs_invDiff_le hδ
            _ = (K : ℝ) * (1 / δ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hnum_bd : |numR| ≤ 3 * (K : ℝ) / δ := by
          dsimp only [numR]
          calc |(∑ i ∈ Finset.univ.erase j, _) - _|
              ≤ |∑ i ∈ Finset.univ.erase j, _| +
                  |locBump E_z δ (u j) * ∑ i : Fin K, invDiff E_z δ (u i)| := abs_sub _ _
            _ ≤ (K : ℝ) * (2 / δ) + (K : ℝ) * (1 / δ) := add_le_add hs1 hs2
            _ = 3 * (K : ℝ) / δ := by ring
        calc |numR| / ‖(u j : ℂ) - z‖
            ≤ (3 * (K : ℝ) / δ) / (δ / 2) :=
              div_le_div₀ (by positivity) hnum_bd (by positivity) hden
          _ = 6 * (K : ℝ) / δ ^ 2 := by ring
    rw [norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_natCast]
    calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ j : Fin K,
            ((∑ i ∈ Finset.univ.erase j,
              ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
                ((u j : ℂ) - (u i : ℂ))) -
              (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
            ((u j : ℂ) - z)‖
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin K,
            ‖((∑ i ∈ Finset.univ.erase j,
              ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
                ((u j : ℂ) - (u i : ℂ))) -
              (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
            ((u j : ℂ) - z)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _j : Fin K, (6 * (K : ℝ) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
      _ = 6 * ((K : ℝ) ^ 2 / ((N : ℝ) ^ 2 * δ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ 6 * 256 := mul_le_mul_of_nonneg_left hK_Nδ_sq (by norm_num)
      _ = 1536 := by norm_num
  have hT5 : ‖(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
        (locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))‖ ≤
      6 * C_sq := by
    have hpt : ∀ j : Fin K, ∀ r : BlockExt N a K,
        ‖(locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))‖ ≤
          3 / (y r - E_z) ^ 2 := fun j r ↦ by
      by_cases hj : 2 * δ ≤ |u j - E_z|
      · rw [locBump_eq_zero_of_le_abs hδ hj, Complex.ofReal_zero, zero_div, norm_zero]
        positivity
      · push Not at hj
        have hyr_ge : 3 * δ ≤ |y r - E_z| := by
          rw [hδ_eq]; linarith [hsep r]
        have huj_yr : (1 / 3 : ℝ) * |y r - E_z| ≤ |u j - y r| := by
          have htri : |y r - E_z| ≤ |y r - u j| + |u j - E_z| := by
            simpa [sub_add_sub_cancel] using abs_sub_le (y r) (u j) E_z
          rw [abs_sub_comm (y r) (u j)] at htri
          linarith
        have hden1 : (1 / 3 : ℝ) * |y r - E_z| ≤ ‖(u j : ℂ) - (y r : ℂ)‖ := by
          rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hden2 : |y r - E_z| ≤ ‖z - (y r : ℂ)‖ := by
          have hre : |(z - (y r : ℂ)).re| = |y r - E_z| := by
            simp [hz_re, abs_sub_comm]
          exact hre ▸ Complex.abs_re_le_norm _
        have hyr_pos : 0 < |y r - E_z| := lt_of_lt_of_le (by positivity) hyr_ge
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _)]
        calc locBump E_z δ (u j) / (‖(u j : ℂ) - (y r : ℂ)‖ * ‖z - (y r : ℂ)‖)
            ≤ 1 / (((1 / 3 : ℝ) * |y r - E_z|) * |y r - E_z|) :=
              div_le_div₀ zero_le_one (locBump_le_one _ _ _) (by positivity)
                (mul_le_mul hden1 hden2 (abs_nonneg _) (norm_nonneg _))
          _ = 3 / (y r - E_z) ^ 2 := by rw [← sq_abs (y r - E_z)]; ring
    have hK_N : (K : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) ≤ (N : ℝ) ^ 2 := by
      calc (K : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ)
          ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
        _ = (N : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        _ = (N : ℝ) ^ 2 := Real.rpow_natCast _ 2
    rw [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    calc (2 / (N : ℝ) ^ 2) * ‖∑ j : Fin K, ∑ r : BlockExt N a K,
            (locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))‖
        ≤ (2 / (N : ℝ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
            ‖(locBump E_z δ (u j) : ℂ) /
              (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))‖ :=
          mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _))
            (by positivity)
      _ ≤ (2 / (N : ℝ) ^ 2) * ∑ _j : Fin K, ∑ r : BlockExt N a K, (3 / (y r - E_z) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ hpt j r) (by positivity)
      _ = (2 / (N : ℝ) ^ 2) *
            ((K : ℝ) * (3 * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2)) := by
          simp_rw [show ∀ r : BlockExt N a K, 3 / (y r - E_z) ^ 2 = 3 * (1 / (y r - E_z) ^ 2)
            from fun r ↦ by ring, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
          ring
      _ ≤ (2 / (N : ℝ) ^ 2) * ((K : ℝ) * (3 * (C_sq * (N : ℝ) ^ (7 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num))
              (Nat.cast_nonneg K))
            (by positivity)
      _ = 6 * C_sq * (((K : ℝ) * (N : ℝ) ^ (7 / 4 : ℝ)) / (N : ℝ) ^ 2) := by ring
      _ ≤ 6 * C_sq * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hN_pos)).mpr hK_N) (by positivity)
      _ = 6 * C_sq := mul_one _
  dsimp only [locCRem]
  have h12 : ‖((N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ)) +
      (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z))‖ ≤ 1 + 1024 :=
    (norm_add_le _ _).trans (add_le_add hT1 hT2)
  have h123 : ‖((N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ)) +
      (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)) +
      (((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
        (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2)‖ ≤
      1 + 1024 + (1 / 10 : ℝ) * locX N K E_z δ z u :=
    (norm_add_le _ _).trans (add_le_add h12 hT3)
  have h1234 : ‖((N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ)) +
      (-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)) +
      (((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2) +
      (-((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
        ((∑ i ∈ Finset.univ.erase j,
          ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
            ((u j : ℂ) - (u i : ℂ))) -
          (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
        ((u j : ℂ) - z))‖ ≤ 1 + 1024 + (1 / 10 : ℝ) * locX N K E_z δ z u + 1536 :=
    (norm_add_le _ _).trans (add_le_add h123 hT4)
  calc ‖_ + _ + _ + _ + _‖
      ≤ ‖_ + _ + _ + _‖ +
          ‖(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K, _‖ :=
        norm_add_le _ _
    _ ≤ (1 + 1024 + (1 / 10 : ℝ) * locX N K E_z δ z u + 1536) + 6 * C_sq :=
        add_le_add h1234 hT5
    _ = (1 + 1024 + 1536 + 6 * C_sq) + (1 / 10 : ℝ) * locX N K E_z δ z u := by ring

end ProbabilityTheory
