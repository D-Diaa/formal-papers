/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
import PaperLib.Analysis.MeromorphicDifference.BirkhoffFactorization
import PaperLib.Analysis.MeromorphicDifference.CartanSplitting
import PaperLib.Analysis.MeromorphicDifference.StripSolution
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Global Entire Fundamental Matrix Solutions

This module glues horizontal-strip fundamental matrix solutions `Y_n` of `Y (z + 1) = F z * Y z`
on `{z : ℂ | |z.im| < n + 2}` into a global entire pointwise-invertible fundamental matrix
solution `Y : ℂ → Matrix (Fin m) (Fin m) ℂ`.

At each exhaustion step `n → n + 1`, the discrepancy `P z = (Y_{n+1} z)⁻¹ * Z_n z` is
holomorphic, invertible, and 1-periodic on `{z | |z.im| < n + 2}`, descends via
`z ↦ exp (2 * π * I * z)` to a holomorphic invertible matrix function `G` on the annulus
`{w | exp (-2π(n+2)) < ‖w‖ < exp (2π(n+2))}`, and is approximated uniformly on the compact
subannulus `{w | exp (-2π(n+1)) ≤ ‖w‖ ≤ exp (2π(n+1))}` by a punctured-plane invertible matrix
function `H` using Birkhoff factorization (`exists_puncturedPlane_isUnit_approx_on_annulus`).
Replacing `Y_{n+1}` by `Z_{n+1} z = Y_{n+1} z * H (exp (2πi z))` yields a locally uniformly
Cauchy sequence of solutions and inverses converging to a global entire invertible solution.

## Main results

* `TauCeti.RiemannSurface.MeromorphicFunction.exists_entire_fundamental_solution`:
  For any entire pointwise-invertible matrix function `F : ℂ → Matrix (Fin m) (Fin m) ℂ`, there
  exists an entire pointwise-invertible matrix function `Y : ℂ → Matrix (Fin m) (Fin m) ℂ`
  solving `Y (z + 1) = F z * Y z` for all `z : ℂ`.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology
open Complex Filter Metric Set

namespace TauCeti.RiemannSurface.MeromorphicFunction

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### Private inverse-perturbation and periodic-descent helpers -/

private lemma norm_inv_sub_inv_le {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsUnit A) (hB : IsUnit B) {M : ℝ} (hM : 0 < M)
    (hAinv : ‖A⁻¹‖ ≤ M) (hBA : ‖B - A‖ ≤ 1 / (2 * M)) :
    ‖B⁻¹ - A⁻¹‖ ≤ 2 * M ^ 2 * ‖B - A‖ := by
  have hAd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBd := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hident : B⁻¹ - A⁻¹ = -(B⁻¹ * (B - A) * A⁻¹) := by
    calc B⁻¹ - A⁻¹ = B⁻¹ * (A * A⁻¹) - (B⁻¹ * B) * A⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hAd, Matrix.nonsing_inv_mul _ hBd,
            Matrix.mul_one, Matrix.one_mul]
      _ = -(B⁻¹ * (B - A) * A⁻¹) := by noncomm_ring
  have hstep : ‖B⁻¹ - A⁻¹‖ ≤ ‖B⁻¹‖ * ‖B - A‖ * ‖A⁻¹‖ := by
    rw [hident, norm_neg]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have hhalf : ‖B⁻¹ - A⁻¹‖ ≤ (1 / 2 : ℝ) * ‖B⁻¹‖ := by
    have hmul : ‖B - A‖ * ‖A⁻¹‖ ≤ 1 / 2 :=
      calc ‖B - A‖ * ‖A⁻¹‖ ≤ (1 / (2 * M)) * M :=
            mul_le_mul hBA hAinv (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [ne_of_gt hM]
    calc ‖B⁻¹ - A⁻¹‖ ≤ ‖B⁻¹‖ * (‖B - A‖ * ‖A⁻¹‖) := by linarith [hstep]
      _ ≤ ‖B⁻¹‖ * (1 / 2) := mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
      _ = (1 / 2) * ‖B⁻¹‖ := mul_comm _ _
  have hBinv_le : ‖B⁻¹‖ ≤ 2 * M := by
    have htri : ‖B⁻¹‖ ≤ ‖A⁻¹‖ + ‖B⁻¹ - A⁻¹‖ := by
      calc ‖B⁻¹‖ = ‖A⁻¹ + (B⁻¹ - A⁻¹)‖ := by abel_nf
        _ ≤ ‖A⁻¹‖ + ‖B⁻¹ - A⁻¹‖ := norm_add_le _ _
    linarith
  calc ‖B⁻¹ - A⁻¹‖ ≤ ‖B⁻¹‖ * ‖B - A‖ * ‖A⁻¹‖ := hstep
    _ ≤ (2 * M) * ‖B - A‖ * M := by
        have h1 : ‖B⁻¹‖ * ‖B - A‖ ≤ (2 * M) * ‖B - A‖ :=
          mul_le_mul_of_nonneg_right hBinv_le (norm_nonneg _)
        exact mul_le_mul h1 hAinv (norm_nonneg _) (by positivity)
    _ = 2 * M ^ 2 * ‖B - A‖ := by ring

private lemma inv_mul_eq_of_unit {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hAd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBd := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hABd := (Matrix.isUnit_iff_isUnit_det (A * B)).mp (hA.mul hB)
  have hprod1 : (B⁻¹ * A⁻¹) * (A * B) = 1 := by
    calc (B⁻¹ * A⁻¹) * (A * B) = B⁻¹ * ((A⁻¹ * A) * B) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * B := by rw [Matrix.nonsing_inv_mul _ hAd, Matrix.one_mul]
      _ = 1 := Matrix.nonsing_inv_mul _ hBd
  calc (A * B)⁻¹ = 1 * (A * B)⁻¹ := (Matrix.one_mul _).symm
    _ = ((B⁻¹ * A⁻¹) * (A * B)) * (A * B)⁻¹ := by rw [hprod1]
    _ = (B⁻¹ * A⁻¹) * ((A * B) * (A * B)⁻¹) := Matrix.mul_assoc _ _ _
    _ = B⁻¹ * A⁻¹ := by rw [Matrix.mul_nonsing_inv _ hABd, Matrix.mul_one]

private lemma exists_annulus_descend_of_periodic {m : ℕ} {R : ℝ}
    {P : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hP_diff : DifferentiableOn ℂ P {z : ℂ | |z.im| < R})
    (hP_unit : ∀ z : ℂ, |z.im| < R → IsUnit (P z))
    (hP_per : ∀ z : ℂ, |z.im| < R → P (z + 1) = P z) :
    let ρ : ℝ := Real.exp (2 * Real.pi * R)
    ∃ G : ℂ → Matrix (Fin m) (Fin m) ℂ,
      DifferentiableOn ℂ G {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ} ∧
      (∀ w : ℂ, ρ⁻¹ < ‖w‖ → ‖w‖ < ρ → IsUnit (G w)) ∧
      (∀ z : ℂ, |z.im| < R → G (Complex.exp (2 * (Real.pi : ℂ) * I * z)) = P z) := by
  intro ρ
  classical
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hP_int : ∀ k : ℤ, ∀ z : ℂ, |z.im| < R → P (z + (k : ℂ)) = P z := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro z _; simp
    · intro n ih z hz
      have harg : z + (((n : ℤ) + 1 : ℤ) : ℂ) = (z + ((n : ℤ) : ℂ)) + 1 := by push_cast; ring
      have hzn : |(z + ((n : ℤ) : ℂ)).im| < R := by simpa using hz
      rw [harg, hP_per _ hzn, ih z hz]
    · intro n ih z hz
      have harg : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(n : ℤ) : ℤ) : ℂ) := by
        push_cast; ring
      have hzm : |(z + ((-(n : ℤ) - 1 : ℤ) : ℂ)).im| < R := by simpa using hz
      rw [← hP_per _ hzm, harg]
      exact ih z hz
  have hP_exp_eq : ∀ z₁ z₂ : ℂ, |z₁.im| < R → |z₂.im| < R →
      Complex.exp (2 * (Real.pi : ℂ) * I * z₁) = Complex.exp (2 * (Real.pi : ℂ) * I * z₂) →
      P z₁ = P z₂ := fun z₁ z₂ hz₁ hz₂ hexp ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hzk : z₁ = z₂ + (k : ℂ) := by
      have h1 : 2 * (Real.pi : ℂ) * I * z₁ = 2 * (Real.pi : ℂ) * I * (z₂ + (k : ℂ)) := by
        rw [hk]; ring
      exact mul_left_cancel₀ h2pi_ne h1
    rw [hzk]
    exact hP_int k z₂ hz₂
  let φ₁ : ℂ → ℂ := fun w ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * Complex.log w
  let φ₂ : ℂ → ℂ := fun w ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * (Complex.log (-w) + (Real.pi : ℂ) * I)
  have hφ₁_exp : ∀ w : ℂ, w ≠ 0 → Complex.exp (2 * (Real.pi : ℂ) * I * φ₁ w) = w := fun w hw ↦ by
    dsimp only [φ₁]
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, Complex.exp_log hw]
  have hφ₂_exp : ∀ w : ℂ, w ≠ 0 → Complex.exp (2 * (Real.pi : ℂ) * I * φ₂ w) = w := fun w hw ↦ by
    dsimp only [φ₂]
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul, Complex.exp_add,
      Complex.exp_log (neg_ne_zero.mpr hw), Complex.exp_pi_mul_I]
    ring
  have hinv_im : ∀ u : ℂ, ((2 * (Real.pi : ℂ) * I)⁻¹ * u).im = -u.re / (2 * Real.pi) := fun u ↦ by
    have hc : (2 * (Real.pi : ℂ) * I)⁻¹ = (-(2 * Real.pi)⁻¹ : ℝ) * I := by
      apply mul_left_cancel₀ h2pi_ne
      rw [mul_inv_cancel₀ h2pi_ne]
      have h1 : 2 * (Real.pi : ℂ) * I * ((-(2 * Real.pi)⁻¹ : ℝ) * I) =
          -(2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ))⁻¹) * (I * I) := by push_cast; ring
      rw [h1, Complex.I_mul_I, mul_neg_one, neg_neg]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      exact (mul_inv_cancel₀ hpi).symm
    rw [hc]
    simp [div_eq_inv_mul]
  have hφ₁_im : ∀ w : ℂ, ρ⁻¹ < ‖w‖ → ‖w‖ < ρ → |(φ₁ w).im| < R := fun w hw1 hw2 ↦ by
    have hwpos : 0 < ‖w‖ := (inv_pos.mpr hρ_pos).trans hw1
    dsimp only [φ₁]
    rw [hinv_im, Complex.log_re, abs_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [div_lt_iff₀ (by positivity)]
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · have := Real.log_lt_log (inv_pos.mpr hρ_pos) hw1
      rw [Real.log_inv, Real.log_exp] at this
      linarith
    · have := Real.log_lt_log hwpos hw2
      rw [Real.log_exp] at this
      linarith
  have hφ₂_im : ∀ w : ℂ, ρ⁻¹ < ‖w‖ → ‖w‖ < ρ → |(φ₂ w).im| < R := fun w hw1 hw2 ↦ by
    have hwpos : 0 < ‖w‖ := (inv_pos.mpr hρ_pos).trans hw1
    dsimp only [φ₂]
    rw [hinv_im]
    have hre : (Complex.log (-w) + (Real.pi : ℂ) * I).re = Real.log ‖w‖ := by
      simp [Complex.log_re]
    rw [hre, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      div_lt_iff₀ (by positivity), abs_lt]
    refine ⟨?_, ?_⟩
    · have := Real.log_lt_log (inv_pos.mpr hρ_pos) hw1
      rw [Real.log_inv, Real.log_exp] at this
      linarith
    · have := Real.log_lt_log hwpos hw2
      rw [Real.log_exp] at this
      linarith
  let A : Set ℂ := {w : ℂ | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let G : ℂ → Matrix (Fin m) (Fin m) ℂ :=
    fun w ↦ if w ∈ Complex.slitPlane then P (φ₁ w) else P (φ₂ w)
  have hG_eq1 : ∀ w ∈ A ∩ Complex.slitPlane, G w = P (φ₁ w) := fun w hw ↦ by
    dsimp only [G]; rw [ite_eq_left hw.2]
  have hG_eq2 : ∀ w ∈ A ∩ {z : ℂ | -z ∈ Complex.slitPlane}, G w = P (φ₂ w) := fun w hw ↦ by
    dsimp only [G]
    split_ifs with hslit
    · have hw0 : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hρ_pos).trans hw.1.1)
      exact hP_exp_eq (φ₁ w) (φ₂ w) (hφ₁_im w hw.1.1 hw.1.2) (hφ₂_im w hw.1.1 hw.1.2)
        (by rw [hφ₁_exp w hw0, hφ₂_exp w hw0])
    · rfl
  refine ⟨G, ?_, ?_, ?_⟩
  · intro w hw
    by_cases hslit : w ∈ Complex.slitPlane
    · let V₁ : Set ℂ := A ∩ Complex.slitPlane
      have hV₁_open : IsOpen V₁ := hA_open.inter Complex.isOpen_slitPlane
      have hφ₁_d : DifferentiableOn ℂ φ₁ V₁ :=
        (differentiableOn_const _).mul fun z hz ↦
          (Complex.differentiableAt_log hz.2).differentiableWithinAt
      have hmaps : MapsTo φ₁ V₁ {z : ℂ | |z.im| < R} := fun z hz ↦ hφ₁_im z hz.1.1 hz.1.2
      have hG_V₁ : DifferentiableOn ℂ G V₁ := (hP_diff.comp hφ₁_d hmaps).congr hG_eq1
      exact (hG_V₁.differentiableAt (hV₁_open.mem_nhds ⟨hw, hslit⟩)).differentiableWithinAt
    · have hneg_slit : -w ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hslit ⊢
        push Not at hslit
        have hw0 : w ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hρ_pos).trans hw.1)
        have hre_lt : w.re < 0 := lt_of_le_of_ne hslit.1 fun hre0 ↦
          hw0 (Complex.ext hre0 hslit.2)
        exact Or.inl (by simp; linarith)
      let V₂ : Set ℂ := A ∩ {z : ℂ | -z ∈ Complex.slitPlane}
      have hV₂_open : IsOpen V₂ := hA_open.inter (Complex.isOpen_slitPlane.preimage continuous_neg)
      have hlog_neg_d : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.log (-z)) V₂ := fun z hz ↦
        ((Complex.differentiableAt_log hz.2).comp z
          differentiableAt_id.neg).differentiableWithinAt
      have hφ₂_d : DifferentiableOn ℂ φ₂ V₂ :=
        (differentiableOn_const _).mul (hlog_neg_d.add (differentiableOn_const _))
      have hmaps : MapsTo φ₂ V₂ {z : ℂ | |z.im| < R} := fun z hz ↦ hφ₂_im z hz.1.1 hz.1.2
      have hG_V₂ : DifferentiableOn ℂ G V₂ := (hP_diff.comp hφ₂_d hmaps).congr hG_eq2
      exact (hG_V₂.differentiableAt (hV₂_open.mem_nhds ⟨hw, hneg_slit⟩)).differentiableWithinAt
  · intro w hw1 hw2
    dsimp only [G]
    split_ifs
    · exact hP_unit _ (hφ₁_im w hw1 hw2)
    · exact hP_unit _ (hφ₂_im w hw1 hw2)
  · intro z hz
    let w : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * z)
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have hwnorm : ‖w‖ = Real.exp (-2 * Real.pi * z.im) := by
      dsimp only [w]; rw [Complex.norm_exp]; congr 1; simp
    have hw1 : ρ⁻¹ < ‖w‖ := by
      rw [hwnorm, show ρ⁻¹ = Real.exp (-2 * Real.pi * R) by
        dsimp only [ρ]; rw [← Real.exp_neg]; congr 1; ring]
      exact Real.exp_lt_exp.mpr (by nlinarith [(abs_lt.mp hz).2, Real.pi_pos])
    have hw2 : ‖w‖ < ρ := by
      rw [hwnorm]
      exact Real.exp_lt_exp.mpr (by nlinarith [(abs_lt.mp hz).1, Real.pi_pos])
    dsimp only [G]
    split_ifs
    · exact hP_exp_eq (φ₁ w) z (hφ₁_im w hw1 hw2) hz (hφ₁_exp w hw0)
    · exact hP_exp_eq (φ₂ w) z (hφ₂_im w hw1 hw2) hz (hφ₂_exp w hw0)

/-! ### Main global entire fundamental matrix solution theorem -/

/-- **Global entire fundamental matrix solution**: for any entire pointwise-invertible matrix
function `F : ℂ → Matrix (Fin m) (Fin m) ℂ`, there exists an entire pointwise-invertible matrix
function `Y : ℂ → Matrix (Fin m) (Fin m) ℂ` solving `Y (z + 1) = F z * Y z` for all `z : ℂ`. -/
theorem exists_entire_fundamental_solution {m : ℕ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ} (hF_diff : Differentiable ℂ F)
    (hF_unit : ∀ z : ℂ, IsUnit (F z)) :
    ∃ Y : ℂ → Matrix (Fin m) (Fin m) ℂ,
      Differentiable ℂ Y ∧
      (∀ z : ℂ, IsUnit (Y z)) ∧
      (∀ z : ℂ, Y (z + 1) = F z * Y z) := by
  have hex_strip : ∀ n : ℕ, ∃ Y : ℂ → Matrix (Fin m) (Fin m) ℂ,
      DifferentiableOn ℂ Y {z : ℂ | |z.im| < (n : ℝ) + 2} ∧
      (∀ z : ℂ, |z.im| < (n : ℝ) + 2 → IsUnit (Y z)) ∧
      (∀ z : ℂ, |z.im| < (n : ℝ) + 2 → Y (z + 1) = F z * Y z) := fun n ↦
    exists_strip_fundamental_solution hF_diff hF_unit (by positivity)
  choose Ystrip hYstrip_d hYstrip_u hYstrip_eq using hex_strip
  let StepPred (n : ℕ) (Z : ℂ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
    DifferentiableOn ℂ Z {z : ℂ | |z.im| < (n : ℝ) + 2} ∧
    (∀ z : ℂ, |z.im| < (n : ℝ) + 2 → IsUnit (Z z)) ∧
    (∀ z : ℂ, |z.im| < (n : ℝ) + 2 → Z (z + 1) = F z * Z z)
  let e : ℂ → ℂ := fun z ↦ Complex.exp (2 * (Real.pi : ℂ) * I * z)
  have he_diff : Differentiable ℂ e :=
    Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)
  have he_per : ∀ z : ℂ, e (z + 1) = e z := fun z ↦ by
    dsimp only [e]; rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have he_norm : ∀ z : ℂ, ‖e z‖ = Real.exp (-2 * Real.pi * z.im) := fun z ↦ by
    dsimp only [e]; rw [Complex.norm_exp]; congr 1; simp
  have hstep : ∀ n : ℕ, ∀ Z, StepPred n Z →
      ∃ Z' : ℂ → Matrix (Fin m) (Fin m) ℂ,
        StepPred (n + 1) Z' ∧
        ∀ z ∈ ball (0 : ℂ) ((n : ℝ) + 1),
          ‖Z' z - Z z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
          ‖(Z' z)⁻¹ - (Z z)⁻¹‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    intro n Z ⟨hZ_d, hZ_u, hZ_eq⟩
    let Y1 := Ystrip (n + 1)
    let Sn : Set ℂ := {z : ℂ | |z.im| < (n : ℝ) + 2}
    let Sn1 : Set ℂ := {z : ℂ | |z.im| < ((n + 1 : ℕ) : ℝ) + 2}
    have hSn_sub : Sn ⊆ Sn1 := fun z hz ↦ by
      have hz' : |z.im| < (n : ℝ) + 2 := hz
      change |z.im| < ((n + 1 : ℕ) : ℝ) + 2
      push_cast; linarith
    have hY1_d_Sn : DifferentiableOn ℂ Y1 Sn := (hYstrip_d (n + 1)).mono hSn_sub
    have hY1_u_Sn : ∀ z ∈ Sn, IsUnit (Y1 z) := fun z hz ↦ hYstrip_u (n + 1) z (hSn_sub hz)
    let P : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ (Y1 z)⁻¹ * Z z
    have hP_d : DifferentiableOn ℂ P Sn :=
      (differentiableOn_matrix_inv hY1_d_Sn hY1_u_Sn).mul hZ_d
    have hP_u : ∀ z : ℂ, |z.im| < (n : ℝ) + 2 → IsUnit (P z) := fun z hz ↦ by
      have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hY1_u_Sn z hz)
      exact (Units.isUnit ⟨_, _, Matrix.nonsing_inv_mul _ hd, Matrix.mul_nonsing_inv _ hd⟩).mul
        (hZ_u z hz)
    have hP_per : ∀ z : ℂ, |z.im| < (n : ℝ) + 2 → P (z + 1) = P z := fun z hz ↦ by
      dsimp only [P, Y1]
      rw [hYstrip_eq (n + 1) z (hSn_sub hz), hZ_eq z hz,
        inv_mul_eq_of_unit (hF_unit z) (hY1_u_Sn z hz), Matrix.mul_assoc,
        ← Matrix.mul_assoc (F z)⁻¹,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hF_unit z)),
        Matrix.one_mul]
    let r₂ : ℝ := Real.exp (2 * Real.pi * ((n : ℝ) + 2))
    let r₁ : ℝ := r₂⁻¹
    let s₂ : ℝ := Real.exp (2 * Real.pi * ((n : ℝ) + 1))
    let s₁ : ℝ := s₂⁻¹
    have hr₂_pos : 0 < r₂ := Real.exp_pos _
    have hs₂_pos : 0 < s₂ := Real.exp_pos _
    have hs₂_gt1 : 1 < s₂ := Real.one_lt_exp_iff.mpr (by positivity)
    have hs₂_lt_r₂ : s₂ < r₂ := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
    have hr₁_pos : 0 < r₁ := inv_pos.mpr hr₂_pos
    have hr₁_lt_s₁ : r₁ < s₁ := inv_strictAnti₀ hs₂_pos hs₂_lt_r₂
    have hs₁_le_s₂ : s₁ ≤ s₂ := (inv_lt_one_of_one_lt₀ hs₂_gt1).le.trans hs₂_gt1.le
    obtain ⟨G, hG_d, hG_u, hG_eq⟩ :=
      exists_annulus_descend_of_periodic hP_d hP_u hP_per
    let K_cb : Set ℂ := closedBall (0 : ℂ) ((n : ℝ) + 1)
    have hKcb_Sn : K_cb ⊆ Sn := fun z hz ↦ by
      have h1 : ‖z‖ ≤ (n : ℝ) + 1 := mem_closedBall_zero_iff.mp hz
      exact (Complex.abs_im_le_norm z).trans_lt (by linarith)
    let K_ann : Set ℂ := {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}
    have hKann_cpt : IsCompact K_ann := by
      have heq : K_ann = closedBall (0 : ℂ) s₂ ∩ {w : ℂ | s₁ ≤ ‖w‖} := by
        ext w; simp [K_ann, and_comm]
      rw [heq]
      exact (isCompact_closedBall (0 : ℂ) s₂).inter_right
        (isClosed_le continuous_const continuous_norm)
    have hKann_A : K_ann ⊆ {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun w hw ↦
      ⟨hr₁_lt_s₁.trans_le hw.1, hw.2.trans_lt hs₂_lt_r₂⟩
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)).exists_bound_of_continuousOn
      (hY1_d_Sn.continuousOn.mono hKcb_Sn)
    obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)).exists_bound_of_continuousOn
      ((continuousOn_matrix_inv hY1_d_Sn.continuousOn hY1_u_Sn).mono hKcb_Sn)
    obtain ⟨M3, hM3⟩ := hKann_cpt.exists_bound_of_continuousOn
      ((continuousOn_matrix_inv hG_d.continuousOn fun w hw ↦ hG_u w hw.1 hw.2).mono hKann_A)
    let M : ℝ := max 1 (max M1 (max M2 M3))
    have hM_ge1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
    have hY1_le : ∀ z ∈ K_cb, ‖Y1 z‖ ≤ M := fun z hz ↦
      (hM1 z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hY1i_le : ∀ z ∈ K_cb, ‖(Y1 z)⁻¹‖ ≤ M := fun z hz ↦
      (hM2 z hz).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    have hGi_le : ∀ w ∈ K_ann, ‖(G w)⁻¹‖ ≤ M := fun w hw ↦
      (hM3 w hw).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    let η : ℝ := min (1 / (2 * M)) (((1 / 2 : ℝ) ^ (n + 1)) / (2 * M ^ 3))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨H, hH_d, hH_u, hH_lt⟩ :=
      exists_puncturedPlane_isUnit_approx_on_annulus hr₁_pos hr₁_lt_s₁ hs₁_le_s₂ hs₂_lt_r₂ hη_pos
        hG_d hG_u
    let Z' : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Y1 z * H (e z)
    refine ⟨Z', ⟨?_, ?_, ?_⟩, ?_⟩
    · have hHe_d : DifferentiableOn ℂ (fun z ↦ H (e z)) Sn1 :=
        hH_d.comp he_diff.differentiableOn fun z _ ↦ Complex.exp_ne_zero _
      exact (hYstrip_d (n + 1)).mul hHe_d
    · intro z hz
      exact (hYstrip_u (n + 1) z hz).mul (hH_u (e z) (Complex.exp_ne_zero _))
    · intro z hz
      dsimp only [Z', Y1]
      rw [hYstrip_eq (n + 1) z hz, he_per z, Matrix.mul_assoc]
    · intro z hz_ball
      have hz_cb : z ∈ K_cb := ball_subset_closedBall hz_ball
      have hz_Sn : z ∈ Sn := hKcb_Sn hz_cb
      have hzim_le : |z.im| ≤ (n : ℝ) + 1 :=
        (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.mp hz_cb)
      have hez_ann : e z ∈ K_ann := by
        refine ⟨?_, ?_⟩
        · rw [he_norm, show s₁ = Real.exp (-2 * Real.pi * ((n : ℝ) + 1)) by
            dsimp only [s₁, s₂]; rw [← Real.exp_neg]; congr 1; ring]
          exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hzim_le).2, Real.pi_pos])
        · rw [he_norm]
          exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hzim_le).1, Real.pi_pos])
      have hY1G_eq : Y1 z * G (e z) = Z z := by
        rw [hG_eq z hz_Sn]
        dsimp only [P]
        rw [← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hY1_u_Sn z hz_Sn)),
          Matrix.one_mul]
      have hHG_lt : ‖H (e z) - G (e z)‖ < η := hH_lt (e z) hez_ann.1 hez_ann.2
      have hη1 : η ≤ 1 / (2 * M) := min_le_left _ _
      have hη2 : η ≤ ((1 / 2 : ℝ) ^ (n + 1)) / (2 * M ^ 3) := min_le_right _ _
      refine ⟨?_, ?_⟩
      · have hdiff : Z' z - Z z = Y1 z * (H (e z) - G (e z)) := by
          dsimp only [Z']; rw [← hY1G_eq, mul_sub]
        rw [hdiff]
        have hM_le_2M3 : M ≤ 2 * M ^ 3 := by
          have hM2 : 1 ≤ M ^ 2 := by nlinarith
          nlinarith
        calc ‖Y1 z * (H (e z) - G (e z))‖ ≤ ‖Y1 z‖ * ‖H (e z) - G (e z)‖ := norm_mul_le _ _
          _ ≤ M * η := mul_le_mul (hY1_le z hz_cb) hHG_lt.le (norm_nonneg _) hM_pos.le
          _ ≤ (2 * M ^ 3) * (((1 / 2 : ℝ) ^ (n + 1)) / (2 * M ^ 3)) :=
              mul_le_mul hM_le_2M3 hη2 hη_pos.le (by positivity)
          _ = (1 / 2 : ℝ) ^ (n + 1) := mul_div_cancel₀ _ (by positivity)
      · have hG_u_ez : IsUnit (G (e z)) := hG_u (e z) (hKann_A hez_ann).1 (hKann_A hez_ann).2
        have hH_u_ez : IsUnit (H (e z)) := hH_u (e z) (Complex.exp_ne_zero _)
        have hZ'_inv : (Z' z)⁻¹ = (H (e z))⁻¹ * (Y1 z)⁻¹ :=
          inv_mul_eq_of_unit (hY1_u_Sn z hz_Sn) hH_u_ez
        have hZ_inv : (Z z)⁻¹ = (G (e z))⁻¹ * (Y1 z)⁻¹ := by
          rw [← hY1G_eq]
          exact inv_mul_eq_of_unit (hY1_u_Sn z hz_Sn) hG_u_ez
        rw [hZ'_inv, hZ_inv, ← sub_mul]
        have hinv_diff : ‖(H (e z))⁻¹ - (G (e z))⁻¹‖ ≤ 2 * M ^ 2 * ‖H (e z) - G (e z)‖ :=
          norm_inv_sub_inv_le hG_u_ez hH_u_ez hM_pos (hGi_le (e z) hez_ann)
            (hHG_lt.le.trans hη1)
        calc ‖((H (e z))⁻¹ - (G (e z))⁻¹) * (Y1 z)⁻¹‖
            ≤ ‖(H (e z))⁻¹ - (G (e z))⁻¹‖ * ‖(Y1 z)⁻¹‖ := norm_mul_le _ _
          _ ≤ (2 * M ^ 2 * η) * M := by
              have h1 : ‖(H (e z))⁻¹ - (G (e z))⁻¹‖ ≤ 2 * M ^ 2 * η :=
                hinv_diff.trans (mul_le_mul_of_nonneg_left hHG_lt.le (by positivity))
              exact mul_le_mul h1 (hY1i_le z hz_cb) (norm_nonneg _) (by positivity)
          _ = (2 * M ^ 3) * η := by ring
          _ ≤ (2 * M ^ 3) * (((1 / 2 : ℝ) ^ (n + 1)) / (2 * M ^ 3)) :=
              mul_le_mul_of_nonneg_left hη2 (by positivity)
          _ = (1 / 2 : ℝ) ^ (n + 1) := mul_div_cancel₀ _ (by positivity)
  let seq : ∀ n : ℕ, { Z // StepPred n Z } :=
    Nat.rec ⟨Ystrip 0, hYstrip_d 0, hYstrip_u 0, hYstrip_eq 0⟩ fun n prev ↦
      ⟨Classical.choose (hstep n prev.1 prev.2),
        (Classical.choose_spec (hstep n prev.1 prev.2)).1⟩
  have hseq_diff : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) ((n : ℝ) + 1),
      ‖(seq (n + 1)).1 z - (seq n).1 z‖ ≤ (1 / 2 : ℝ) ^ (n + 1) ∧
      ‖((seq (n + 1)).1 z)⁻¹ - ((seq n).1 z)⁻¹‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2
  have hex_ball : ∀ N : ℕ, ∃ (L Li : ℂ → Matrix (Fin m) (Fin m) ℂ),
      DifferentiableOn ℂ L (ball (0 : ℂ) ((N : ℝ) + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) ((N : ℝ) + 1),
        Tendsto (fun k : ℕ ↦ (seq (N + k)).1 z) atTop (𝓝 (L z)) ∧
        Tendsto (fun k : ℕ ↦ ((seq (N + k)).1 z)⁻¹) atTop (𝓝 (Li z))) := fun N ↦ by
    have hsub : ∀ k : ℕ, ball (0 : ℂ) ((N : ℝ) + 1) ⊆
        {z : ℂ | |z.im| < ((N + k : ℕ) : ℝ) + 2} := fun k z hz ↦ by
      have h1 : ‖z‖ < (N : ℝ) + 1 := mem_ball_zero_iff.mp hz
      have h2 := Complex.abs_im_le_norm z
      change |z.im| < ((N + k : ℕ) : ℝ) + 2
      push_cast; linarith
    have hpow_le : ∀ k : ℕ, (1 / 2 : ℝ) ^ (N + k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hball_sub : ∀ k : ℕ, ball (0 : ℂ) ((N : ℝ) + 1) ⊆
        ball (0 : ℂ) (((N + k : ℕ) : ℝ) + 1) := fun k ↦
      ball_subset_ball (by push_cast; linarith)
    obtain ⟨L, hL_d, _, hL_t⟩ := exists_differentiableOn_of_norm_step_le isOpen_ball
      (fun k ↦ (seq (N + k)).2.1.mono (hsub k))
      (fun k z hz ↦ ((hseq_diff (N + k) z (hball_sub k hz)).1).trans (hpow_le k))
    obtain ⟨Li, _, _, hLi_t⟩ := exists_differentiableOn_of_norm_step_le isOpen_ball
      (fun k ↦ differentiableOn_matrix_inv ((seq (N + k)).2.1.mono (hsub k))
        (fun z hz ↦ (seq (N + k)).2.2.1 z (hsub k hz)))
      (fun k z hz ↦ ((hseq_diff (N + k) z (hball_sub k hz)).2).trans (hpow_le k))
    exact ⟨L, Li, hL_d, fun z hz ↦ ⟨hL_t z hz, hLi_t z hz⟩⟩
  choose L Li hL_d hL_t using hex_ball
  let Y : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ L ⌊‖z‖⌋₊ z
  let Yi : ℂ → Matrix (Fin m) (Fin m) ℂ := fun z ↦ Li ⌊‖z‖⌋₊ z
  have hz_mem_floor : ∀ z : ℂ, z ∈ ball (0 : ℂ) ((⌊‖z‖⌋₊ : ℝ) + 1) := fun z ↦ by
    rw [mem_ball_zero_iff]; exact Nat.lt_floor_add_one ‖z‖
  have hY_tendsto : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ (seq n).1 z) atTop (𝓝 (Y z)) := fun z ↦ by
    refine (tendsto_add_atTop_iff_nat ⌊‖z‖⌋₊).mp ?_
    have hfn : (fun n : ℕ ↦ (seq (n + ⌊‖z‖⌋₊)).1 z) = (fun k : ℕ ↦ (seq (⌊‖z‖⌋₊ + k)).1 z) :=
      funext fun k ↦ by rw [Nat.add_comm]
    rw [hfn]
    exact (hL_t ⌊‖z‖⌋₊ z (hz_mem_floor z)).1
  have hYi_tendsto : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ ((seq n).1 z)⁻¹) atTop (𝓝 (Yi z)) := fun z ↦ by
    refine (tendsto_add_atTop_iff_nat ⌊‖z‖⌋₊).mp ?_
    have hfn : (fun n : ℕ ↦ ((seq (n + ⌊‖z‖⌋₊)).1 z)⁻¹) =
        (fun k : ℕ ↦ ((seq (⌊‖z‖⌋₊ + k)).1 z)⁻¹) := funext fun k ↦ by rw [Nat.add_comm]
    rw [hfn]
    exact (hL_t ⌊‖z‖⌋₊ z (hz_mem_floor z)).2
  have hY_eq_L : ∀ N : ℕ, ∀ z ∈ ball (0 : ℂ) ((N : ℝ) + 1), Y z = L N z := fun N z hz ↦ by
    have hfn : (fun k : ℕ ↦ (seq (N + k)).1 z) = (fun n : ℕ ↦ (seq (n + N)).1 z) :=
      funext fun k ↦ by rw [Nat.add_comm]
    have h1 : Tendsto (fun k : ℕ ↦ (seq (N + k)).1 z) atTop (𝓝 (Y z)) := by
      rw [hfn]
      exact (tendsto_add_atTop_iff_nat N).mpr (hY_tendsto z)
    exact tendsto_nhds_unique h1 (hL_t N z hz).1
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro z₀
    let N : ℕ := ⌊‖z₀‖⌋₊
    have hd : DifferentiableOn ℂ Y (ball (0 : ℂ) ((N : ℝ) + 1)) :=
      (hL_d N).congr (hY_eq_L N)
    exact hd.differentiableAt (isOpen_ball.mem_nhds (hz_mem_floor z₀))
  · intro z
    let N : ℕ := ⌊‖z‖⌋₊
    have hev1 : ∀ᶠ n : ℕ in atTop, (seq n).1 z * ((seq n).1 z)⁻¹ = 1 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hzim : |z.im| < (n : ℝ) + 2 := by
        have h1 : ‖z‖ < (N : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Complex.abs_im_le_norm z]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ((seq n).2.2.1 z hzim))
    have hev2 : ∀ᶠ n : ℕ in atTop, ((seq n).1 z)⁻¹ * (seq n).1 z = 1 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hzim : |z.im| < (n : ℝ) + 2 := by
        have h1 : ‖z‖ < (N : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Complex.abs_im_le_norm z]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp ((seq n).2.2.1 z hzim))
    have h1 : Y z * Yi z = 1 :=
      tendsto_nhds_unique ((hY_tendsto z).mul (hYi_tendsto z))
        (tendsto_const_nhds.congr' (hev1.mono fun _ h ↦ h.symm))
    have h2 : Yi z * Y z = 1 :=
      tendsto_nhds_unique ((hYi_tendsto z).mul (hY_tendsto z))
        (tendsto_const_nhds.congr' (hev2.mono fun _ h ↦ h.symm))
    exact Units.isUnit ⟨Y z, Yi z, h1, h2⟩
  · intro z
    let N : ℕ := ⌊‖z‖⌋₊
    have hev : ∀ᶠ n : ℕ in atTop, (seq n).1 (z + 1) = F z * (seq n).1 z := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hzim : |z.im| < (n : ℝ) + 2 := by
        have h1 : ‖z‖ < (N : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
        have h2 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Complex.abs_im_le_norm z]
      exact (seq n).2.2.2 z hzim
    exact tendsto_nhds_unique (hY_tendsto (z + 1))
      ((tendsto_const_nhds.mul (hY_tendsto z)).congr' (hev.mono fun _ h ↦ h.symm))

/-- Entrywise form of `exists_entire_fundamental_solution`, avoiding any matrix operator-norm
topology dependency in downstream callers. -/
theorem exists_entrywise_entire_fundamental_solution {m : ℕ}
    {F : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (hF_diff : ∀ i j, Differentiable ℂ (fun z ↦ F z i j))
    (hF_unit : ∀ z : ℂ, IsUnit (F z)) :
    ∃ Y : ℂ → Matrix (Fin m) (Fin m) ℂ,
      (∀ i j, Differentiable ℂ (fun z ↦ Y z i j)) ∧
      (∀ i j, Differentiable ℂ (fun z ↦ (Y z)⁻¹ i j)) ∧
      (∀ z : ℂ, IsUnit (Y z)) ∧
      (∀ z : ℂ, Y (z + 1) = F z * Y z) := by
  obtain ⟨Y, hY_diff, hY_unit, hY_eq⟩ :=
    exists_entire_fundamental_solution (differentiable_matrix_iff.mpr hF_diff) hF_unit
  have hYi_diff : Differentiable ℂ (fun z ↦ (Y z)⁻¹) := by
    rw [← differentiableOn_univ]
    exact differentiableOn_matrix_inv hY_diff.differentiableOn fun z _ ↦ hY_unit z
  exact ⟨Y, differentiable_matrix_iff.mp hY_diff, differentiable_matrix_iff.mp hYi_diff,
    hY_unit, hY_eq⟩

end TauCeti.RiemannSurface.MeromorphicFunction
