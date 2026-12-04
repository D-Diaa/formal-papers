/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockImMoment

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Higher-Moment Bounds for the Localized Block Resolvent via Complex Loop Equation

Proves symbolic `(m + 1)`-th moment bounds on the localized block Stieltjes imaginary part
`locX N K E_z δ z` under the conditional GOE block Gibbs measure `goeCondBlockMeasure ha hN y`
for any `y ∈ extWeylChamber N a K`, localization scale `δ > 0`, wall scale `Δ₀ > 0`, and
spectral parameter `z` with `z.re = E_z`, `0 < z.im`, and exterior separation
`3 * δ ≤ |y r - E_z|`, combining `BlockComplexIBP.setIntegral_mul_neg_blockDivRig_complex`,
`LocalizedBlock.setIntegral_abs_wallDiv_le`, and
`BlockImMoment.neg_two_div_sq_mul_blockDiv0Complex_eq` under standard Lean axioms.

## Main definitions

- `PaperLib.Probability.RandomMatrixUniversality.locF`: rational complex loop-equation test
  function `locX(u)^m / (locB(u) + locM(u))`.
- `PaperLib.Probability.RandomMatrixUniversality.dLocF`: explicit coordinate partial derivatives
  of `locF`.

## Main results

- `PaperLib.Probability.RandomMatrixUniversality.locB_add_locM_ne_zero`,
  `PaperLib.Probability.RandomMatrixUniversality.continuous_locB_add_locM`,
  `PaperLib.Probability.RandomMatrixUniversality.continuous_locX`,
  `PaperLib.Probability.RandomMatrixUniversality.continuous_locF`,
  `PaperLib.Probability.RandomMatrixUniversality.continuous_dLocF`,
  `PaperLib.Probability.RandomMatrixUniversality.hasDerivAt_locF_update`:
  regularity and coordinate differentiability of `locF`.
- `PaperLib.Probability.RandomMatrixUniversality.norm_dLocF_mul_locPhi_sum_le`,
  `PaperLib.Probability.RandomMatrixUniversality.norm_locF_mul_locCRem_le`:
  symbolic pointwise gradient and loop-equation remainder estimates.
- `PaperLib.Probability.RandomMatrixUniversality.locX_pow_integral_le`:
  symbolic `(m + 1)`-th moment bound for `locX` under `goeCondBlockMeasure`.

## References

- P. Bourgade, L. Erdős, H.-T. Yau, *Universality of general β-ensembles*, Duke Math. J. 163
  (2014), 1127–1190, DOI: 10.1215/00127094-2649752.
- L. Erdős, H.-T. Yau, *Gap universality of generalized Wigner and β-ensembles*, J. Eur. Math.
  Soc. 17 (2015), 1927–2036, DOI: 10.4171/jems/548.
- L. Erdős, H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes 28,
  AMS, 2017, DOI: 10.1090/cln/028.
-/

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

namespace PaperLib.Probability.RandomMatrixUniversality

/-! ### 1. Complex loop-equation test function `locF` and its derivatives -/

section

private lemma continuous_locM {N K : ℕ} {E_z δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (locM N K E_z δ z) := by
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  rw [funext (locM_def N K E_z δ z)]
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    (Complex.continuous_ofReal.comp ((continuous_locBump hδ.ne').comp (continuous_apply j))).div
      ((Complex.continuous_ofReal.comp (continuous_apply j)).sub continuous_const)
      (fun u ↦ hne (u j)))

end

public section

/-- Test function `F(u) = locX(u)^m / (locB(u) + locM(u))` for complex loop-equation bounds. -/
def locF (m N K : ℕ) (E_z δ : ℝ) (z m_ext : ℂ) (u : Fin K → ℝ) : ℂ :=
  ((locX N K E_z δ z u : ℝ) ^ m : ℂ) /
    (locB N K E_z δ z m_ext u + locM N K E_z δ z u)

/-- Partial derivative of `locF` in coordinate `k : Fin K`. -/
def dLocF (m N K : ℕ) (E_z δ : ℝ) (z m_ext : ℂ) (k : Fin K) (u : Fin K → ℝ) : ℂ :=
  let D : ℂ := locB N K E_z δ z m_ext u + locM N K E_z δ z u
  let dX : ℝ := (N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im
  let dD : ℂ := -(((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) -
    (N : ℂ)⁻¹ * ((1 : ℂ) / ((u k : ℂ) - z) ^ 2)
  (((m : ℝ) * (locX N K E_z δ z u) ^ (m - 1) * dX : ℝ) : ℂ) / D -
    ((locX N K E_z δ z u : ℝ) ^ m : ℂ) * dD / D ^ 2

/-- Nonvanishing of `locB + locM` whenever `1 ≤ N`, `0 < z.im`, and `m_ext.im ≤ 0`. -/
theorem locB_add_locM_ne_zero {N K : ℕ} (hN : 1 ≤ N) {E_z δ : ℝ} {z m_ext : ℂ}
    (hz : 0 < z.im) (hm_ext : m_ext.im ≤ 0) (u : Fin K → ℝ) :
    locB N K E_z δ z m_ext u + locM N K E_z δ z u ≠ 0 := by
  intro h0
  have hnorm := norm_locB_add_locM_ge (N := N) (K := K) (E_z := E_z) (δ := δ) hN hz hm_ext u
  have hpos : 0 < locX N K E_z δ z u + z.im :=
    add_pos_of_nonneg_of_pos (locX_nonneg hz.le u) hz
  rw [h0, norm_zero] at hnorm
  linarith

/-- Continuity of `u ↦ locB u + locM u` for `0 < δ` and `0 < z.im`. -/
theorem continuous_locB_add_locM {N K : ℕ} {E_z δ : ℝ} (hδ : 0 < δ) {z m_ext : ℂ}
    (hz : 0 < z.im) : Continuous (fun u : Fin K → ℝ ↦
      locB N K E_z δ z m_ext u + locM N K E_z δ z u) := by
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have hinv : Continuous (invDiff E_z δ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_invDiff hδ t).continuousAt
  have hb0 : Continuous (fun u : Fin K → ℝ ↦ ((2 * locB0 N K E_z δ u : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
    rw [funext (locB0_def N K E_z δ)]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hinv.comp (continuous_apply i))
  have hsum : Continuous (fun u : Fin K → ℝ ↦ locMTail N K E_z δ z u + locM N K E_z δ z u) := by
    have heq : (fun u : Fin K → ℝ ↦ locMTail N K E_z δ z u + locM N K E_z δ z u) =
        fun u ↦ (N : ℂ)⁻¹ * ∑ j : Fin K, (1 : ℂ) / ((u j : ℂ) - z) := by
      funext u; rw [locMTail_def, locM_def, ← mul_add, ← Finset.sum_add_distrib]
      refine congrArg ((N : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_); push_cast; ring
    rw [heq]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
      continuous_const.div ((Complex.continuous_ofReal.comp (continuous_apply j)).sub
        continuous_const) (fun u ↦ hne (u j)))
  rw [show (fun u : Fin K → ℝ ↦ locB N K E_z δ z m_ext u + locM N K E_z δ z u) =
      fun u ↦ (z - 2 * m_ext) - ((2 * locB0 N K E_z δ u : ℝ) : ℂ) +
        (locMTail N K E_z δ z u + locM N K E_z δ z u) from funext fun u ↦ by rw [locB_def]; ring]
  exact ((continuous_const.sub hb0).add hsum)

/-- Continuity of `locX` for `0 < δ` and `0 < z.im`. -/
theorem continuous_locX {N K : ℕ} {E_z δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (locX N K E_z δ z) :=
  Complex.continuous_im.comp (continuous_locM hδ hz)

/-- Continuity of `locF` whenever `1 ≤ N`, `0 < δ`, `0 < z.im`, and `m_ext.im ≤ 0`. -/
theorem continuous_locF {m N K : ℕ} (hN : 1 ≤ N) {E_z δ : ℝ} (hδ : 0 < δ) {z m_ext : ℂ}
    (hz : 0 < z.im) (hm_ext : m_ext.im ≤ 0) :
    Continuous (locF m N K E_z δ z m_ext) := by
  change Continuous fun u ↦ ((locX N K E_z δ z u : ℂ) ^ m) /
    (locB N K E_z δ z m_ext u + locM N K E_z δ z u)
  exact ((Complex.continuous_ofReal.comp (continuous_locX hδ hz)).pow m).div
    (continuous_locB_add_locM hδ hz) (locB_add_locM_ne_zero hN hz hm_ext)

/-- Continuity of `dLocF · · · k` whenever `1 ≤ N`, `0 < δ`, `0 < z.im`, and `m_ext.im ≤ 0`. -/
theorem continuous_dLocF {m N K : ℕ} (hN : 1 ≤ N) {E_z δ : ℝ} (hδ : 0 < δ) {z m_ext : ℂ}
    (hz : 0 < z.im) (hm_ext : m_ext.im ≤ 0) (k : Fin K) :
    Continuous (dLocF m N K E_z δ z m_ext k) := by
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have hD := continuous_locB_add_locM (N := N) (K := K) (E_z := E_z) (m_ext := m_ext) hδ hz
  have hD_ne := locB_add_locM_ne_zero (N := N) (K := K) (E_z := E_z) (δ := δ) hN hz hm_ext
  have hX := continuous_locX (N := N) (K := K) (E_z := E_z) hδ hz
  have hdX : Continuous (fun u : Fin K → ℝ ↦ (N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im) :=
    continuous_const.mul ((Complex.continuous_im.comp (continuous_locPhiDeriv hδ hz)).comp
      (continuous_apply k))
  have hdD : Continuous (fun u : Fin K → ℝ ↦
      -(((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) -
        (N : ℂ)⁻¹ * ((1 : ℂ) / ((u k : ℂ) - z) ^ 2)) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_invDiffDeriv hδ).comp (continuous_apply k)))).neg.sub
      (continuous_const.mul (continuous_const.div
        (((Complex.continuous_ofReal.comp (continuous_apply k)).sub continuous_const).pow 2)
        (fun u ↦ pow_ne_zero 2 (hne (u k)))))
  have hnum1 : Continuous (fun u : Fin K → ℝ ↦ (((m : ℝ) * (locX N K E_z δ z u) ^ (m - 1) *
      ((N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul (hX.pow (m - 1))).mul hdX)
  have hnum2 : Continuous (fun u : Fin K → ℝ ↦ ((locX N K E_z δ z u : ℂ) ^ m) *
      (-(((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) -
        (N : ℂ)⁻¹ * ((1 : ℂ) / ((u k : ℂ) - z) ^ 2))) :=
    ((Complex.continuous_ofReal.comp hX).pow m).mul hdD
  change Continuous fun u ↦ _ / _ - _ / _
  exact (hnum1.div hD hD_ne).sub (hnum2.div (hD.pow 2) fun u ↦ pow_ne_zero 2 (hD_ne u))

/-- Coordinatewise derivative of `locF` in coordinate `k : Fin K`. -/
theorem hasDerivAt_locF_update {m N K : ℕ} (hN : 1 ≤ N) {E_z δ : ℝ}
    (hδ : 0 < δ) {z m_ext : ℂ} (hz : 0 < z.im) (hm_ext : m_ext.im ≤ 0)
    (u : Fin K → ℝ) (k : Fin K) :
    HasDerivAt (fun s : ℝ ↦ locF m N K E_z δ z m_ext (Function.update u k s))
      (dLocF m N K E_z δ z m_ext k u) (u k) := by
  have hM := hasDerivAt_locM_update (N := N) (K := K) (E_z := E_z) hδ hz u k
  have hB := hasDerivAt_locB_update (N := N) (K := K) (E_z := E_z) (m_ext := m_ext) hδ hz u k
  have hD : HasDerivAt
      (fun s : ℝ ↦ locB N K E_z δ z m_ext (Function.update u k s) +
        locM N K E_z δ z (Function.update u k s))
      (-(((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) -
        (N : ℂ)⁻¹ * ((1 : ℂ) / ((u k : ℂ) - z) ^ 2)) (u k) :=
    (hB.add hM).congr_deriv (by ring)
  have hX : HasDerivAt (fun s : ℝ ↦ locX N K E_z δ z (Function.update u k s))
      ((N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im) (u k) := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (u k) hM).congr_deriv ?_
    simp only [Complex.imCLM_apply]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im]; simp
  have hXm : HasDerivAt (fun s : ℝ ↦ ((locX N K E_z δ z (Function.update u k s) : ℂ) ^ m))
      (((m : ℝ) * (locX N K E_z δ z u) ^ (m - 1) *
        ((N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im) : ℝ) : ℂ) (u k) := by
    have hC : HasDerivAt
        (fun s : ℝ ↦ ((locX N K E_z δ z (Function.update u k s) ^ m : ℝ) : ℂ))
        (((m : ℝ) * (locX N K E_z δ z u) ^ (m - 1) *
          ((N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im) : ℝ) : ℂ) (u k) := by
      refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (u k) (hX.pow m)).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply, Function.update_eq_self, mul_assoc]
    simpa only [Complex.ofReal_pow] using hC
  have hne := locB_add_locM_ne_zero (N := N) (K := K) (E_z := E_z) (δ := δ)
    (m_ext := m_ext) hN hz hm_ext u
  refine (hXm.div hD (by simpa [Function.update_eq_self] using hne)).congr_deriv ?_
  dsimp only [dLocF]; rw [Function.update_eq_self]; field_simp [hne]

/-! ### 2. Pointwise gradient and remainder estimates for `locF` -/

/-- Symbolic pointwise bound on `(2 / N^2) * ∑_k dLocF_k(u) * locPhi(u_k)` for `m ≥ 2`. -/
theorem norm_dLocF_mul_locPhi_sum_le {m N K : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m)
    {E_z δ : ℝ} (hδ : 0 < δ) {z m_ext : ℂ}
    (hz_re : z.re = E_z) (hz_im : 0 < z.im)
    (hm_ext : m_ext.im ≤ 0) (u : Fin K → ℝ) :
    ‖(2 / (N : ℂ) ^ 2) * ∑ k : Fin K, dLocF m N K E_z δ z m_ext k u *
        locPhi E_z δ z (u k)‖ ≤
      ((4 * (m : ℝ) + 6) * ((K : ℝ) / ((N : ℝ) ^ 3 * δ ^ 3))) *
        (locX N K E_z δ z u) ^ (m - 2) +
        (2 * ((m : ℝ) + 1) * ((N : ℝ) * z.im) ^ (-2 : ℤ)) *
          (locX N K E_z δ z u) ^ (m - 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set X : ℝ := locX N K E_z δ z u
  set D : ℂ := locB N K E_z δ z m_ext u + locM N K E_z δ z u
  have hX_nn : 0 ≤ X := locX_nonneg hz_im.le u
  have hD_ge : X + z.im ≤ ‖D‖ := norm_locB_add_locM_ge hN hz_im hm_ext u
  have hD_pos : 0 < ‖D‖ := lt_of_lt_of_le (by linarith) hD_ge
  have hX_le_D : X ≤ ‖D‖ := by linarith
  have hXm1_div_D : X ^ (m - 1) / ‖D‖ ≤ X ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ,
      show X ^ (m - 2) * X / ‖D‖ = X ^ (m - 2) * (X / ‖D‖) by ring]
    exact mul_le_of_le_one_right (pow_nonneg hX_nn _) ((div_le_one hD_pos).mpr hX_le_D)
  have hXm_div_Dsq : X ^ m / ‖D‖ ^ 2 ≤ X ^ (m - 2) := by
    rw [show m = (m - 2) + 2 by omega, pow_add,
      show X ^ (m - 2) * X ^ 2 / ‖D‖ ^ 2 = X ^ (m - 2) * (X / ‖D‖) ^ 2 by ring]
    exact mul_le_of_le_one_right (pow_nonneg hX_nn _)
      (pow_le_one₀ (by positivity) ((div_le_one hD_pos).mpr hX_le_D))
  have hsum_phi2 : ∑ k : Fin K, locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3 ≤
      (N : ℝ) / z.im ^ 2 * X := by
    have hpt : ∀ k : Fin K, locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3 ≤
        (1 / z.im ^ 2) * (locBump E_z δ (u k) * (z.im / ((u k - z.re) ^ 2 + z.im ^ 2))) :=
      fun k ↦ by
      have hden_eq : ‖(u k : ℂ) - z‖ ^ 2 = (u k - z.re) ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hzim_le : z.im ≤ ‖(u k : ℂ) - z‖ :=
        (by simp [abs_of_nonneg hz_im.le] : |((u k : ℂ) - z).im| = z.im) ▸
          Complex.abs_im_le_norm _
      rw [show ‖(u k : ℂ) - z‖ ^ 3 = ‖(u k : ℂ) - z‖ * ‖(u k : ℂ) - z‖ ^ 2 by ring, hden_eq]
      calc locBump E_z δ (u k) / (‖(u k : ℂ) - z‖ * ((u k - z.re) ^ 2 + z.im ^ 2))
          ≤ locBump E_z δ (u k) / (z.im * ((u k - z.re) ^ 2 + z.im ^ 2)) :=
            div_le_div_of_nonneg_left (locBump_nonneg _ _ _) (by positivity)
              (mul_le_mul_of_nonneg_right hzim_le (by positivity))
        _ = (1 / z.im ^ 2) * (locBump E_z δ (u k) * (z.im / ((u k - z.re) ^ 2 + z.im ^ 2))) := by
            field_simp [hz_im.ne']
    calc ∑ k : Fin K, locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3
        ≤ ∑ k : Fin K, (1 / z.im ^ 2) *
            (locBump E_z δ (u k) * (z.im / ((u k - z.re) ^ 2 + z.im ^ 2))) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = (N : ℝ) / z.im ^ 2 * X := by
          rw [← Finset.mul_sum]; dsimp only [X]; rw [locX_eq_sum]
          field_simp [hN_pos.ne', hz_im.ne']
  have hsum_bump : ∑ k : Fin K,
        |locBumpDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2 ≤
      2 * (K : ℝ) / δ ^ 3 := by
    have hpt : ∀ k : Fin K,
        |locBumpDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2 ≤
          2 / δ ^ 3 := fun k ↦ by
      by_cases hk : |u k - E_z| ≤ δ
      · rw [locBumpDeriv_eq_zero_of_abs_le hδ hk, abs_zero, zero_mul, zero_div]; positivity
      · push Not at hk
        have hden : δ ≤ ‖(u k : ℂ) - z‖ :=
          hk.le.trans ((by simp [hz_re] : |((u k : ℂ) - z).re| = |u k - E_z|) ▸
            Complex.abs_re_le_norm _)
        calc |locBumpDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2
            ≤ (2 / δ) * 1 / δ ^ 2 := div_le_div₀ (by positivity)
              (mul_le_mul (abs_locBumpDeriv_le hδ) (locBump_le_one _ _ _)
                (locBump_nonneg _ _ _) (by positivity))
              (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le hden 2)
          _ = 2 / δ ^ 3 := by ring
    exact (Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq <| by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hsum_inv : ∑ k : Fin K,
        |invDiffDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ≤
      3 * (K : ℝ) / δ ^ 3 := by
    have hpt : ∀ k : Fin K,
        |invDiffDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ≤
          3 / δ ^ 3 := fun k ↦ by
      by_cases hk : |u k - E_z| ≤ δ
      · have h0 : invDiffDeriv E_z δ (u k) = 0 := by simp only [invDiffDeriv_def, hk, ↓reduceIte]
        rw [h0, abs_zero, zero_mul, zero_div]; positivity
      · push Not at hk
        have hden : δ ≤ ‖(u k : ℂ) - z‖ :=
          hk.le.trans ((by simp [hz_re] : |((u k : ℂ) - z).re| = |u k - E_z|) ▸
            Complex.abs_re_le_norm _)
        calc |invDiffDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖
            ≤ (3 / δ ^ 2) * 1 / δ := div_le_div₀ (by positivity)
              (mul_le_mul (abs_invDiffDeriv_le hδ) (locBump_le_one _ _ _)
                (locBump_nonneg _ _ _) (by positivity)) hδ hden
          _ = 3 / δ ^ 3 := by ring
    exact (Finset.sum_le_sum fun k _ ↦ hpt k).trans_eq <| by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hterm : ∀ k : Fin K,
      ‖dLocF m N K E_z δ z m_ext k u * locPhi E_z δ z (u k)‖ ≤
        (m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ *
          (|locBumpDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2 +
            locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3) +
        X ^ (m - 2) * (N : ℝ)⁻¹ *
          (|invDiffDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ +
            locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3) := fun k ↦ by
    have hphi_norm : ‖locPhi E_z δ z (u k)‖ = locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ := by
      rw [locPhi_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _)]
    have hphiD_norm : ‖locPhiDeriv E_z δ z (u k)‖ ≤
        |locBumpDeriv E_z δ (u k)| / ‖(u k : ℂ) - z‖ +
          locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2 := by
      rw [locPhiDeriv_def]
      exact (norm_sub_le _ _).trans_eq <| by
        rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (locBump_nonneg _ _ _), norm_pow]
    have hdX_bd : |(N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im| ≤
        (N : ℝ)⁻¹ * (|locBumpDeriv E_z δ (u k)| / ‖(u k : ℂ) - z‖ +
          locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hphiD_norm) (by positivity)
    have hdD_bd : ‖-(((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) -
          (N : ℂ)⁻¹ * ((1 : ℂ) / ((u k : ℂ) - z) ^ 2)‖ ≤
        (N : ℝ)⁻¹ * (|invDiffDeriv E_z δ (u k)| + 1 / ‖(u k : ℂ) - z‖ ^ 2) :=
      (norm_sub_le _ _).trans_eq <| by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity), norm_mul, norm_inv, Complex.norm_natCast,
          norm_div, norm_one, norm_pow]; ring
    dsimp only [dLocF]; rw [norm_mul, hphi_norm]
    have hsplit : ‖(((m : ℝ) * X ^ (m - 1) *
          ((N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im) : ℝ) : ℂ) / D -
          (X ^ m : ℂ) * (-(((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) -
            (N : ℂ)⁻¹ * ((1 : ℂ) / ((u k : ℂ) - z) ^ 2)) / D ^ 2‖ ≤
        (m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ *
          (|locBumpDeriv E_z δ (u k)| / ‖(u k : ℂ) - z‖ +
            locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2) +
        X ^ (m - 2) * (N : ℝ)⁻¹ *
          (|invDiffDeriv E_z δ (u k)| + 1 / ‖(u k : ℂ) - z‖ ^ 2) := by
      have h1 : ‖(((m : ℝ) * X ^ (m - 1) *
            ((N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im) : ℝ) : ℂ) / D‖ ≤
          (m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ *
            (|locBumpDeriv E_z δ (u k)| / ‖(u k : ℂ) - z‖ +
              locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2) := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (pow_nonneg hX_nn _)]
        calc (m : ℝ) * X ^ (m - 1) * |(N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im| / ‖D‖
            = (m : ℝ) * (X ^ (m - 1) / ‖D‖) *
                |(N : ℝ)⁻¹ * (locPhiDeriv E_z δ z (u k)).im| := by ring
          _ ≤ (m : ℝ) * X ^ (m - 2) * ((N : ℝ)⁻¹ * (|locBumpDeriv E_z δ (u k)| / ‖(u k : ℂ) - z‖ +
                locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hXm1_div_D (Nat.cast_nonneg m)) hdX_bd
                (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : ‖(X ^ m : ℂ) * (-(((N : ℝ)⁻¹ * invDiffDeriv E_z δ (u k) : ℝ) : ℂ) -
            (N : ℂ)⁻¹ * ((1 : ℂ) / ((u k : ℂ) - z) ^ 2)) / D ^ 2‖ ≤
          X ^ (m - 2) * (N : ℝ)⁻¹ * (|invDiffDeriv E_z δ (u k)| + 1 / ‖(u k : ℂ) - z‖ ^ 2) := by
        rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hX_nn]
        calc X ^ m * ‖_‖ / ‖D‖ ^ 2 = (X ^ m / ‖D‖ ^ 2) * ‖_‖ := by ring
          _ ≤ X ^ (m - 2) * ((N : ℝ)⁻¹ *
                (|invDiffDeriv E_z δ (u k)| + 1 / ‖(u k : ℂ) - z‖ ^ 2)) :=
              mul_le_mul hXm_div_Dsq hdD_bd (norm_nonneg _) (pow_nonneg hX_nn _)
          _ = _ := by ring
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hbm_sq : locBump E_z δ (u k) ^ 2 / ‖(u k : ℂ) - z‖ ^ 3 ≤
        locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3 :=
      div_le_div_of_nonneg_right
        (by nlinarith [locBump_nonneg E_z δ (u k), locBump_le_one E_z δ (u k)]) (by positivity)
    calc ‖_‖ * (locBump E_z δ (u k) / ‖(u k : ℂ) - z‖)
        ≤ ((m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ *
            (|locBumpDeriv E_z δ (u k)| / ‖(u k : ℂ) - z‖ +
              locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2) +
            X ^ (m - 2) * (N : ℝ)⁻¹ *
              (|invDiffDeriv E_z δ (u k)| + 1 / ‖(u k : ℂ) - z‖ ^ 2)) *
            (locBump E_z δ (u k) / ‖(u k : ℂ) - z‖) :=
          mul_le_mul_of_nonneg_right hsplit (div_nonneg (locBump_nonneg _ _ _) (norm_nonneg _))
      _ = (m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ *
            (|locBumpDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2 +
              locBump E_z δ (u k) ^ 2 / ‖(u k : ℂ) - z‖ ^ 3) +
          X ^ (m - 2) * (N : ℝ)⁻¹ *
            (|invDiffDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ +
              locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3) := by ring
      _ ≤ _ := by gcongr
  rw [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
  have hsum_le : ∑ k : Fin K, ‖dLocF m N K E_z δ z m_ext k u * locPhi E_z δ z (u k)‖ ≤
      (m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ * (2 * (K : ℝ) / δ ^ 3 + (N : ℝ) / z.im ^ 2 * X) +
        X ^ (m - 2) * (N : ℝ)⁻¹ * (3 * (K : ℝ) / δ ^ 3 + (N : ℝ) / z.im ^ 2 * X) := by
    calc ∑ k : Fin K, ‖dLocF m N K E_z δ z m_ext k u * locPhi E_z δ z (u k)‖
        ≤ ∑ k : Fin K, ((m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ *
              (|locBumpDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2 +
                locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3) +
            X ^ (m - 2) * (N : ℝ)⁻¹ *
              (|invDiffDeriv E_z δ (u k)| * locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ +
                locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3)) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ *
            ((∑ k : Fin K, |locBumpDeriv E_z δ (u k)| *
              locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 2) +
              ∑ k : Fin K, locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3) +
          X ^ (m - 2) * (N : ℝ)⁻¹ *
            ((∑ k : Fin K, |invDiffDeriv E_z δ (u k)| *
              locBump E_z δ (u k) / ‖(u k : ℂ) - z‖) +
              ∑ k : Fin K, locBump E_z δ (u k) / ‖(u k : ℂ) - z‖ ^ 3) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hsum_bump hsum_phi2) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add hsum_inv hsum_phi2) (by positivity))
  have h1_mul : (2 / (N : ℝ) ^ 2) *
      ((m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ * (2 * (K : ℝ) / δ ^ 3 + (N : ℝ) / z.im ^ 2 * X) +
        X ^ (m - 2) * (N : ℝ)⁻¹ * (3 * (K : ℝ) / δ ^ 3 + (N : ℝ) / z.im ^ 2 * X)) =
      ((4 * (m : ℝ) + 6) * ((K : ℝ) / ((N : ℝ) ^ 3 * δ ^ 3))) * X ^ (m - 2) +
        (2 * ((m : ℝ) + 1) * ((N : ℝ) * z.im) ^ (-2 : ℤ)) * X ^ (m - 1) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ, zpow_neg, zpow_two]
    field_simp [hN_pos.ne', hz_im.ne', hδ.ne']; ring
  calc (2 / (N : ℝ) ^ 2) *
        ‖∑ k : Fin K, dLocF m N K E_z δ z m_ext k u * locPhi E_z δ z (u k)‖
      ≤ (2 / (N : ℝ) ^ 2) * ∑ k : Fin K, ‖dLocF m N K E_z δ z m_ext k u * locPhi E_z δ z (u k)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (2 / (N : ℝ) ^ 2) *
          ((m : ℝ) * X ^ (m - 2) * (N : ℝ)⁻¹ * (2 * (K : ℝ) / δ ^ 3 + (N : ℝ) / z.im ^ 2 * X) +
          X ^ (m - 2) * (N : ℝ)⁻¹ * (3 * (K : ℝ) / δ ^ 3 + (N : ℝ) / z.im ^ 2 * X)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = _ := h1_mul

end

section

private lemma norm_locCRem_le_of_sep {N a K : ℕ} (hN : 1 ≤ N)
    {y : BlockExt N a K → ℝ} {E_z δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz_re : z.re = E_z) (hz_im : 0 < z.im)
    (hsep : ∀ r : BlockExt N a K, 3 * δ ≤ |y r - E_z|)
    (u : Fin K → ℝ) :
    ‖locCRem N K y E_z δ z u‖ ≤
      (K : ℝ) / (N : ℝ) +
      (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) +
      (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 +
      ((N : ℝ) * z.im)⁻¹ * locX N K E_z δ z u := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT1 : ‖(N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ)‖ ≤ (K : ℝ) / (N : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ j : Fin K, (locBump E_z δ (u j) : ℂ)‖
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin K, ‖(locBump E_z δ (u j) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin K, (1 : ℝ) := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _)]
            exact locBump_le_one _ _ _) (by positivity)
      _ = (K : ℝ) / (N : ℝ) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hT2 : ‖-(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
        (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖ ≤
      4 * (K : ℝ) / ((N : ℝ) ^ 2 * δ ^ 2) := by
    have hpt : ∀ j : Fin K,
        ‖(locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖ ≤ 2 / δ ^ 2 := fun j ↦ by
      by_cases hj : |u j - E_z| ≤ δ
      · rw [locBumpDeriv_eq_zero_of_abs_le hδ hj, Complex.ofReal_zero, zero_div, norm_zero]
        positivity
      · push Not at hj
        have hden : δ ≤ ‖(u j : ℂ) - z‖ :=
          hj.le.trans ((by simp [hz_re] : |((u j : ℂ) - z).re| = |u j - E_z|) ▸
            Complex.abs_re_le_norm _)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        calc |locBumpDeriv E_z δ (u j)| / ‖(u j : ℂ) - z‖
            ≤ (2 / δ) / δ := div_le_div₀ (by positivity) (abs_locBumpDeriv_le hδ) hδ hden
          _ = 2 / δ ^ 2 := by ring
    rw [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    calc (2 / (N : ℝ) ^ 2) *
          ‖∑ j : Fin K, (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖
        ≤ (2 / (N : ℝ) ^ 2) * ∑ j : Fin K, ‖(locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (2 / (N : ℝ) ^ 2) * ∑ _j : Fin K, (2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
      _ = 4 * (K : ℝ) / ((N : ℝ) ^ 2 * δ ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hT3 : ‖((N : ℂ) ^ 2)⁻¹ *
        ∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2‖ ≤
      ((N : ℝ) * z.im)⁻¹ * locX N K E_z δ z u := by
    have hnorm_sq : ∀ j : Fin K, ‖(locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2‖ =
        locBump E_z δ (u j) / ((u j - z.re) ^ 2 + z.im ^ 2) := fun j ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _), norm_pow,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; congr 1; simp [sq]
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ j : Fin K, (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2‖
        ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin K, ‖(locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((N : ℝ) * z.im)⁻¹ * locX N K E_z δ z u := by
          simp_rw [hnorm_sq]; rw [locX_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hN_pos.ne', hz_im.ne']
  have hT4 : ‖-((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
        ((∑ i ∈ Finset.univ.erase j,
          ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) / ((u j : ℂ) - (u i : ℂ))) -
          (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
        ((u j : ℂ) - z)‖ ≤ 6 * (K : ℝ) ^ 2 / ((N : ℝ) ^ 2 * δ ^ 2) := by
    have hmvt : ∀ j i : Fin K,
        |(locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i)| ≤ 2 / δ := fun j i ↦ by
      rcases lt_trichotomy (u i) (u j) with hij | heq | hji
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (locBump E_z δ)
          (locBumpDeriv E_z δ) hij (continuous_locBump hδ.ne').continuousOn
          (fun x _ ↦ hasDerivAt_locBump hδ.ne' x)
        rw [← hc]; exact abs_locBumpDeriv_le hδ
      · rw [heq, sub_self, zero_div, abs_zero]; positivity
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (locBump E_z δ)
          (locBumpDeriv E_z δ) hji (continuous_locBump hδ.ne').continuousOn
          (fun x _ ↦ hasDerivAt_locBump hδ.ne' x)
        rw [show (locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i) =
          (locBump E_z δ (u i) - locBump E_z δ (u j)) / (u i - u j) by
          field_simp [sub_ne_zero.mpr hji.ne', sub_ne_zero.mpr hji.ne]; ring, ← hc]
        exact abs_locBumpDeriv_le hδ
    have hpt : ∀ j : Fin K,
        ‖((∑ i ∈ Finset.univ.erase j,
            ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) / ((u j : ℂ) - (u i : ℂ))) -
            (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
          ((u j : ℂ) - z)‖ ≤ 6 * (K : ℝ) / δ ^ 2 := fun j ↦ by
      set numR : ℝ :=
        (∑ i ∈ Finset.univ.erase j,
          (locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i)) -
        locBump E_z δ (u j) * ∑ i : Fin K, invDiff E_z δ (u i)
      have hnum_eq :
          (∑ i ∈ Finset.univ.erase j,
            ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) / ((u j : ℂ) - (u i : ℂ))) -
          (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ) =
          (numR : ℂ) := by dsimp only [numR]; push_cast; rfl
      rw [hnum_eq, norm_div, Complex.norm_real, Real.norm_eq_abs]
      by_cases hj : |u j - E_z| ≤ δ / 2
      · have hleδ : |u j - E_z| ≤ δ := hj.trans (by linarith)
        have hinv_j : invDiff E_z δ (u j) = 0 := by
          change (if |u j - E_z| ≤ δ then 0 else (1 - locBump E_z δ (u j)) / (E_z - u j)) = 0
          exact ite_eq_left_iff.mpr fun h ↦ absurd hleδ h
        have hnum_eq2 : numR = ∑ i ∈ Finset.univ.erase j,
            ((1 - locBump E_z δ (u i)) / (u j - u i) - invDiff E_z δ (u i)) := by
          dsimp only [numR]
          rw [locBump_eq_one_of_abs_le hδ hleδ, one_mul,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hinv_j, zero_add,
            ← Finset.sum_sub_distrib]
        have hterm : ∀ i ∈ Finset.univ.erase j,
            |(1 - locBump E_z δ (u i)) / (u j - u i) - invDiff E_z δ (u i)| ≤
              (2 / δ ^ 2) * |u j - E_z| := fun i _ ↦ by
          by_cases hi : |u i - E_z| ≤ δ
          · have hinv_i : invDiff E_z δ (u i) = 0 := by
              change (if |u i - E_z| ≤ δ then 0 else (1 - locBump E_z δ (u i)) / (E_z - u i)) = 0
              exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
            rw [locBump_eq_one_of_abs_le hδ hi, sub_self, zero_div, hinv_i, sub_zero, abs_zero]
            positivity
          · push Not at hi
            have hinv_i : invDiff E_z δ (u i) = (1 - locBump E_z δ (u i)) / (E_z - u i) := by
              change (if |u i - E_z| ≤ δ then 0 else
                (1 - locBump E_z δ (u i)) / (E_z - u i)) = _
              exact ite_eq_right_iff.mpr fun h ↦ absurd hi (not_lt.mpr h)
            have hji_dist : δ / 2 ≤ |u j - u i| := by
              have htri := abs_sub_le (u i) (u j) E_z
              rw [abs_sub_comm (u i) (u j)] at htri; linarith
            have h1χ : |1 - locBump E_z δ (u i)| ≤ 1 := abs_le.mpr
              ⟨by linarith [locBump_le_one E_z δ (u i)], by linarith [locBump_nonneg E_z δ (u i)]⟩
            have hne1 : u j - u i ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hji_dist)
            have hne2 : E_z - u i ≠ 0 :=
              abs_pos.mp (lt_trans hδ (by rw [abs_sub_comm]; exact hi))
            rw [hinv_i, show (1 - locBump E_z δ (u i)) / (u j - u i) -
                (1 - locBump E_z δ (u i)) / (E_z - u i) =
                (1 - locBump E_z δ (u i)) * (E_z - u j) / ((u j - u i) * (E_z - u i)) by
              field_simp [hne1, hne2]; ring]
            rw [abs_div, abs_mul, abs_mul, abs_sub_comm E_z (u j), abs_sub_comm E_z (u i)]
            calc |1 - locBump E_z δ (u i)| * |u j - E_z| / (|u j - u i| * |u i - E_z|)
                ≤ (1 * |u j - E_z|) / ((δ / 2) * δ) := div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _)) (by positivity)
                  (mul_le_mul hji_dist hi.le hδ.le (abs_nonneg _))
              _ = (2 / δ ^ 2) * |u j - E_z| := by ring
        have hnum_bd : |numR| ≤ (K : ℝ) * ((2 / δ ^ 2) * |u j - E_z|) := by
          rw [hnum_eq2]
          exact (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun i hi ↦ hterm i hi).trans <|
              (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)).trans_eq <| by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hden : |u j - E_z| ≤ ‖(u j : ℂ) - z‖ :=
          (by simp [hz_re] : |((u j : ℂ) - z).re| = |u j - E_z|) ▸ Complex.abs_re_le_norm _
        by_cases huz0 : u j - E_z = 0
        · rw [huz0, abs_zero, mul_zero, mul_zero] at hnum_bd
          rw [le_antisymm hnum_bd (abs_nonneg _), zero_div]; positivity
        · have huz_pos : 0 < |u j - E_z| := abs_pos.mpr huz0
          calc |numR| / ‖(u j : ℂ) - z‖
              ≤ ((K : ℝ) * ((2 / δ ^ 2) * |u j - E_z|)) / |u j - E_z| :=
                div_le_div₀ (by positivity) hnum_bd huz_pos hden
            _ = 2 * (K : ℝ) / δ ^ 2 := by field_simp [huz_pos.ne']
            _ ≤ 6 * (K : ℝ) / δ ^ 2 :=
                div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) (sq_nonneg _)
      · push Not at hj
        have hden : δ / 2 ≤ ‖(u j : ℂ) - z‖ :=
          hj.le.trans ((by simp [hz_re] : |((u j : ℂ) - z).re| = |u j - E_z|) ▸
            Complex.abs_re_le_norm _)
        have hs1 : |∑ i ∈ Finset.univ.erase j,
              (locBump E_z δ (u j) - locBump E_z δ (u i)) / (u j - u i)| ≤
            (K : ℝ) * (2 / δ) := (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ hmvt j i).trans <|
            (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ by positivity)).trans_eq <| by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hs2 : |locBump E_z δ (u j) * ∑ i : Fin K, invDiff E_z δ (u i)| ≤
            (K : ℝ) * (1 / δ) := by
          rw [abs_mul, abs_of_nonneg (locBump_nonneg _ _ _)]
          calc locBump E_z δ (u j) * |∑ i : Fin K, invDiff E_z δ (u i)|
              ≤ 1 * ∑ i : Fin K, |invDiff E_z δ (u i)| := mul_le_mul (locBump_le_one _ _ _)
                (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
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
        calc |numR| / ‖(u j : ℂ) - z‖ ≤ (3 * (K : ℝ) / δ) / (δ / 2) :=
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
            ((u j : ℂ) - z)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _j : Fin K, (6 * (K : ℝ) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpt j) (by positivity)
      _ = 6 * (K : ℝ) ^ 2 / ((N : ℝ) ^ 2 * δ ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hT5 : ‖(2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
        (locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))‖ ≤
      (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 := by
    have hpt : ∀ j : Fin K, ∀ r : BlockExt N a K,
        ‖(locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))‖ ≤
          3 / (y r - E_z) ^ 2 := fun j r ↦ by
      by_cases hj : 2 * δ ≤ |u j - E_z|
      · rw [locBump_eq_zero_of_le_abs hδ hj, Complex.ofReal_zero, zero_div, norm_zero]; positivity
      · push Not at hj
        have hyr_ge : 3 * δ ≤ |y r - E_z| := hsep r
        have huj_yr : (1 / 3 : ℝ) * |y r - E_z| ≤ |u j - y r| := by
          have htri := abs_sub_le (y r) (u j) E_z
          rw [abs_sub_comm (y r) (u j)] at htri; linarith
        have hden1 : (1 / 3 : ℝ) * |y r - E_z| ≤ ‖(u j : ℂ) - (y r : ℂ)‖ := by
          rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hden2 : |y r - E_z| ≤ ‖z - (y r : ℂ)‖ :=
          (by simp [hz_re, abs_sub_comm] : |(z - (y r : ℂ)).re| = |y r - E_z|) ▸
            Complex.abs_re_le_norm _
        have hyr_pos : 0 < |y r - E_z| := lt_of_lt_of_le (by positivity) hyr_ge
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _)]
        calc locBump E_z δ (u j) / (‖(u j : ℂ) - (y r : ℂ)‖ * ‖z - (y r : ℂ)‖)
            ≤ 1 / (((1 / 3 : ℝ) * |y r - E_z|) * |y r - E_z|) := div_le_div₀ zero_le_one
              (locBump_le_one _ _ _) (by positivity) (mul_le_mul hden1 hden2 (abs_nonneg _)
              (norm_nonneg _))
          _ = 3 / (y r - E_z) ^ 2 := by rw [← sq_abs (y r - E_z)]; ring
    rw [norm_mul, norm_div, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    calc (2 / (N : ℝ) ^ 2) * ‖∑ j : Fin K, ∑ r : BlockExt N a K,
            (locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))‖
        ≤ (2 / (N : ℝ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
            ‖(locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))‖ :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)) (by positivity)
      _ ≤ (2 / (N : ℝ) ^ 2) * ∑ _j : Fin K, ∑ r : BlockExt N a K, (3 / (y r - E_z) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ hpt j r) (by positivity)
      _ = (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 := by
          simp_rw [show ∀ r : BlockExt N a K, 3 / (y r - E_z) ^ 2 = 3 * (1 / (y r - E_z) ^ 2)
            from fun r ↦ by ring, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]; ring
  rw [locCRem_def]
  calc ‖_ + _ + _ + _ + _‖
      ≤ ‖_ + _ + _ + _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖_ + _ + _‖ + ‖_‖) + ‖_‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖_ + _‖ + ‖_‖) + ‖_‖) + ‖_‖ :=
        add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ (((‖_‖ + ‖_‖) + ‖_‖) + ‖_‖) + ‖_‖ :=
        add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ (((((K : ℝ) / (N : ℝ) + 4 * (K : ℝ) / ((N : ℝ) ^ 2 * δ ^ 2)) +
          ((N : ℝ) * z.im)⁻¹ * locX N K E_z δ z u) +
          6 * (K : ℝ) ^ 2 / ((N : ℝ) ^ 2 * δ ^ 2)) +
          (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2) :=
        add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5
    _ = (K : ℝ) / (N : ℝ) + (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) +
          (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2 +
          ((N : ℝ) * z.im)⁻¹ * locX N K E_z δ z u := by ring

end

public section

/-- Symbolic pointwise bound on `locF * locCRem` under exterior separation `3 * δ ≤ |y r - E_z|`.
-/
theorem norm_locF_mul_locCRem_le {m N a K : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {y : BlockExt N a K → ℝ} {E_z δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz_re : z.re = E_z) (hz_im : 0 < z.im)
    (hsep : ∀ r : BlockExt N a K, 3 * δ ≤ |y r - E_z|)
    (u : Fin K → ℝ) :
    ‖locF m N K E_z δ z (locMExt z y) u * locCRem N K y E_z δ z u‖ ≤
      ((K : ℝ) / (N : ℝ) +
        (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) +
        (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2) *
        (locX N K E_z δ z u) ^ (m - 1) +
        ((N : ℝ) * z.im)⁻¹ * (locX N K E_z δ z u) ^ m := by
  set X : ℝ := locX N K E_z δ z u
  have hX_nn : 0 ≤ X := locX_nonneg hz_im.le u
  have hm_ext : (locMExt z y).im ≤ 0 := im_locMExt_nonpos hz_im.le y
  have hD_ge := norm_locB_add_locM_ge (N := N) (K := K) (E_z := E_z) (δ := δ) hN hz_im hm_ext u
  have hD_pos : 0 < ‖locB N K E_z δ z (locMExt z y) u + locM N K E_z δ z u‖ :=
    lt_of_lt_of_le (by linarith) hD_ge
  have hF_bd : ‖locF m N K E_z δ z (locMExt z y) u‖ ≤ X ^ (m - 1) := by
    dsimp only [locF]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hX_nn,
      show m = (m - 1) + 1 from (Nat.sub_add_cancel hm).symm, pow_succ]
    calc X ^ (m - 1) * X / ‖locB N K E_z δ z (locMExt z y) u + locM N K E_z δ z u‖
        = X ^ (m - 1) * (X / ‖locB N K E_z δ z (locMExt z y) u + locM N K E_z δ z u‖) := by ring
      _ ≤ X ^ (m - 1) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hD_pos).mpr (by linarith)) (pow_nonneg hX_nn _)
      _ = X ^ (m - 1) := mul_one _
  rw [norm_mul]
  calc ‖locF m N K E_z δ z (locMExt z y) u‖ * ‖locCRem N K y E_z δ z u‖
      ≤ X ^ (m - 1) * (((K : ℝ) / (N : ℝ) +
          (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) +
          (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2) +
          ((N : ℝ) * z.im)⁻¹ * X) :=
        mul_le_mul hF_bd (norm_locCRem_le_of_sep hN hδ hz_re hz_im hsep u)
          (norm_nonneg _) (pow_nonneg hX_nn _)
    _ = ((K : ℝ) / (N : ℝ) +
          (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) +
          (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2) *
          X ^ (m - 1) + ((N : ℝ) * z.im)⁻¹ * X ^ m := by
        conv_rhs => rhs; rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm).symm, pow_succ]
        ring

end

/-! ### 3. Elementary pointwise Young inequality and `locX` moment bound -/

section

private lemma const_mul_pow_le_eps_pow_succ {m a : ℕ} (ha : a ≤ m) {C ε t : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (ht : 0 ≤ t) :
    C * t ^ a ≤ ε * t ^ (m + 1) + C * (max 1 (C / ε)) ^ a := by
  set M : ℝ := max 1 (C / ε)
  have hM1 : 1 ≤ M := le_max_left 1 (C / ε)
  by_cases htm : t ≤ M
  · linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htm a) hC,
      mul_nonneg hε.le (pow_nonneg ht (m + 1))]
  · push Not at htm
    have hpow_ge : t ^ (m + 1 - a) ≥ t ^ 1 := pow_le_pow_right₀ (hM1.trans htm.le) (by omega)
    have hC_le : C ≤ ε * t ^ (m + 1 - a) := by
      have h2 : C ≤ ε * t := (div_le_iff₀' hε).mp ((le_max_right 1 (C / ε)).trans htm.le)
      linarith [mul_le_mul_of_nonneg_left (by simpa using hpow_ge) hε.le]
    have hpow_mul : t ^ (m + 1 - a) * t ^ a = t ^ (m + 1) := by
      rw [← pow_add, show (m + 1 - a) + a = m + 1 by omega]
    calc C * t ^ a ≤ (ε * t ^ (m + 1 - a)) * t ^ a :=
          mul_le_mul_of_nonneg_right hC_le (pow_nonneg ht a)
      _ = ε * t ^ (m + 1) := by rw [mul_assoc, hpow_mul]
      _ ≤ ε * t ^ (m + 1) + C * M ^ a := by
          linarith [mul_nonneg hC (pow_nonneg (zero_le_one.trans hM1) a)]

private lemma integrableOn_locX_pow_closedBox {p N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {Δ₀ : ℝ} {y : BlockExt N a K → ℝ} {E_z δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : 0 < z.im) :
    IntegrableOn (fun u ↦ (locX N K E_z δ z u) ^ p * wallBlockWeight ha hN Δ₀ y u)
      (closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :=
  (((continuous_locX hδ hz).pow p).mul
    (continuous_wallBlockWeight ha hN Δ₀ y)).continuousOn.integrableOn_compact
    (isCompact_closedBox K _ _)

private lemma integral_mul_wallFactor_eq_div_setIntegral {N a K : ℕ} (ha : 1 ≤ a)
    (hN : a + K < N) (Δ₀ : ℝ) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {f : (Fin K → ℝ) → ℝ} (hf_cont : Continuous f) {M : ℝ} (hf_bd : ∀ u, |f u| ≤ M) :
    ∫ u, f u * wallFactor (le_of_lt hN) Δ₀ u ∂(goeCondBlockMeasure ha hN y) =
      (∫ u in closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        f u * wallBlockWeight ha hN Δ₀ y u) / (condBlockZ ha hN y).toReal := by
  have hbd : ∀ u, |f u * wallFactor (le_of_lt hN) Δ₀ u| ≤ max M 0 := fun u ↦ by
    rw [abs_mul, abs_of_nonneg (wallFactor_nonneg _ _ _)]
    calc |f u| * wallFactor (le_of_lt hN) Δ₀ u ≤ M * 1 := by
          by_cases hM : 0 ≤ M
          · exact mul_le_mul (hf_bd u) (wallFactor_le_one _ _ _) (wallFactor_nonneg _ _ _) hM
          · linarith [abs_nonneg (f u), hf_bd u]
      _ = M := mul_one M
      _ ≤ max M 0 := le_max_left M 0
  have h := integral_goeCondBlockMeasure_eq_div_setIntegral
    (F := fun u ↦ f u * wallFactor (le_of_lt hN) Δ₀ u) ha hN hy le_rfl le_rfl
    (hf_cont.mul (continuous_wallFactor (le_of_lt hN) Δ₀)).measurable hbd
  rw [h, condBlockZ_toReal_eq_setIntegral_closedBox ha hN hy le_rfl le_rfl]
  congr 1; refine setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ ?_
  rw [wallBlockWeight_def]; ring

private lemma measurable_locCRem {N a K : ℕ} {y : BlockExt N a K → ℝ} {E_z δ : ℝ}
    (hδ : 0 < δ) {z : ℂ} (_hz : 0 < z.im) :
    Measurable (locCRem N K y E_z δ z) := by
  rw [funext (locCRem_def N K y E_z δ z)]
  have hinv_m : Measurable (invDiff E_z δ) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_invDiff hδ t).continuousAt).measurable
  have hc_m : ∀ j : Fin K, Measurable (fun u : Fin K → ℝ ↦ (u j : ℂ)) := fun j ↦
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)
  have hbm_m : ∀ j : Fin K, Measurable (fun u : Fin K → ℝ ↦ (locBump E_z δ (u j) : ℂ)) :=
    fun j ↦ Complex.continuous_ofReal.measurable.comp
      ((continuous_locBump hδ.ne').measurable.comp (measurable_pi_apply j))
  have h1 : Measurable (fun u : Fin K → ℝ ↦
      (N : ℂ)⁻¹ * ∑ j : Fin K, (locBump E_z δ (u j) : ℂ)) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hbm_m j)
  have h2 : Measurable (fun u : Fin K → ℝ ↦ -(2 / (N : ℂ) ^ 2) * ∑ j : Fin K,
      (locBumpDeriv E_z δ (u j) : ℂ) / ((u j : ℂ) - z)) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (Complex.continuous_ofReal.measurable.comp
        ((continuous_locBumpDeriv E_z δ).measurable.comp (measurable_pi_apply j))).div
        ((hc_m j).sub measurable_const))
  have h3 : Measurable (fun u : Fin K → ℝ ↦ ((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
      (locBump E_z δ (u j) : ℂ) / ((u j : ℂ) - z) ^ 2) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (hbm_m j).div (((hc_m j).sub measurable_const).pow_const 2))
  have h4 : Measurable (fun u : Fin K → ℝ ↦ -((N : ℂ) ^ 2)⁻¹ * ∑ j : Fin K,
      ((∑ i ∈ Finset.univ.erase j, ((locBump E_z δ (u j) - locBump E_z δ (u i) : ℝ) : ℂ) /
          ((u j : ℂ) - (u i : ℂ))) -
        (locBump E_z δ (u j) : ℂ) * ∑ i : Fin K, (invDiff E_z δ (u i) : ℂ)) /
      ((u j : ℂ) - z)) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      ((Finset.measurable_sum _ fun i _ ↦ (Complex.continuous_ofReal.measurable.comp
        (((continuous_locBump hδ.ne').measurable.comp (measurable_pi_apply j)).sub
          ((continuous_locBump hδ.ne').measurable.comp (measurable_pi_apply i)))).div
        ((hc_m j).sub (hc_m i))).sub ((hbm_m j).mul (Finset.measurable_sum _ fun i _ ↦
          Complex.continuous_ofReal.measurable.comp (hinv_m.comp (measurable_pi_apply i))))).div
        ((hc_m j).sub measurable_const))
  have h5 : Measurable (fun u : Fin K → ℝ ↦ (2 / (N : ℂ) ^ 2) * ∑ j : Fin K, ∑ r : BlockExt N a K,
      (locBump E_z δ (u j) : ℂ) / (((u j : ℂ) - (y r : ℂ)) * (z - (y r : ℂ)))) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun r _ ↦
      (hbm_m j).div (((hc_m j).sub measurable_const).mul measurable_const))
  exact (((h1.add h2).add h3).add h4).add h5

end

public section

/-- Symbolic `(m + 1)`-th moment bound for `locX` under `goeCondBlockMeasure ha hN y` via
walled complex block integration by parts and Young's inequality. -/
theorem locX_pow_integral_le {m N a K : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E_z δ Δ₀ : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ₀)
    {z : ℂ} (hz_re : z.re = E_z) (hz_im : 0 < z.im)
    (hsep : ∀ r : BlockExt N a K, 3 * δ ≤ |y r - E_z|)
    {C_wall : ℝ} (hCw : 0 ≤ C_wall) (hCw_bd : ∀ v : ℝ, |wallExpDeriv v| ≤ C_wall) :
    let M_X : ℝ := (K : ℝ) / ((N : ℝ) * z.im)
    let C_d1 : ℝ := (4 * (m : ℝ) + 6) * ((K : ℝ) / ((N : ℝ) ^ 3 * δ ^ 3))
    let C_d2 : ℝ := 2 * ((m : ℝ) + 1) * ((N : ℝ) * z.im) ^ (-2 : ℤ)
    let C_rem0 : ℝ := (K : ℝ) / (N : ℝ) +
      (4 * (K : ℝ) + 6 * (K : ℝ) ^ 2) / ((N : ℝ) ^ 2 * δ ^ 2) +
      (6 * (K : ℝ) / (N : ℝ) ^ 2) * ∑ r : BlockExt N a K, 1 / (y r - E_z) ^ 2
    let C_m1 : ℝ := C_rem0 + C_d2
    let C_m : ℝ := ((N : ℝ) * z.im)⁻¹
    let K_1 : ℝ := C_d1 * (max 1 (8 * C_d1)) ^ (m - 2)
    let K_2 : ℝ := C_m1 * (max 1 (8 * C_m1)) ^ (m - 1)
    let K_3 : ℝ := C_m * (max 1 (8 * C_m)) ^ m
    let p_bad : ℝ := (goeCondBlockMeasure ha hN y).real
      {u : Fin K → ℝ | ∃ j : Fin K,
        Δ₀ / 2 < |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|}
    let E_wall : ℝ :=
      (4 * (K : ℝ) / ((N : ℝ) ^ 2 * Δ₀ * z.im)) * M_X ^ (m - 1) * C_wall * p_bad
    let E_tail : ℝ := M_X ^ (m + 1) * p_bad
    Integrable (fun u ↦ (locX N K E_z δ z u) ^ (m + 1)) (goeCondBlockMeasure ha hN y) ∧
    ∫ u, (locX N K E_z δ z u) ^ (m + 1) ∂(goeCondBlockMeasure ha hN y) ≤
      (8 / 5 : ℝ) * (K_1 + K_2 + K_3 + E_wall + E_tail) := by
  intro M_X C_d1 C_d2 C_rem0 C_m1 C_m K_1 K_2 K_3 p_bad E_wall E_tail
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  have hX_bd : ∀ (p : ℕ) (u : Fin K → ℝ), (locX N K E_z δ z u) ^ p ≤ M_X ^ p := fun p u ↦
    pow_le_pow_left₀ (locX_nonneg hz_im.le u)
      (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (norm_locM_le (N := N) (K := K) (E_z := E_z) (δ := δ) hN1 hz_im u)) p
  have hX_int : ∀ p : ℕ, Integrable (fun u ↦ (locX N K E_z δ z u) ^ p)
      (goeCondBlockMeasure ha hN y) := fun p ↦
    Integrable.of_bound ((continuous_locX hδ hz_im).pow p).aestronglyMeasurable (M_X ^ p)
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (locX_nonneg hz_im.le u) p)]; exact hX_bd p u)
  refine ⟨hX_int (m + 1), ?_⟩
  set σ := goeCondBlockMeasure ha hN y
  set box := closedBox K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  set m_ext : ℂ := locMExt z y
  have hm_ext : m_ext.im ≤ 0 := im_locMExt_nonpos hz_im.le y
  set F := locF m N K E_z δ z m_ext
  set dF := dLocF m N K E_z δ z m_ext
  have hibp := setIntegral_mul_neg_blockDivRig_complex ha hN hΔ hy
    (F := F) (dF := dF) (φ := locPhi E_z δ z) (φ' := locPhiDeriv E_z δ z)
    (continuous_locF hN1 hδ hz_im hm_ext).continuousOn
    (fun u _ k ↦ hasDerivAt_locF_update hN1 hδ hz_im hm_ext u k)
    (fun k ↦ (continuous_dLocF hN1 hδ hz_im hm_ext k).continuousOn)
    (continuous_locPhi hδ hz_im) (continuous_locPhiDeriv hδ hz_im) (hasDerivAt_locPhi hδ hz_im)
  have hF_bd_global : ∀ u : Fin K → ℝ, ‖F u‖ ≤ M_X ^ (m - 1) := fun u ↦ by
    have hX_nn : 0 ≤ locX N K E_z δ z u := locX_nonneg hz_im.le u
    have hD_ge := norm_locB_add_locM_ge (N := N) (K := K) (E_z := E_z) (δ := δ) hN1 hz_im hm_ext u
    have hD_pos : 0 < ‖locB N K E_z δ z m_ext u + locM N K E_z δ z u‖ :=
      lt_of_lt_of_le (by linarith) hD_ge
    dsimp only [F, locF]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hX_nn,
      show m = (m - 1) + 1 by omega, pow_succ]
    calc locX N K E_z δ z u ^ (m - 1) * locX N K E_z δ z u /
          ‖locB N K E_z δ z m_ext u + locM N K E_z δ z u‖
        = locX N K E_z δ z u ^ (m - 1) *
            (locX N K E_z δ z u / ‖locB N K E_z δ z m_ext u + locM N K E_z δ z u‖) := by ring
      _ ≤ locX N K E_z δ z u ^ (m - 1) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hD_pos).mpr (by linarith)) (pow_nonneg hX_nn _)
      _ = locX N K E_z δ z u ^ (m - 1) := mul_one _
      _ ≤ M_X ^ (m - 1) := hX_bd (m - 1) u
  have hRHS_int : IntegrableOn (fun u ↦ (∑ k : Fin K, dF k u * locPhi E_z δ z (u k)) *
      (wallBlockWeight ha hN Δ₀ y u : ℂ)) box :=
    ((continuous_finsetSum _ fun k _ ↦ (continuous_dLocF hN1 hδ hz_im hm_ext k).mul
        ((continuous_locPhi hδ hz_im).comp (continuous_apply k))).mul
      (Complex.continuous_ofReal.comp
        (continuous_wallBlockWeight ha hN Δ₀ y))).continuousOn.integrableOn_compact
      (isCompact_closedBox K _ _)
  have hφ_bd_g : ∀ t : ℝ, ‖locPhi E_z δ z t‖ ≤ 1 / z.im := fun t ↦ by
    rw [locPhi_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (locBump_nonneg _ _ _)]
    have hden : z.im ≤ ‖(t : ℂ) - z‖ :=
      (by simp [abs_of_nonneg hz_im.le] : |((t : ℂ) - z).im| = z.im) ▸ Complex.abs_im_le_norm _
    exact div_le_div₀ zero_le_one (locBump_le_one _ _ _) hz_im hden
  have hφ'_bd_g : ∀ t : ℝ,
      ‖locPhiDeriv E_z δ z t‖ ≤ (2 / δ) / z.im + 1 / z.im ^ 2 := fun t ↦ by
    rw [locPhiDeriv_def]
    have hden : z.im ≤ ‖(t : ℂ) - z‖ :=
      (by simp [abs_of_nonneg hz_im.le] : |((t : ℂ) - z).im| = z.im) ▸ Complex.abs_im_le_norm _
    calc ‖(locBumpDeriv E_z δ t : ℂ) / ((t : ℂ) - z) - (locBump E_z δ t : ℂ) / ((t : ℂ) - z) ^ 2‖
        ≤ ‖(locBumpDeriv E_z δ t : ℂ) / ((t : ℂ) - z)‖ +
            ‖(locBump E_z δ t : ℂ) / ((t : ℂ) - z) ^ 2‖ := norm_sub_le _ _
      _ = |locBumpDeriv E_z δ t| / ‖(t : ℂ) - z‖ + locBump E_z δ t / ‖(t : ℂ) - z‖ ^ 2 := by
          rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (locBump_nonneg _ _ _), norm_pow]
      _ ≤ (2 / δ) / z.im + 1 / z.im ^ 2 := add_le_add
          (div_le_div₀ (by positivity) (abs_locBumpDeriv_le hδ) hz_im hden)
          (div_le_div₀ zero_le_one (locBump_le_one _ _ _) (sq_pos_of_pos hz_im)
            (pow_le_pow_left₀ hz_im.le hden 2))
  set M_φ : ℝ := 1 / z.im
  set M_φ' : ℝ := (2 / δ) / z.im + 1 / z.im ^ 2
  let φre : ℝ → ℝ := fun t ↦ (locPhi E_z δ z t).re
  let φim : ℝ → ℝ := fun t ↦ (locPhi E_z δ z t).im
  have hφre_m : Measurable φre :=
    (Complex.continuous_re.comp (continuous_locPhi hδ hz_im)).measurable
  have hφim_m : Measurable φim :=
    (Complex.continuous_im.comp (continuous_locPhi hδ hz_im)).measurable
  have hφ_re_int : IntegrableOn (fun u ↦
      F u * (blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u) *
        (wallBlockWeight ha hN Δ₀ y u : ℂ)) box := by
    let φ're : ℝ → ℝ := fun t ↦ (locPhiDeriv E_z δ z t).re
    let φ'im : ℝ → ℝ := fun t ↦ (locPhiDeriv E_z δ z t).im
    have h0_re := integrableOn_blockDiv0_mul_wallBlockWeight ha hN hΔ hy hφre_m
      (Complex.continuous_re.comp (continuous_locPhiDeriv hδ hz_im)).measurable
      (by positivity : 0 ≤ M_φ) (by positivity : 0 ≤ M_φ')
      (fun _ t _ ↦ (Complex.abs_re_le_norm _).trans (hφ_bd_g t))
      (fun _ t _ ↦ (Complex.abs_re_le_norm _).trans (hφ'_bd_g t))
    have h0_im := integrableOn_blockDiv0_mul_wallBlockWeight ha hN hΔ hy hφim_m
      (Complex.continuous_im.comp (continuous_locPhiDeriv hδ hz_im)).measurable
      (by positivity : 0 ≤ M_φ) (by positivity : 0 ≤ M_φ')
      (fun _ t _ ↦ (Complex.abs_im_le_norm _).trans (hφ_bd_g t))
      (fun _ t _ ↦ (Complex.abs_im_le_norm _).trans (hφ'_bd_g t))
    have hsum_int : IntegrableOn (fun u ↦
        blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) box := by
      rw [show (fun u ↦ blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u *
            (wallBlockWeight ha hN Δ₀ y u : ℂ)) =
          fun u ↦ ((blockDiv0 y φre φ're u * wallBlockWeight ha hN Δ₀ y u : ℝ) : ℂ) +
            Complex.I * ((blockDiv0 y φim φ'im u * wallBlockWeight ha hN Δ₀ y u : ℝ) : ℂ)
        from funext fun u ↦ by
          rw [blockDiv0Complex_def, blockDiv0_def, blockDiv0_def]; apply Complex.ext
          · simp [Complex.mul_re, Complex.add_re, φre, φim, φ're, φ'im]
          · simp [Complex.mul_im, Complex.add_im, φre, φim, φ're, φ'im]]
      exact h0_re.ofReal.add (h0_im.ofReal.const_mul Complex.I)
    rw [show (fun u ↦ F u * blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) =
        fun u ↦ F u * (blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) from funext fun u ↦ by ring]
    refine Integrable.mono' (hsum_int.norm.const_mul (M_X ^ (m - 1)))
      ((continuous_locF hN1 hδ hz_im hm_ext).continuousOn.aestronglyMeasurable
        (measurableSet_closedBox K _ _) |>.mul hsum_int.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hF_bd_global u) (norm_nonneg _)
  have hwall_int : IntegrableOn (fun u ↦
      F u * (blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u) *
        (wallBlockWeight ha hN Δ₀ y u : ℂ)) box := by
    have hw_re := integrableOn_blockDivWall_mul_wallBlockWeight ha hN hΔ hy hφre_m
      (by positivity : 0 ≤ M_φ) (fun _ t _ ↦ (Complex.abs_re_le_norm _).trans (hφ_bd_g t))
    have hw_im := integrableOn_blockDivWall_mul_wallBlockWeight ha hN hΔ hy hφim_m
      (by positivity : 0 ≤ M_φ) (fun _ t _ ↦ (Complex.abs_im_le_norm _).trans (hφ_bd_g t))
    have hsum_int : IntegrableOn (fun u ↦
        blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) box := by
      rw [show (fun u ↦ blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
            (wallBlockWeight ha hN Δ₀ y u : ℂ)) =
          fun u ↦ ((blockDivWall (le_of_lt hN) Δ₀ φre u * wallBlockWeight ha hN Δ₀ y u : ℝ) : ℂ) +
            Complex.I * ((blockDivWall (le_of_lt hN) Δ₀ φim u *
              wallBlockWeight ha hN Δ₀ y u : ℝ) : ℂ)
        from funext fun u ↦ by
          rw [blockDivWallComplex_def, blockDivWall_def, blockDivWall_def]; apply Complex.ext
          · simp [Complex.mul_re, Complex.add_re, φre, φim]
          · simp [Complex.mul_im, Complex.add_im, φre, φim]]
      exact hw_re.ofReal.add (hw_im.ofReal.const_mul Complex.I)
    rw [show (fun u ↦ F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) =
        fun u ↦ F u * (blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) from funext fun u ↦ by ring]
    refine Integrable.mono' (hsum_int.norm.const_mul (M_X ^ (m - 1)))
      ((continuous_locF hN1 hδ hz_im hm_ext).continuousOn.aestronglyMeasurable
        (measurableSet_closedBox K _ _) |>.mul hsum_int.aestronglyMeasurable)
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hF_bd_global u) (norm_nonneg _)
  have hsplit_ibp :
      ∫ u in box, F u * (-(2 / (N : ℂ) ^ 2) *
          blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u) *
        (wallBlockWeight ha hN Δ₀ y u : ℂ) =
      (2 / (N : ℂ) ^ 2) * (∫ u in box,
        (∑ k : Fin K, dF k u * locPhi E_z δ z (u k)) * (wallBlockWeight ha hN Δ₀ y u : ℂ)) +
      (2 / (N : ℂ) ^ 2) * (∫ u in box,
        F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) := by
    have hrig_int : IntegrableOn (fun u ↦ F u *
        (-blockDivRigComplex (le_of_lt hN) Δ₀ y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u) *
        (wallBlockWeight ha hN Δ₀ y u : ℂ)) box := by
      rw [show (fun u ↦ F u *
            (-blockDivRigComplex (le_of_lt hN) Δ₀ y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u) *
            (wallBlockWeight ha hN Δ₀ y u : ℂ)) =
          fun u ↦ -(F u * blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u *
            (wallBlockWeight ha hN Δ₀ y u : ℂ) +
            F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
              (wallBlockWeight ha hN Δ₀ y u : ℂ))
        from funext fun u ↦ by rw [blockDivRigComplex_def]; ring]
      exact (hφ_re_int.add hwall_int).neg
    rw [show (fun u ↦ F u * (-(2 / (N : ℂ) ^ 2) *
          blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u) *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) =
        fun u ↦ (2 / (N : ℂ) ^ 2) * (F u *
          (-blockDivRigComplex (le_of_lt hN) Δ₀ y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u) *
            (wallBlockWeight ha hN Δ₀ y u : ℂ) +
          F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
            (wallBlockWeight ha hN Δ₀ y u : ℂ))
      from funext fun u ↦ by rw [blockDivRigComplex_def]; ring]
    rw [integral_const_mul, integral_add hrig_int hwall_int, mul_add, hibp]
  have hLHS_im :
      (∫ u in box, F u * (-(2 / (N : ℂ) ^ 2) *
          blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u) *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)).im =
      (∫ u in box, (locX N K E_z δ z u) ^ (m + 1) * wallBlockWeight ha hN Δ₀ y u) +
        (∫ u in box, F u * locCRem N K y E_z δ z u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)).im := by
    have hF_rem_int : IntegrableOn (fun u ↦ F u * locCRem N K y E_z δ z u *
        (wallBlockWeight ha hN Δ₀ y u : ℂ)) box := by
      have hbd : ∀ u, ‖F u * locCRem N K y E_z δ z u‖ ≤
          C_rem0 * M_X ^ (m - 1) + C_m * M_X ^ m := fun u ↦
        (norm_locF_mul_locCRem_le hN1 (by omega) hδ hz_re hz_im hsep u).trans
          (add_le_add (mul_le_mul_of_nonneg_left (hX_bd (m - 1) u) (by positivity))
            (mul_le_mul_of_nonneg_left (hX_bd m u) (by positivity)))
      have hwc : IntegrableOn (fun u ↦ (wallBlockWeight ha hN Δ₀ y u : ℂ)) box :=
        ((Complex.continuous_ofReal.comp
          (continuous_wallBlockWeight ha hN Δ₀ y)).continuousOn).integrableOn_compact
          (isCompact_closedBox K _ _)
      refine Integrable.mono' (hwc.norm.const_mul (C_rem0 * M_X ^ (m - 1) + C_m * M_X ^ m))
        ((((continuous_locF hN1 hδ hz_im hm_ext).measurable.mul
          (measurable_locCRem hδ hz_im)).mul
          (Complex.continuous_ofReal.comp
            (continuous_wallBlockWeight ha hN Δ₀ y)).measurable).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd u) (norm_nonneg _))
    have hX_int_w : IntegrableOn (fun u ↦
        (((locX N K E_z δ z u) ^ m : ℝ) : ℂ) * locM N K E_z δ z u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)) box :=
      (((Complex.continuous_ofReal.comp ((continuous_locX hδ hz_im).pow m)).mul
          (continuous_locM hδ hz_im)).mul
        (Complex.continuous_ofReal.comp
          (continuous_wallBlockWeight ha hN Δ₀ y))).continuousOn.integrableOn_compact
        (isCompact_closedBox K _ _)
    have hcongr : EqOn (fun u ↦ F u * (-(2 / (N : ℂ) ^ 2) *
          blockDiv0Complex y (locPhi E_z δ z) (locPhiDeriv E_z δ z) u) *
          (wallBlockWeight ha hN Δ₀ y u : ℂ))
        (fun u ↦ (((locX N K E_z δ z u) ^ m : ℝ) : ℂ) * locM N K E_z δ z u *
            (wallBlockWeight ha hN Δ₀ y u : ℂ) +
          F u * locCRem N K y E_z δ z u * (wallBlockWeight ha hN Δ₀ y u : ℂ)) box := by
      intro u _
      by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
      · have hch := blockChamber_def K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) ▸ hu
        have huy : ∀ j : Fin K, ∀ r : BlockExt N a K, u j ≠ y r := fun j r heq ↦ by
          have hmem := hch.2 j
          rcases r.2 with hlt | hge
          · have hle : y r ≤ y (blockLeftIdx ha hN) := by
              rcases lt_or_eq_of_le (Nat.le_pred_of_lt hlt) with hlt' | heq'
              · exact ((extWeylChamber_def N a K ▸ hy) r (blockLeftIdx ha hN)
                  (by rw [Fin.lt_def, blockLeftIdx_def]; exact hlt')).le
              · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact heq'
                rw [this]
            linarith [hmem.1]
          · have hle : y (blockRightIdx hN) ≤ y r := by
              rcases lt_or_eq_of_le hge with hlt' | heq'
              · exact ((extWeylChamber_def N a K ▸ hy) (blockRightIdx hN) r
                  (by rw [Fin.lt_def, blockRightIdx_def]; exact hlt')).le
              · have : r = blockRightIdx hN := by ext; rw [blockRightIdx_def]; exact heq'.symm
                rw [this]
            linarith [hmem.2]
        have hyz : ∀ r : BlockExt N a K, z - (y r : ℂ) ≠ 0 := fun r h0 ↦ by
          have := congrArg Complex.im h0; simp at this; linarith
        have hloop := neg_two_div_sq_mul_blockDiv0Complex_eq (E_z := E_z) (δ := δ)
          hN1 hz_im hch.1.injective huy hyz
        have hD_ne := locB_add_locM_ne_zero (N := N) (K := K) (E_z := E_z) (δ := δ)
          (m_ext := m_ext) hN1 hz_im hm_ext u
        have hFD : F u * (locM N K E_z δ z u ^ 2 +
            locB N K E_z δ z m_ext u * locM N K E_z δ z u + locCRem N K y E_z δ z u) =
            (((locX N K E_z δ z u) ^ m : ℝ) : ℂ) * locM N K E_z δ z u +
              F u * locCRem N K y E_z δ z u := by
          have hfact : locM N K E_z δ z u ^ 2 +
              locB N K E_z δ z m_ext u * locM N K E_z δ z u =
              (locB N K E_z δ z m_ext u + locM N K E_z δ z u) * locM N K E_z δ z u := by ring
          dsimp only [F, locF]; rw [mul_add, hfact, Complex.ofReal_pow]; field_simp [hD_ne]
        dsimp only; rw [hloop]
        change F u * (locM N K E_z δ z u ^ 2 +
              locB N K E_z δ z m_ext u * locM N K E_z δ z u + locCRem N K y E_z δ z u) *
            (wallBlockWeight ha hN Δ₀ y u : ℂ) = _
        rw [hFD]; ring
      · have hw0 : wallBlockWeight ha hN Δ₀ y u = 0 := by
          rw [wallBlockWeight_def, condBlockWeightReal_of_not_mem ha hN hu, zero_mul]
        simp [hw0]
    rw [setIntegral_congr_fun (measurableSet_closedBox K _ _) hcongr,
      integral_add hX_int_w hF_rem_int, Complex.add_im]
    congr 1
    have him_comm := Complex.imCLM.integral_comp_comm hX_int_w
    simp only [Complex.imCLM_apply] at him_comm; rw [← him_comm]
    refine setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
      add_zero, zero_add]
    change (locX N K E_z δ z u) ^ m * locX N K E_z δ z u * wallBlockWeight ha hN Δ₀ y u = _
    rw [pow_succ]
  have hRHS_bd :
      ‖(2 / (N : ℂ) ^ 2) * ∫ u in box,
        (∑ k : Fin K, dF k u * locPhi E_z δ z (u k)) * (wallBlockWeight ha hN Δ₀ y u : ℂ)‖ ≤
      ∫ u in box, (C_d1 * (locX N K E_z δ z u) ^ (m - 2) +
          C_d2 * (locX N K E_z δ z u) ^ (m - 1)) * wallBlockWeight ha hN Δ₀ y u := by
    have hconst : (2 / (N : ℂ) ^ 2) * ∫ u in box,
          (∑ k : Fin K, dF k u * locPhi E_z δ z (u k)) * (wallBlockWeight ha hN Δ₀ y u : ℂ) =
        ∫ u in box, ((2 / (N : ℂ) ^ 2) * ∑ k : Fin K, dF k u * locPhi E_z δ z (u k)) *
          (wallBlockWeight ha hN Δ₀ y u : ℂ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_closedBox K _ _) fun u _ ↦ by ring
    have hpt : ∀ u : Fin K → ℝ,
        ‖((2 / (N : ℂ) ^ 2) * ∑ k : Fin K, dF k u * locPhi E_z δ z (u k)) *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)‖ ≤
        (C_d1 * (locX N K E_z δ z u) ^ (m - 2) + C_d2 * (locX N K E_z δ z u) ^ (m - 1)) *
          wallBlockWeight ha hN Δ₀ y u := fun u ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
      exact mul_le_mul_of_nonneg_right
        (norm_dLocF_mul_locPhi_sum_le hN1 hm hδ hz_re hz_im hm_ext u)
        (wallBlockWeight_nonneg ha hN Δ₀ hy u)
    have hnorm_int : IntegrableOn (fun u ↦ (C_d1 * (locX N K E_z δ z u) ^ (m - 2) +
          C_d2 * (locX N K E_z δ z u) ^ (m - 1)) * wallBlockWeight ha hN Δ₀ y u) box := by
      rw [show (fun u ↦ (C_d1 * (locX N K E_z δ z u) ^ (m - 2) +
            C_d2 * (locX N K E_z δ z u) ^ (m - 1)) * wallBlockWeight ha hN Δ₀ y u) =
          fun u ↦ C_d1 * ((locX N K E_z δ z u) ^ (m - 2) * wallBlockWeight ha hN Δ₀ y u) +
            C_d2 * ((locX N K E_z δ z u) ^ (m - 1) * wallBlockWeight ha hN Δ₀ y u)
        from funext fun u ↦ by ring]
      exact ((integrableOn_locX_pow_closedBox ha hN hδ hz_im).const_mul _).add
        ((integrableOn_locX_pow_closedBox ha hN hδ hz_im).const_mul _)
    rw [hconst]
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hRHS_int.const_mul (2 / (N : ℂ) ^ 2) |>.congr
        (ae_of_all _ fun u ↦ by dsimp; ring)).norm hnorm_int
        (measurableSet_closedBox K _ _) fun u _ ↦ hpt u)
  have hrem_bd :
      ‖∫ u in box, F u * locCRem N K y E_z δ z u * (wallBlockWeight ha hN Δ₀ y u : ℂ)‖ ≤
      ∫ u in box, (C_rem0 * (locX N K E_z δ z u) ^ (m - 1) +
          C_m * (locX N K E_z δ z u) ^ m) * wallBlockWeight ha hN Δ₀ y u := by
    have hpt : ∀ u : Fin K → ℝ,
        ‖F u * locCRem N K y E_z δ z u * (wallBlockWeight ha hN Δ₀ y u : ℂ)‖ ≤
        (C_rem0 * (locX N K E_z δ z u) ^ (m - 1) + C_m * (locX N K E_z δ z u) ^ m) *
          wallBlockWeight ha hN Δ₀ y u := fun u ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u)]
      exact mul_le_mul_of_nonneg_right
        (norm_locF_mul_locCRem_le hN1 (by omega) hδ hz_re hz_im hsep u)
        (wallBlockWeight_nonneg ha hN Δ₀ hy u)
    have hnorm_int : IntegrableOn (fun u ↦ (C_rem0 * (locX N K E_z δ z u) ^ (m - 1) +
          C_m * (locX N K E_z δ z u) ^ m) * wallBlockWeight ha hN Δ₀ y u) box := by
      rw [show (fun u ↦ (C_rem0 * (locX N K E_z δ z u) ^ (m - 1) +
            C_m * (locX N K E_z δ z u) ^ m) * wallBlockWeight ha hN Δ₀ y u) =
          fun u ↦ C_rem0 * ((locX N K E_z δ z u) ^ (m - 1) * wallBlockWeight ha hN Δ₀ y u) +
            C_m * ((locX N K E_z δ z u) ^ m * wallBlockWeight ha hN Δ₀ y u)
        from funext fun u ↦ by ring]
      exact ((integrableOn_locX_pow_closedBox ha hN hδ hz_im).const_mul _).add
        ((integrableOn_locX_pow_closedBox ha hN hδ hz_im).const_mul _)
    have hF_rem_int' : IntegrableOn (fun u ↦ F u * locCRem N K y E_z δ z u *
        (wallBlockWeight ha hN Δ₀ y u : ℂ)) box := hnorm_int.mono'
      ((((continuous_locF hN1 hδ hz_im hm_ext).measurable.mul (measurable_locCRem hδ hz_im)).mul
        (Complex.continuous_ofReal.comp
          (continuous_wallBlockWeight ha hN Δ₀ y)).measurable).aestronglyMeasurable)
      (ae_of_all _ hpt)
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hF_rem_int'.norm hnorm_int (measurableSet_closedBox K _ _)
        fun u _ ↦ hpt u)
  have hwall_bd :
      ‖(2 / (N : ℂ) ^ 2) * ∫ u in box,
        F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)‖ ≤ E_wall * (condBlockZ ha hN y).toReal := by
    have hwall_re := setIntegral_abs_wallDiv_le ha hN hΔ hy hCw hCw_bd hφre_m
      (by positivity : 0 ≤ M_φ) (fun _ t _ ↦ (Complex.abs_re_le_norm _).trans (hφ_bd_g t))
    have hwall_im := setIntegral_abs_wallDiv_le ha hN hΔ hy hCw hCw_bd hφim_m
      (by positivity : 0 ≤ M_φ) (fun _ t _ ↦ (Complex.abs_im_le_norm _).trans (hφ_bd_g t))
    have hpt_wall : ∀ u : Fin K → ℝ,
        ‖F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)‖ ≤
        M_X ^ (m - 1) * (
          |∑ j : Fin K, φre (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
            wallBlockWeight ha hN Δ₀ y u +
          |∑ j : Fin K, φim (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
            wallBlockWeight ha hN Δ₀ y u) := fun u ↦ by
      have hw_nn := wallBlockWeight_nonneg ha hN Δ₀ hy u
      have hdiv_bd : ‖blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u‖ ≤
          |∑ j : Fin K, φre (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| +
          |∑ j : Fin K, φim (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| := by
        have hre_eq : (blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u).re =
            -(∑ j : Fin K, φre (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)) := by
          rw [blockDivWallComplex_def, Complex.re_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            blockScoreWall_def]; dsimp only [φre]; ring
        have him_eq : (blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u).im =
            -(∑ j : Fin K, φim (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)) := by
          rw [blockDivWallComplex_def, Complex.im_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
            blockScoreWall_def]; dsimp only [φim]; ring
        exact (Complex.norm_le_abs_re_add_abs_im _).trans_eq <| by
          rw [hre_eq, him_eq, abs_neg, abs_neg]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
      calc ‖F u‖ * ‖blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u‖ *
            wallBlockWeight ha hN Δ₀ y u
          ≤ M_X ^ (m - 1) * (_ + _) * wallBlockWeight ha hN Δ₀ y u :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hF_bd_global u) hdiv_bd
              (norm_nonneg _) (by positivity)) hw_nn
        _ = _ := by ring
    have hw_abs : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ t, |φ t| ≤ M_φ) →
        IntegrableOn (fun u ↦ |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
            wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
          wallBlockWeight ha hN Δ₀ y u) box := fun φ hφ_m hφ_b ↦ by
      have h1 := integrableOn_blockDivWall_mul_wallBlockWeight ha hN hΔ hy hφ_m
        (by positivity : 0 ≤ M_φ) fun _ t _ ↦ hφ_b t
      rw [show (fun u ↦ |∑ j : Fin K, φ (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
            wallBlockWeight ha hN Δ₀ y u) =
          fun u ↦ |blockDivWall (le_of_lt hN) Δ₀ φ u * wallBlockWeight ha hN Δ₀ y u|
        from funext fun u ↦ by
          rw [abs_mul, abs_of_nonneg (wallBlockWeight_nonneg ha hN Δ₀ hy u), blockDivWall_def]
          congr 1; rw [← abs_neg, ← Finset.sum_neg_distrib]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [blockScoreWall_def]; ring]
      exact h1.abs
    have hw_abs1 := hw_abs φre hφre_m fun t ↦ (Complex.abs_re_le_norm _).trans (hφ_bd_g t)
    have hw_abs2 := hw_abs φim hφim_m fun t ↦ (Complex.abs_im_le_norm _).trans (hφ_bd_g t)
    have hint_le : ‖∫ u in box, F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
          (wallBlockWeight ha hN Δ₀ y u : ℂ)‖ ≤
        M_X ^ (m - 1) * (2 * ((K : ℝ) * (M_φ / Δ₀) * C_wall *
          (condBlockZ ha hN y).toReal * p_bad)) := by
      calc ‖∫ u in box, F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
              (wallBlockWeight ha hN Δ₀ y u : ℂ)‖
          ≤ ∫ u in box, ‖F u * blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
              (wallBlockWeight ha hN Δ₀ y u : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in box, M_X ^ (m - 1) * (
              |∑ j : Fin K, φre (u j) * (1 / Δ₀) *
                  wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
                wallBlockWeight ha hN Δ₀ y u +
              |∑ j : Fin K, φim (u j) * (1 / Δ₀) *
                  wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
                wallBlockWeight ha hN Δ₀ y u) :=
            setIntegral_mono_on hwall_int.norm ((hw_abs1.add hw_abs2).const_mul _)
              (measurableSet_closedBox K _ _) fun u _ ↦ hpt_wall u
        _ = M_X ^ (m - 1) * ((∫ u in box, |∑ j : Fin K, φre (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
              wallBlockWeight ha hN Δ₀ y u) +
            (∫ u in box, |∑ j : Fin K, φim (u j) * (1 / Δ₀) *
              wallPhiDeriv ((u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)) / Δ₀)| *
              wallBlockWeight ha hN Δ₀ y u)) := by
            rw [integral_const_mul, integral_add hw_abs1 hw_abs2]
        _ ≤ M_X ^ (m - 1) * (2 * ((K : ℝ) * (M_φ / Δ₀) * C_wall *
              (condBlockZ ha hN y).toReal * p_bad)) :=
            mul_le_mul_of_nonneg_left (by dsimp only [p_bad]; linarith [hwall_re, hwall_im])
              (by positivity)
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_pow, Complex.norm_natCast]
    calc (2 / (N : ℝ) ^ 2) * ‖∫ u in box, F u *
            blockDivWallComplex (le_of_lt hN) Δ₀ (locPhi E_z δ z) u *
            (wallBlockWeight ha hN Δ₀ y u : ℂ)‖
        ≤ (2 / (N : ℝ) ^ 2) * (M_X ^ (m - 1) * (2 * ((K : ℝ) * (M_φ / Δ₀) * C_wall *
            (condBlockZ ha hN y).toReal * p_bad))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = E_wall * (condBlockZ ha hN y).toReal := by
          dsimp only [E_wall, M_φ]; field_simp [hN_pos.ne', hz_im.ne', hΔ.ne']; ring
  have hLHS_norm :
      (∫ u in box, (locX N K E_z δ z u) ^ (m + 1) * wallBlockWeight ha hN Δ₀ y u) ≤
      (∫ u in box, (C_d1 * (locX N K E_z δ z u) ^ (m - 2) +
          C_d2 * (locX N K E_z δ z u) ^ (m - 1)) * wallBlockWeight ha hN Δ₀ y u) +
        (∫ u in box, (C_rem0 * (locX N K E_z δ z u) ^ (m - 1) +
          C_m * (locX N K E_z δ z u) ^ m) * wallBlockWeight ha hN Δ₀ y u) +
        E_wall * (condBlockZ ha hN y).toReal := by
    have him_split := congrArg Complex.im hsplit_ibp
    rw [hLHS_im] at him_split; simp only [Complex.add_im] at him_split
    have h1 := (le_abs_self _).trans (Complex.abs_im_le_norm _) |>.trans hRHS_bd
    have h2 := (le_abs_self _).trans (Complex.abs_im_le_norm _) |>.trans hwall_bd
    have h3 := (neg_le_abs _).trans (Complex.abs_im_le_norm _) |>.trans hrem_bd
    linarith
  obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hy
  have hZ_pos : 0 < (condBlockZ ha hN y).toReal := ENNReal.toReal_pos hZp.ne' hZn
  set Z : ℝ := (condBlockZ ha hN y).toReal
  set W : (Fin K → ℝ) → ℝ := wallFactor (le_of_lt hN) Δ₀
  have hW_int : ∀ p : ℕ, Integrable (fun u ↦ (locX N K E_z δ z u) ^ p * W u) σ := fun p ↦
    Integrable.of_bound
      (((continuous_locX hδ hz_im).pow p).mul
        (continuous_wallFactor (le_of_lt hN) Δ₀)).aestronglyMeasurable
      (M_X ^ p) (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (locX_nonneg hz_im.le u) p)
          (wallFactor_nonneg _ _ u))]
        exact (mul_le_mul (hX_bd p u) (wallFactor_le_one _ _ u)
          (wallFactor_nonneg _ _ u) (by positivity)).trans_eq (mul_one _))
  have hW_eq : ∀ p : ℕ,
      (∫ u in box, (locX N K E_z δ z u) ^ p * wallBlockWeight ha hN Δ₀ y u) / Z =
      ∫ u, (locX N K E_z δ z u) ^ p * W u ∂σ := fun p ↦
    (integral_mul_wallFactor_eq_div_setIntegral ha hN Δ₀ hy
      ((continuous_locX hδ hz_im).pow p) (M := M_X ^ p) fun u ↦ by
        dsimp only [Pi.pow_apply]
        rw [abs_of_nonneg (pow_nonneg (locX_nonneg hz_im.le u) p)]; exact hX_bd p u).symm
  have hW_le : ∀ p : ℕ, ∫ u, (locX N K E_z δ z u) ^ p * W u ∂σ ≤
      ∫ u, (locX N K E_z δ z u) ^ p ∂σ := fun p ↦
    integral_mono (hW_int p) (hX_int p) fun u ↦
      mul_le_of_le_one_right (pow_nonneg (locX_nonneg hz_im.le u) p) (wallFactor_le_one _ _ u)
  have hbox_le_div :
      ∫ u, (locX N K E_z δ z u) ^ (m + 1) * W u ∂σ ≤
      C_d1 * ∫ u, (locX N K E_z δ z u) ^ (m - 2) ∂σ +
      C_m1 * ∫ u, (locX N K E_z δ z u) ^ (m - 1) ∂σ +
      C_m * ∫ u, (locX N K E_z δ z u) ^ m ∂σ + E_wall := by
    have hdiv := div_le_div_of_nonneg_right hLHS_norm hZ_pos.le
    rw [hW_eq (m + 1),
      show (fun u ↦ (C_d1 * (locX N K E_z δ z u) ^ (m - 2) +
            C_d2 * (locX N K E_z δ z u) ^ (m - 1)) * wallBlockWeight ha hN Δ₀ y u) =
          fun u ↦ C_d1 * ((locX N K E_z δ z u) ^ (m - 2) * wallBlockWeight ha hN Δ₀ y u) +
            C_d2 * ((locX N K E_z δ z u) ^ (m - 1) * wallBlockWeight ha hN Δ₀ y u)
        from funext fun u ↦ by ring,
      integral_add ((integrableOn_locX_pow_closedBox ha hN hδ hz_im).const_mul _)
        ((integrableOn_locX_pow_closedBox ha hN hδ hz_im).const_mul _),
      integral_const_mul, integral_const_mul,
      show (fun u ↦ (C_rem0 * (locX N K E_z δ z u) ^ (m - 1) +
            C_m * (locX N K E_z δ z u) ^ m) * wallBlockWeight ha hN Δ₀ y u) =
          fun u ↦ C_rem0 * ((locX N K E_z δ z u) ^ (m - 1) * wallBlockWeight ha hN Δ₀ y u) +
            C_m * ((locX N K E_z δ z u) ^ m * wallBlockWeight ha hN Δ₀ y u)
        from funext fun u ↦ by ring,
      integral_add ((integrableOn_locX_pow_closedBox ha hN hδ hz_im).const_mul _)
        ((integrableOn_locX_pow_closedBox ha hN hδ hz_im).const_mul _),
      integral_const_mul, integral_const_mul] at hdiv
    let J (p : ℕ) := ∫ u in box, (locX N K E_z δ z u) ^ p * wallBlockWeight ha hN Δ₀ y u
    calc ∫ u, (locX N K E_z δ z u) ^ (m + 1) * W u ∂σ
        ≤ (C_d1 * J (m - 2) + C_d2 * J (m - 1) + (C_rem0 * J (m - 1) +
            C_m * J m) + E_wall * Z) / Z := hdiv
      _ = C_d1 * (J (m - 2) / Z) + C_m1 * (J (m - 1) / Z) + C_m * (J m / Z) + E_wall := by
          dsimp only [C_m1]; field_simp [hZ_pos.ne']; ring
      _ = C_d1 * (∫ u, (locX N K E_z δ z u) ^ (m - 2) * W u ∂σ) +
          C_m1 * (∫ u, (locX N K E_z δ z u) ^ (m - 1) * W u ∂σ) +
          C_m * (∫ u, (locX N K E_z δ z u) ^ m * W u ∂σ) + E_wall := by simp only [J, hW_eq]
      _ ≤ C_d1 * ∫ u, (locX N K E_z δ z u) ^ (m - 2) ∂σ +
          C_m1 * ∫ u, (locX N K E_z δ z u) ^ (m - 1) ∂σ +
          C_m * ∫ u, (locX N K E_z δ z u) ^ m ∂σ + E_wall :=
          add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (hW_le _) (by positivity))
            (mul_le_mul_of_nonneg_left (hW_le _) (by positivity)))
            (mul_le_mul_of_nonneg_left (hW_le _) (by positivity))) le_rfl
  have hX1W_int : Integrable (fun u ↦ (locX N K E_z δ z u) ^ (m + 1) * (1 - W u)) σ :=
    ((hX_int (m + 1)).sub (hW_int (m + 1))).congr (ae_of_all _ fun u ↦ by dsimp; ring)
  have htail_bd : ∫ u, (locX N K E_z δ z u) ^ (m + 1) * (1 - W u) ∂σ ≤ E_tail := by
    obtain ⟨hlo, _⟩ := one_sub_tail_le_integral_wallFactor ha hN hΔ hy
    have hw_int : Integrable W σ :=
      Integrable.of_bound (continuous_wallFactor (le_of_lt hN) Δ₀).aestronglyMeasurable 1
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (wallFactor_nonneg _ _ u)]
          exact wallFactor_le_one _ _ u)
    have h1mW : ∫ u, (1 - W u) ∂σ ≤ p_bad := by
      rw [integral_sub (integrable_const 1) hw_int, integral_const, probReal_univ,
        smul_eq_mul, mul_one]
      dsimp only [p_bad]; linarith [hlo]
    calc ∫ u, (locX N K E_z δ z u) ^ (m + 1) * (1 - W u) ∂σ
        ≤ ∫ u, M_X ^ (m + 1) * (1 - W u) ∂σ :=
          integral_mono hX1W_int (((integrable_const 1).sub hw_int).const_mul _) fun u ↦
            mul_le_mul_of_nonneg_right (hX_bd (m + 1) u)
              (sub_nonneg.mpr (wallFactor_le_one _ _ u))
      _ = M_X ^ (m + 1) * ∫ u, (1 - W u) ∂σ := integral_const_mul _ _
      _ ≤ M_X ^ (m + 1) * p_bad := mul_le_mul_of_nonneg_left h1mW (by positivity)
      _ = E_tail := rfl
  have hfull_eq : ∫ u, (locX N K E_z δ z u) ^ (m + 1) ∂σ =
      (∫ u, (locX N K E_z δ z u) ^ (m + 1) * W u ∂σ) +
      (∫ u, (locX N K E_z δ z u) ^ (m + 1) * (1 - W u) ∂σ) := by
    rw [← integral_add (hW_int (m + 1)) hX1W_int]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  have hy_gen : ∀ (C K_c : ℝ) (p : ℕ), 0 ≤ C → p ≤ m →
      K_c = C * (max 1 (8 * C)) ^ p →
      C * ∫ u, (locX N K E_z δ z u) ^ p ∂σ ≤
        (1 / 8 : ℝ) * ∫ u, (locX N K E_z δ z u) ^ (m + 1) ∂σ + K_c := by
    intro C K_c p hC hp hKc
    have hpt : ∀ u, C * (locX N K E_z δ z u) ^ p ≤
        (1 / 8 : ℝ) * (locX N K E_z δ z u) ^ (m + 1) + K_c := fun u ↦ by
      rw [hKc, show 8 * C = C / (1 / 8 : ℝ) by ring]
      exact const_mul_pow_le_eps_pow_succ (m := m) (a := p) hp hC
        (by norm_num : (0 : ℝ) < 1 / 8) (locX_nonneg hz_im.le u)
    calc C * ∫ u, (locX N K E_z δ z u) ^ p ∂σ
        = ∫ u, C * (locX N K E_z δ z u) ^ p ∂σ := (integral_const_mul _ _).symm
      _ ≤ ∫ u, ((1 / 8 : ℝ) * (locX N K E_z δ z u) ^ (m + 1) + K_c) ∂σ :=
          integral_mono ((hX_int p).const_mul _)
            (((hX_int (m + 1)).const_mul _).add (integrable_const K_c)) hpt
      _ = (1 / 8 : ℝ) * ∫ u, (locX N K E_z δ z u) ^ (m + 1) ∂σ + K_c := by
          rw [integral_add ((hX_int (m + 1)).const_mul _) (integrable_const K_c),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hy1 := hy_gen C_d1 K_1 (m - 2) (by positivity) (by omega) rfl
  have hy2 := hy_gen C_m1 K_2 (m - 1) (by positivity) (by omega) rfl
  have hy3 := hy_gen C_m K_3 m (by positivity) (by omega) rfl
  change ∫ u, (locX N K E_z δ z u) ^ (m + 1) ∂σ ≤
    (8 / 5 : ℝ) * (K_1 + K_2 + K_3 + E_wall + E_tail)
  linarith [hfull_eq, hbox_le_div, htail_bd, hy1, hy2, hy3]

end

end PaperLib.Probability.RandomMatrixUniversality

end
