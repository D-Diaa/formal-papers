module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryHankelSign
public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryLOEIdentity
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreEdge
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLOEDet
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLUEDet
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartEdgeScaling
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartEigenvalueLaw

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Soft-Edge Tracy–Widom `F₁` / `F₂` Convergence for Real and Complex Gaussian Wishart

This module completes the (under standard Lean axioms) soft-edge convergence of the Laguerre
Orthogonal Ensemble
(`β = 1`, real Gaussian Wishart) and Laguerre Unitary Ensemble (`β = 2`, complex Gaussian Wishart)
to the Tracy–Widom `F₁` (`tracyWidomGOECdf`) and `F₂` (`tracyWidomGUECdf`) laws:

* `ProbabilityTheory.tendsto_laguerreLOE_ratio_edge_even`: soft-edge convergence of the exact
  even-`N` Laguerre LOE CDF ratio to `tracyWidomGOECdf s`.
* `ProbabilityTheory.tendsto_realGaussianDataMatrix_bbpRescaled_tracyWidomGOE`: unconditional
  soft-edge convergence of the BBP-rescaled top eigenvalue of real Gaussian sample covariance
  matrices (`realGaussianDataMatrix (pDim n) n`) to `tracyWidomGOECdf s` for every `γ > 0`
  (covering `γ < 1`, `γ = 1`, `γ > 1`, and all parities).
* `ProbabilityTheory.tendsto_complexGaussianDataMatrix_bbpRescaled_tracyWidomGUE`: unconditional
  soft-edge convergence of the BBP-rescaled top eigenvalue of complex Gaussian sample covariance
  matrices (`complexGaussianDataMatrix (pDim n) n`) to `tracyWidomGUECdf s` for every `γ > 0`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### Part 1: Exact total-integral normalization via Gamma log-convexity and duplication -/

private lemma gautschi_gamma_ratio {x : ℝ} (hx : 1 / 2 < x) :
    Real.sqrt ((x + 1 / 2) / x) ≤
        Real.sqrt (x + 1 / 2) * (Real.Gamma x / Real.Gamma (x + 1 / 2)) ∧
      Real.sqrt (x + 1 / 2) * (Real.Gamma x / Real.Gamma (x + 1 / 2)) ≤
        Real.sqrt ((x + 1 / 2) / (x - 1 / 2)) := by
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 1 / 2 := by linarith
  have hxp : 0 < x + 1 / 2 := by linarith
  have hG0 : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have hGm : 0 < Real.Gamma (x - 1 / 2) := Real.Gamma_pos_of_pos hxm
  have hGp : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos hxp
  have hG1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hconv := Real.convexOn_log_Gamma.2
  have hlow_log : Real.log (Real.Gamma (x + 1 / 2)) ≤
      (1 / 2 : ℝ) * Real.log (Real.Gamma x) + (1 / 2 : ℝ) * Real.log (Real.Gamma (x + 1)) := by
    have h := hconv (Set.mem_Ioi.mpr hx0) (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Function.comp_apply, smul_eq_mul] at h
    rwa [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) = x + 1 / 2 by ring] at h
  have hlow_sq : Real.Gamma (x + 1 / 2) ^ 2 ≤ x * Real.Gamma x ^ 2 := by
    have hexp := Real.exp_le_exp.mpr (by linarith : 2 * Real.log (Real.Gamma (x + 1 / 2)) ≤
      Real.log (Real.Gamma x) + Real.log (Real.Gamma (x + 1)))
    rw [Real.exp_add, Real.exp_log hG0, Real.exp_log hG1, Real.Gamma_add_one hx0.ne'] at hexp
    have h2 : Real.exp (2 * Real.log (Real.Gamma (x + 1 / 2))) = Real.Gamma (x + 1 / 2) ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hGp, sq]
    rw [h2] at hexp; linarith
  have hlow_rat : 1 / Real.sqrt x ≤ Real.Gamma x / Real.Gamma (x + 1 / 2) := by
    have hle : Real.Gamma (x + 1 / 2) ≤ Real.sqrt x * Real.Gamma x := by
      have hsq : Real.Gamma (x + 1 / 2) ^ 2 ≤ (Real.sqrt x * Real.Gamma x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx0.le]; exact hlow_sq
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg x) hG0.le)
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hx0) hGp]
    nlinarith
  have hhi_log : Real.log (Real.Gamma x) ≤
      (1 / 2 : ℝ) * Real.log (Real.Gamma (x - 1 / 2)) +
        (1 / 2 : ℝ) * Real.log (Real.Gamma (x + 1 / 2)) := by
    have h := hconv (Set.mem_Ioi.mpr hxm) (Set.mem_Ioi.mpr hxp)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [Function.comp_apply, smul_eq_mul] at h
    rwa [show (1 / 2 : ℝ) * (x - 1 / 2) + (1 / 2 : ℝ) * (x + 1 / 2) = x by ring] at h
  have hhi_sq : (x - 1 / 2) * Real.Gamma x ^ 2 ≤ Real.Gamma (x + 1 / 2) ^ 2 := by
    have hexp := Real.exp_le_exp.mpr (by linarith : 2 * Real.log (Real.Gamma x) ≤
      Real.log (Real.Gamma (x - 1 / 2)) + Real.log (Real.Gamma (x + 1 / 2)))
    rw [Real.exp_add, Real.exp_log hGm, Real.exp_log hGp] at hexp
    have h2 : Real.exp (2 * Real.log (Real.Gamma x)) = Real.Gamma x ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hG0, sq]
    rw [h2] at hexp
    have hrec : Real.Gamma (x + 1 / 2) = (x - 1 / 2) * Real.Gamma (x - 1 / 2) := by
      have harg : x + 1 / 2 = (x - 1 / 2) + 1 := by ring
      rw [harg, Real.Gamma_add_one hxm.ne']
    nlinarith [hrec]
  have hhi_rat : Real.Gamma x / Real.Gamma (x + 1 / 2) ≤ 1 / Real.sqrt (x - 1 / 2) := by
    have hle : Real.sqrt (x - 1 / 2) * Real.Gamma x ≤ Real.Gamma (x + 1 / 2) := by
      have hsq : (Real.sqrt (x - 1 / 2) * Real.Gamma x) ^ 2 ≤ Real.Gamma (x + 1 / 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hxm.le]; exact hhi_sq
      exact le_of_sq_le_sq hsq hGp.le
    rw [div_le_div_iff₀ hGp (Real.sqrt_pos.mpr hxm)]
    nlinarith
  constructor
  · rw [Real.sqrt_div hxp.le, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hlow_rat (Real.sqrt_nonneg _)
  · rw [Real.sqrt_div hxp.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hhi_rat) (Real.sqrt_nonneg _)

private lemma laguerrePsiTotal_zero (d : ℕ) :
    laguerrePsiTotal d 0 =
      2 ^ (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) / Real.sqrt (d.factorial : ℝ) := by
  rw [laguerrePsiTotal_def]
  have hcongr : ∫ y in Set.Ioi (0 : ℝ), laguerrePsi d 0 y ∂volume =
      (Real.sqrt (d.factorial : ℝ))⁻¹ *
        ∫ y in Set.Ioi (0 : ℝ), y ^ (((d : ℝ) - 1) / 2) * Real.exp (-(y / 2)) ∂volume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [laguerrePsi_def, laguerrePoly_zero, Nat.factorial_zero, Nat.zero_add, Nat.cast_one,
      one_div, Real.sqrt_inv, show -y / 2 = -(y / 2) by ring]
    ring
  rw [hcongr]
  have hsubst : ∫ y in Set.Ioi (0 : ℝ), y ^ (((d : ℝ) - 1) / 2) * Real.exp (-(y / 2)) ∂volume =
      2 ^ (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ ↦ y ^ (((d : ℝ) - 1) / 2) * Real.exp (-(y / 2))) (0 : ℝ)
      (by norm_num : (0 : ℝ) < 2)
    rw [mul_zero, smul_eq_mul] at hcomp
    have hG := Real.Gamma_eq_integral (s := ((d : ℝ) + 1) / 2) (by positivity)
    rw [hG]
    have hrew : ∫ x in Set.Ioi (0 : ℝ), (2 * x) ^ (((d : ℝ) - 1) / 2) *
          Real.exp (-(2 * x / 2)) ∂volume =
        2 ^ (((d : ℝ) - 1) / 2) *
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (((d : ℝ) + 1) / 2 - 1) ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Set.mem_Ioi.mp hx).le,
        show -(2 * x / 2) = -x by ring,
        show ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 by ring]
      ring
    rw [hrew] at hcomp
    have hpow : (2 : ℝ) ^ (((d : ℝ) + 1) / 2) = 2 * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := by
      calc (2 : ℝ) ^ (((d : ℝ) + 1) / 2)
          = (2 : ℝ) ^ ((1 : ℝ) + ((d : ℝ) - 1) / 2) := by congr 1; ring
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := Real.rpow_add two_pos 1 _
        _ = 2 * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := by rw [Real.rpow_one]
    rw [hpow]; linarith [hcomp]
  rw [hsubst]; ring

private lemma laguerrePsiTotal_even_pos_and_sq {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    0 < laguerrePsiTotal d (2 * m) ∧
      (laguerrePsiTotal d (2 * m)) ^ 2 =
        2 * (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1)) *
          (Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) /
            Real.Gamma ((m : ℝ) + 1 + (d : ℝ) / 2)) := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, laguerrePsiTotal_zero]
    have hG1 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have hpos : 0 < 2 ^ (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) /
        Real.sqrt (d.factorial : ℝ) := by positivity
    refine ⟨hpos, ?_⟩
    have hdup := Real.Gamma_mul_Gamma_add_half (((d : ℝ) + 1) / 2)
    have h2s : 2 * (((d : ℝ) + 1) / 2) = (d : ℝ) + 1 := by ring
    have hs2 : ((d : ℝ) + 1) / 2 + 1 / 2 = 1 + (d : ℝ) / 2 := by ring
    rw [h2s, hs2, Real.Gamma_nat_eq_factorial] at hdup
    have hG2 : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h2pow : (2 ^ (((d : ℝ) + 1) / 2)) ^ 2 = 2 * (2 : ℝ) ^ (d : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        show ((d : ℝ) + 1) / 2 * (2 : ℕ) = 1 + (d : ℝ) by push_cast; ring,
        Real.rpow_add two_pos, Real.rpow_one]
    have h2neg : (2 : ℝ) ^ (1 - ((d : ℝ) + 1)) = ((2 : ℝ) ^ (d : ℝ))⁻¹ := by
      rw [show 1 - ((d : ℝ) + 1) = -(d : ℝ) by ring, Real.rpow_neg zero_le_two]
    rw [h2neg] at hdup
    have h2d_pos : 0 < (2 : ℝ) ^ (d : ℝ) := Real.rpow_pos_of_pos two_pos _
    have hdup2 : (2 : ℝ) ^ (d : ℝ) * Real.Gamma (((d : ℝ) + 1) / 2) *
        Real.Gamma (1 + (d : ℝ) / 2) = (d.factorial : ℝ) * Real.sqrt Real.pi := by
      calc (2 : ℝ) ^ (d : ℝ) * Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma (1 + (d : ℝ) / 2)
          = (2 : ℝ) ^ (d : ℝ) * (Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma (1 + (d : ℝ) / 2)) :=
            mul_assoc _ _ _
        _ = (2 : ℝ) ^ (d : ℝ) * ((d.factorial : ℝ) * ((2 : ℝ) ^ (d : ℝ))⁻¹ * Real.sqrt Real.pi) :=
            by rw [hdup]
        _ = ((2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (d : ℝ))⁻¹) *
              ((d.factorial : ℝ) * Real.sqrt Real.pi) := by ring
        _ = (d.factorial : ℝ) * Real.sqrt Real.pi := by rw [mul_inv_cancel₀ h2d_pos.ne', one_mul]
    rw [div_pow, mul_pow, h2pow, Real.sq_sqrt hfac.le, Nat.cast_zero, zero_add, zero_add, zero_add,
      Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
    rw [div_eq_iff hfac.ne']
    have hG2_ne : Real.Gamma (1 + (d : ℝ) / 2) ≠ 0 := hG2.ne'
    apply mul_right_cancel₀ hG2_ne
    calc 2 * (2 : ℝ) ^ (d : ℝ) * Real.Gamma (((d : ℝ) + 1) / 2) ^ 2 * Real.Gamma (1 + (d : ℝ) / 2)
        = 2 * Real.Gamma (((d : ℝ) + 1) / 2) *
            ((2 : ℝ) ^ (d : ℝ) * Real.Gamma (((d : ℝ) + 1) / 2) * Real.Gamma (1 + (d : ℝ) / 2)) :=
          by ring
      _ = 2 * Real.Gamma (((d : ℝ) + 1) / 2) * ((d.factorial : ℝ) * Real.sqrt Real.pi) := by
          rw [hdup2]
      _ = 2 * Real.sqrt Real.pi * (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 + (d : ℝ) / 2)) *
            (d.factorial : ℝ) * Real.Gamma (1 + (d : ℝ) / 2) := by
          field_simp [hG2_ne]
  | succ m ih =>
    obtain ⟨hpos_m, hsq_m⟩ := ih
    have hrec := laguerreRecCoeff_mul_laguerrePsiTotal hd (2 * m + 1)
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    have hadd : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    rw [hsub, hadd] at hrec
    have ha1 : 0 < laguerreRecCoeff d (2 * m + 1) := laguerreRecCoeff_pos (by omega)
    have ha2 : 0 < laguerreRecCoeff d (2 * (m + 1)) := laguerreRecCoeff_pos (by omega)
    have hpos_next : 0 < laguerrePsiTotal d (2 * (m + 1)) := by nlinarith [mul_pos ha1 hpos_m]
    refine ⟨hpos_next, ?_⟩
    have hsq_eq : (laguerreRecCoeff d (2 * (m + 1))) ^ 2 * (laguerrePsiTotal d (2 * (m + 1))) ^ 2 =
        (laguerreRecCoeff d (2 * m + 1)) ^ 2 * (laguerrePsiTotal d (2 * m)) ^ 2 := by
      rw [← mul_pow, ← mul_pow, hrec]
    have ha2_sq : (laguerreRecCoeff d (2 * (m + 1))) ^ 2 =
        4 * ((m : ℝ) + 1) * ((m : ℝ) + 1 + (d : ℝ) / 2) := by
      rw [laguerreRecCoeff_def, Real.sq_sqrt (by positivity)]; push_cast; ring
    have ha1_sq : (laguerreRecCoeff d (2 * m + 1)) ^ 2 =
        4 * ((m : ℝ) + 1 / 2) * ((m : ℝ) + ((d : ℝ) + 1) / 2) := by
      rw [laguerreRecCoeff_def, Real.sq_sqrt (by positivity)]; push_cast; ring
    rw [ha2_sq, ha1_sq, hsq_m] at hsq_eq
    have hG1 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) =
        ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
      rw [show (((m + 1 : ℕ) : ℝ) + 1 / 2) = ((m : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hG2 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) =
        ((m : ℝ) + 1) * Real.Gamma ((m : ℝ) + 1) := by
      rw [show (((m + 1 : ℕ) : ℝ) + 1) = ((m : ℝ) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hG3 : Real.Gamma (((m + 1 : ℕ) : ℝ) + ((d : ℝ) + 1) / 2) =
        ((m : ℝ) + ((d : ℝ) + 1) / 2) * Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) := by
      rw [show (((m + 1 : ℕ) : ℝ) + ((d : ℝ) + 1) / 2) =
          ((m : ℝ) + ((d : ℝ) + 1) / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have hG4 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 + (d : ℝ) / 2) =
        ((m : ℝ) + 1 + (d : ℝ) / 2) * Real.Gamma ((m : ℝ) + 1 + (d : ℝ) / 2) := by
      rw [show (((m + 1 : ℕ) : ℝ) + 1 + (d : ℝ) / 2) =
          ((m : ℝ) + 1 + (d : ℝ) / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [hG1, hG2, hG3, hG4]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmd : (0 : ℝ) < (m : ℝ) + 1 + (d : ℝ) / 2 := by positivity
    have hG2_ne : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hm1).ne'
    have hG4_ne : Real.Gamma ((m : ℝ) + 1 + (d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hmd).ne'
    have hcoeff_ne : 4 * ((m : ℝ) + 1) * ((m : ℝ) + 1 + (d : ℝ) / 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hcoeff_ne
    rw [hsq_eq]
    field_simp [hm1.ne', hmd.ne', hG2_ne, hG4_ne]

private lemma laguerrePsiTotal_odd {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    laguerrePsiTotal d (2 * m + 1) = 0 := by
  induction m with
  | zero =>
    have h := laguerreRecCoeff_mul_laguerrePsiTotal hd 0
    rw [laguerreRecCoeff_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (laguerreRecCoeff_pos le_rfl).ne'
  | succ m ih =>
    have h := laguerreRecCoeff_mul_laguerrePsiTotal hd (2 * m + 2)
    have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    have hadd : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
    rw [hsub, hadd, ih, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (laguerreRecCoeff_pos (by omega)).ne'

private lemma half_sqrt_recCoeff_mul_psiTotal_sq_bounds {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    1 ≤ ((1 / 2 : ℝ) * laguerreRecCoeff d (2 * (m + 1)) ^ (1 / 2 : ℝ) *
        laguerrePsiTotal d (2 * m)) ^ 2 ∧
      ((1 / 2 : ℝ) * laguerreRecCoeff d (2 * (m + 1)) ^ (1 / 2 : ℝ) *
        laguerrePsiTotal d (2 * m)) ^ 2 ≤ ((m : ℝ) + 1) / (m : ℝ) := by
  have ha_pos : 0 < laguerreRecCoeff d (2 * (m + 1)) := laguerreRecCoeff_pos (by omega)
  have ha_sq : (laguerreRecCoeff d (2 * (m + 1)) ^ (1 / 2 : ℝ)) ^ 2 =
      laguerreRecCoeff d (2 * (m + 1)) := by
    rw [sq, ← Real.rpow_add ha_pos]; norm_num
  have ha_eq : laguerreRecCoeff d (2 * (m + 1)) =
      2 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1 + (d : ℝ) / 2) := by
    rw [laguerreRecCoeff_def, mul_assoc,
      ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    have harg : ((2 * (m + 1) : ℕ) : ℝ) * ((2 * (m + 1) + d : ℕ) : ℝ) =
        4 * (((m : ℝ) + 1) * ((m : ℝ) + 1 + (d : ℝ) / 2)) := by push_cast; ring
    rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  rw [mul_pow, mul_pow, ha_sq, (laguerrePsiTotal_even_pos_and_sq hd m).2, ha_eq]
  have hrew : (1 / 2 : ℝ) ^ 2 *
        (2 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1 + (d : ℝ) / 2)) *
        (2 * (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1)) *
          (Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) /
            Real.Gamma ((m : ℝ) + 1 + (d : ℝ) / 2))) =
      (Real.sqrt ((m : ℝ) + 1 / 2 + 1 / 2) *
          (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2 + 1 / 2))) *
        (Real.sqrt ((m : ℝ) + ((d : ℝ) + 1) / 2 + 1 / 2) *
          (Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) /
            Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2 + 1 / 2))) := by
    have h1 : (m : ℝ) + 1 / 2 + 1 / 2 = (m : ℝ) + 1 := by ring
    have h2 : (m : ℝ) + ((d : ℝ) + 1) / 2 + 1 / 2 = (m : ℝ) + 1 + (d : ℝ) / 2 := by ring
    rw [h1, h2]; ring
  rw [hrew]
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hx1 : (1 / 2 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
  have hx2 : (1 / 2 : ℝ) < (m : ℝ) + ((d : ℝ) + 1) / 2 := by linarith
  obtain ⟨hg1_lo, hg1_hi⟩ := gautschi_gamma_ratio hx1
  obtain ⟨hg2_lo, hg2_hi⟩ := gautschi_gamma_ratio hx2
  constructor
  · have hge1 : 1 ≤ Real.sqrt (((m : ℝ) + 1 / 2 + 1 / 2) / ((m : ℝ) + 1 / 2)) := by
      rw [Real.one_le_sqrt, one_le_div (by positivity)]; linarith
    have hge2 : 1 ≤ Real.sqrt (((m : ℝ) + ((d : ℝ) + 1) / 2 + 1 / 2) /
        ((m : ℝ) + ((d : ℝ) + 1) / 2)) := by
      rw [Real.one_le_sqrt, one_le_div (by positivity)]; linarith
    nlinarith [hge1.trans hg1_lo, hge2.trans hg2_lo]
  · have hle2 : Real.sqrt (((m : ℝ) + ((d : ℝ) + 1) / 2 + 1 / 2) /
        ((m : ℝ) + ((d : ℝ) + 1) / 2 - 1 / 2)) ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) := by
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hfac2_nn : 0 ≤ Real.sqrt ((m : ℝ) + ((d : ℝ) + 1) / 2 + 1 / 2) *
        (Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2) /
          Real.Gamma ((m : ℝ) + ((d : ℝ) + 1) / 2 + 1 / 2)) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le)
    have hg1_hi' : Real.sqrt ((m : ℝ) + 1 / 2 + 1 / 2) *
        (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2 + 1 / 2)) ≤
        Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) := by
      have hrew_r : ((m : ℝ) + 1 / 2 + 1 / 2) / ((m : ℝ) + 1 / 2 - 1 / 2) =
          ((m : ℝ) + 1) / (m : ℝ) := by ring
      rwa [hrew_r] at hg1_hi
    calc _ ≤ Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) * Real.sqrt (((m : ℝ) + 1) / (m : ℝ)) :=
          mul_le_mul hg1_hi' (hg2_hi.trans hle2) hfac2_nn (Real.sqrt_nonneg _)
      _ = ((m : ℝ) + 1) / (m : ℝ) := Real.mul_self_sqrt (by positivity)

private lemma tendsto_half_sqrt_recCoeff_mul_laguerrePsiTotal_even {N d : ℕ → ℕ}
    (heven : ∀ n, Even (N n)) (hd : ∀ n, 1 ≤ d n) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ (1 / 2 : ℝ) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
        laguerrePsiTotal (d n) (N n - 2)) atTop (nhds 1) := by
  have hsq : Tendsto (fun n ↦ ((1 / 2 : ℝ) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
      laguerrePsiTotal (d n) (N n - 2)) ^ 2) atTop (nhds 1) := by
    have hhi_lim : Tendsto (fun n ↦ ((N n : ℝ) / 2) / ((N n : ℝ) / 2 - 1)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n ↦ (1 - 2 / (N n : ℝ))⁻¹) atTop (nhds 1) := by
        have hinv : Tendsto (fun n ↦ 2 / (N n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).inv₀ (by norm_num)
      refine h1.congr' ?_
      filter_upwards [hN.eventually (eventually_ge_atTop 4)] with n hn
      have hNn : (4 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hn
      field_simp [show (N n : ℝ) ≠ 0 by linarith, show (N n : ℝ) / 2 - 1 ≠ 0 by linarith]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
    · filter_upwards [hN.eventually (eventually_ge_atTop 4)] with n hn
      obtain ⟨k, hk⟩ := heven n
      have hk1 : 1 ≤ k - 1 := by omega
      have hNm : N n = 2 * ((k - 1) + 1) := by omega
      have hNsub : N n - 2 = 2 * (k - 1) := by omega
      rw [hNsub, hNm]
      exact (half_sqrt_recCoeff_mul_psiTotal_sq_bounds (hd n) hk1).1
    · filter_upwards [hN.eventually (eventually_ge_atTop 4)] with n hn
      obtain ⟨k, hk⟩ := heven n
      have hk1 : 1 ≤ k - 1 := by omega
      have hNm : N n = 2 * ((k - 1) + 1) := by omega
      have hNsub : N n - 2 = 2 * (k - 1) := by omega
      have hbd := (half_sqrt_recCoeff_mul_psiTotal_sq_bounds (hd n) hk1).2
      have heq : (((k - 1 : ℕ) : ℝ) + 1) / ((k - 1 : ℕ) : ℝ) =
          ((N n : ℝ) / 2) / ((N n : ℝ) / 2 - 1) := by
        rw [hNm]; push_cast; ring
      rw [hNsub, hNm]; exact hbd.trans_eq (by rw [← hNm]; exact heq)
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 4)] with n hn
  obtain ⟨k, hk⟩ := heven n
  have hNsub : N n - 2 = 2 * (k - 1) := by omega
  have hnn : 0 ≤ (1 / 2 : ℝ) * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
      laguerrePsiTotal (d n) (N n - 2) := by
    rw [hNsub]
    have h1 := (laguerrePsiTotal_even_pos_and_sq (hd n) (k - 1)).1
    have h2 : 0 ≤ laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) :=
      Real.rpow_nonneg (laguerreRecCoeff_pos (by omega)).le _
    positivity
  dsimp only [Function.comp_def]
  exact Real.sqrt_sq hnn

private lemma tendsto_recCoeff_pred_div {N d : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ laguerreRecCoeff (d n) (N n - 1) / laguerreRecCoeff (d n) (N n))
      atTop (nhds 1) := by
  have hlo : Tendsto (fun n ↦ 1 - 1 / (N n : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n ↦ 1 / (N n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
    have hNn : (2 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hn
    have hdn : (0 : ℝ) ≤ (d n : ℝ) := Nat.cast_nonneg _
    rw [laguerreRecCoeff_def, laguerreRecCoeff_def, ← Real.sqrt_div (by positivity)]
    have hsq : (1 - 1 / (N n : ℝ)) ^ 2 ≤
        ((N n - 1 : ℕ) : ℝ) * ((N n - 1 + d n : ℕ) : ℝ) /
          ((N n : ℝ) * ((N n + d n : ℕ) : ℝ)) := by
      have h1 : ((N n - 1 : ℕ) : ℝ) = (N n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N n), Nat.cast_one]
      have h2 : ((N n - 1 + d n : ℕ) : ℝ) = (N n : ℝ) + (d n : ℝ) - 1 := by
        rw [Nat.cast_add, h1]; ring
      rw [h1, h2, Nat.cast_add, show 1 - 1 / (N n : ℝ) = ((N n : ℝ) - 1) / (N n : ℝ) by
          field_simp [show (N n : ℝ) ≠ 0 by linarith]]
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (Real.sqrt_sq (by
      have : 1 / (N n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  · filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
    rw [laguerreRecCoeff_def, laguerreRecCoeff_def, div_le_one (Real.sqrt_pos.mpr (by
      have : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast (by omega : 0 < N n)
      positivity))]
    refine Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast Nat.sub_le (N n) 1)
      (by exact_mod_cast Nat.add_le_add_right (Nat.sub_le (N n) 1) (d n))
      (by positivity) (by positivity))

private lemma tendsto_laguerreLOECoeff_div_sqrt {N d : ℕ → ℕ}
    (heven : ∀ n, Even (N n)) (hd : ∀ n, 1 ≤ d n) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ laguerreLOECoeff (d n) (N n) /
        laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ)) atTop (nhds (1 / 2)) := by
  have hprod := ((tendsto_recCoeff_pred_div (d := d) hN).mul
    (tendsto_half_sqrt_recCoeff_mul_laguerrePsiTotal_even heven hd hN)).div_const 2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
  have ha : 0 < laguerreRecCoeff (d n) (N n) := laguerreRecCoeff_pos (by omega)
  have hsq : laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
      laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) = laguerreRecCoeff (d n) (N n) := by
    rw [← Real.rpow_add ha]; norm_num
  have hne : laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos ha _).ne'
  rw [laguerreLOECoeff_def]
  calc laguerreRecCoeff (d n) (N n - 1) / laguerreRecCoeff (d n) (N n) *
          (1 / 2 * laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
            laguerrePsiTotal (d n) (N n - 2)) / 2
      = laguerreRecCoeff (d n) (N n - 1) * laguerrePsiTotal (d n) (N n - 2) *
          laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) /
          (4 * (laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
            laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ))) := by rw [hsq]; ring
    _ = laguerreRecCoeff (d n) (N n - 1) * laguerrePsiTotal (d n) (N n - 2) / 4 /
          laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) := by field_simp [hne]

/-! ### Part 2: Measurability, algebraic scaling, and soft-edge kernel convergence -/

private lemma measurable_laguerrePsi_any (d k : ℕ) : Measurable (laguerrePsi d k) := by
  have heq : laguerrePsi d k = fun x ↦
      Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        laguerrePoly d k x * (x ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x / 2))) := by
    ext x; rw [laguerrePsi_def, show -x / 2 = -(x / 2) by ring]; ring
  rw [heq]
  have hpoly : Measurable (laguerrePoly d k) := by
    have : laguerrePoly d k = fun x ↦ ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ j * ((Nat.choose (k + d) (k - j) : ℝ) / (j.factorial : ℝ))) * x ^ j := by
      ext x; rw [laguerrePoly_def]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_id.pow_const j)
  exact ((measurable_const.mul hpoly).mul
    ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
      (measurable_id.div_const 2).neg)))

private lemma measurable_laguerrePsiVolterra {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Measurable (laguerrePsiVolterra d k) := by
  have hint_glob : Integrable ((Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k)) volume :=
    (integrableOn_laguerrePsi_Ioi hd k).integrable_indicator measurableSet_Ioi
  have heq : laguerrePsiVolterra d k = fun x ↦
      if 0 ≤ x then
        (1 / 2 : ℝ) * laguerrePsiTotal d k -
          ∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k) y
      else (1 / 2 : ℝ) * laguerrePsiTotal d k := by
    ext x
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, laguerrePsiVolterra_eq_tail_sub_half_total hd k hx]
      have h1 := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_laguerrePsi_Ioi hd k) hx
      have h2 : ∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k) y =
          ∫ y in (0 : ℝ)..x, laguerrePsi d k y := by
        rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ Set.indicator_of_mem ht.1 _
      rw [h2]; rw [← laguerrePsiTotal_def] at h1; linarith
    · rw [ite_eq_right hx, laguerrePsiVolterra_def, laguerrePsiTotal_def]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [realSign_of_pos (by linarith [Set.mem_Ioi.mp hy]), one_mul]
  rw [heq]
  have hprim : Measurable (fun x : ℝ ↦
      ∫ y in (0 : ℝ)..x, (Set.Ioi (0 : ℝ)).indicator (laguerrePsi d k) y) :=
    (intervalIntegral.continuous_primitive (fun a b ↦ hint_glob.intervalIntegrable) 0).measurable
  exact Measurable.ite measurableSet_Ici (measurable_const.sub hprim) measurable_const

private lemma measurable_laguerreLOEQKernel {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    Measurable (Function.uncurry (laguerreLOEQKernel d N)) := by
  have heq : Function.uncurry (laguerreLOEQKernel d N) = fun p : ℝ × ℝ ↦
      (∑ j ∈ Finset.range (N - 1), laguerrePsi d j p.1 * (p.2 * laguerrePsi d j p.2)) +
        (laguerreRecCoeff d (N - 1) / 2) * laguerrePsi d (N - 1) p.1 *
          laguerrePsiVolterra d (N - 2) p.2 := by
    ext ⟨x, y⟩; exact laguerreLOEQKernel_def d N x y
  rw [heq]
  have h1 : Measurable (fun p : ℝ × ℝ ↦
      ∑ j ∈ Finset.range (N - 1), laguerrePsi d j p.1 * (p.2 * laguerrePsi d j p.2)) :=
    Finset.measurable_sum _ fun j _ ↦
      ((measurable_laguerrePsi_any d j).comp measurable_fst).mul
        (measurable_snd.mul ((measurable_laguerrePsi_any d j).comp measurable_snd))
  have h2 : Measurable (fun p : ℝ × ℝ ↦
      (laguerreRecCoeff d (N - 1) / 2) * laguerrePsi d (N - 1) p.1 *
        laguerrePsiVolterra d (N - 2) p.2) :=
    (measurable_const.mul ((measurable_laguerrePsi_any d (N - 1)).comp measurable_fst)).mul
      ((measurable_laguerrePsiVolterra hd (N - 2)).comp measurable_snd)
  exact h1.add h2

private lemma measurable_laguerreLOEPKernel {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (t : ℝ) :
    Measurable (Function.uncurry (laguerreLOEPKernel d N t)) := by
  have heq : Function.uncurry (laguerreLOEPKernel d N t) = fun p : ℝ × ℝ ↦
      laguerreLOEQKernel d N p.1 p.2 -
        laguerreLOECoeff d N *
          (laguerreLOEQKernel d N p.1 t + laguerreLOECoeff d N * laguerrePsi d (N - 1) p.1) *
          laguerrePsiVolterra d (N - 1) p.2 := by
    ext ⟨x, y⟩; exact laguerreLOEPKernel_def d N t x y
  rw [heq]
  have hQ := measurable_laguerreLOEQKernel hd N
  have hQt : Measurable (fun u : ℝ ↦ laguerreLOEQKernel d N u t) :=
    hQ.comp (measurable_id.prodMk measurable_const)
  have h2 : Measurable (fun p : ℝ × ℝ ↦
      laguerreLOECoeff d N *
        (laguerreLOEQKernel d N p.1 t + laguerreLOECoeff d N * laguerrePsi d (N - 1) p.1) *
        laguerrePsiVolterra d (N - 1) p.2) :=
    (measurable_const.mul
      ((hQt.comp measurable_fst).add
        (measurable_const.mul ((measurable_laguerrePsi_any d (N - 1)).comp measurable_fst)))).mul
      ((measurable_laguerrePsiVolterra hd (N - 1)).comp measurable_snd)
  exact hQ.sub h2

private lemma laguerreLOEQKernel_scaled_eq {d N : ℕ} (hd : 1 ≤ d)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    laguerreLOEQKernel d N x y =
      Real.sqrt (y / x) * laguerreCDKernel d (N - 1) x y +
        (laguerreRecCoeff d (N - 1) / 2) * laguerrePsi d (N - 1) x *
          ((∫ w in Set.Ioi y, laguerrePsi d (N - 2) w ∂volume) -
            (1 / 2 : ℝ) * laguerrePsiTotal d (N - 2)) := by
  rw [laguerreLOEQKernel_def, laguerreCDKernel_def,
    laguerrePsiVolterra_eq_tail_sub_half_total hd (N - 2) hy.le, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laguerrePhi_eq_sqrt_mul_laguerrePsi d j hx, laguerrePhi_eq_sqrt_mul_laguerrePsi d j hy,
    Real.sqrt_div hy.le]
  have hx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hy_sq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  calc laguerrePsi d j x * (y * laguerrePsi d j y)
      = (Real.sqrt y / Real.sqrt x) *
          ((Real.sqrt x * laguerrePsi d j x) * (Real.sqrt y * laguerrePsi d j y)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hx_ne]
        calc laguerrePsi d j x * (y * laguerrePsi d j y) * Real.sqrt x
            = laguerrePsi d j x * (Real.sqrt y * Real.sqrt y * laguerrePsi d j y) * Real.sqrt x :=
              by rw [hy_sq]
          _ = Real.sqrt y * (Real.sqrt x * laguerrePsi d j x * (Real.sqrt y * laguerrePsi d j y)) :=
              by ring

private lemma tendsto_scaled_laguerreLOEQKernel {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (heven : ∀ n, Even (N n)) (hd : ∀ n, 1 ≤ d n)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ))
    (u v : ℝ) :
    Tendsto (fun n ↦ edgeScale (N n) (d n) * laguerreLOEQKernel (d n) (N n)
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v))
      atTop (nhds (airyLOEQKernel u v)) := by
  let μ : ℕ → ℝ := fun n ↦ edgeCenter (N n) (d n)
  let σ : ℕ → ℝ := fun n ↦ edgeScale (N n) (d n)
  let a : ℕ → ℝ := fun n ↦ laguerreRecCoeff (d n) (N n)
  have hs1 := tendsto_edgeScale_div_edgeCenter (d := d) hN
  have hI_lim := tendsto_half_sqrt_recCoeff_mul_laguerrePsiTotal_even heven hd hN
  have hrat_a := tendsto_recCoeff_pred_div (d := d) hN
  have hK := tendsto_scaled_laguerreCDKernel hγ0 1 hN hratio u v
  have hpsi := tendsto_scaled_laguerrePsi hγ0 1 hN hratio (tendsto_const_nhds (x := u))
  have htail2 := tendsto_scaled_laguerrePsi_tail hγ0 2 hN hratio v
  have hrat_xy : Tendsto (fun n ↦ Real.sqrt ((μ n + σ n * v) / (μ n + σ n * u)))
      atTop (nhds 1) := by
    have hnum : Tendsto (fun n ↦ 1 + σ n / μ n * v) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hs1.mul_const v)
    have hden : Tendsto (fun n ↦ 1 + σ n / μ n * u) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hs1.mul_const u)
    have hq : Tendsto (fun n ↦ Real.sqrt ((1 + σ n / μ n * v) / (1 + σ n / μ n * u)))
        atTop (nhds 1) := by
      simpa [Function.comp_def, Pi.div_apply] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (hnum.div hden one_ne_zero)
    refine hq.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
    have hmu : μ n ≠ 0 := (edgeCenter_pos hn).ne'
    congr 1; field_simp [hmu]
  have hpsi_neg : Tendsto (fun n ↦ σ n * a n ^ (1 / 2 : ℝ) *
      laguerrePsi (d n) (N n - 1) (μ n + σ n * u)) atTop (nhds (-Real.airyAi u)) := by
    refine hpsi.neg.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
    obtain ⟨k, hk⟩ := heven n
    rw [Odd.neg_one_pow (⟨k - 1, by omega⟩ : Odd (N n - 1))]; ring
  have htail2_pos : Tendsto (fun n ↦ a n ^ (1 / 2 : ℝ) *
      ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume)
      atTop (nhds (∫ w in Set.Ioi v, Real.airyAi w ∂volume)) := by
    refine htail2.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
    obtain ⟨k, hk⟩ := heven n
    rw [Even.neg_one_pow (⟨k - 1, by omega⟩ : Even (N n - 2)), one_mul]
  have hcomb := (hrat_xy.mul hK).add
    (((hrat_a.div_const 2).mul hpsi_neg).mul (htail2_pos.sub hI_lim))
  have hlim_eq : 1 * (airyKernel (u : ℂ) (v : ℂ)).re +
      1 / 2 * -Real.airyAi u * ((∫ w in Set.Ioi v, Real.airyAi w ∂volume) - 1) =
      airyLOEQKernel u v := by rw [airyLOEQKernel_def]; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  have hlim_u : Tendsto (fun n ↦ σ n / μ n * |u|) atTop (nhds 0) := by
    simpa using hs1.mul_const |u|
  have hlim_v : Tendsto (fun n ↦ σ n / μ n * |v|) atTop (nhds 0) := by
    simpa using hs1.mul_const |v|
  filter_upwards [hN.eventually (eventually_ge_atTop 2),
    hlim_u.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlim_v.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hN2 hu_le hv_le
  have hmu : 0 < μ n := edgeCenter_pos (by omega)
  have hsig : 0 < σ n := edgeScale_pos (by omega)
  have hx_pos : 0 < μ n + σ n * u := by
    have : -(σ n / μ n * |u|) * μ n ≤ σ n * u := by
      rw [neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hmu.ne', ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le u) hsig.le
    nlinarith
  have hy_pos : 0 < μ n + σ n * v := by
    have : -(σ n / μ n * |v|) * μ n ≤ σ n * v := by
      rw [neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hmu.ne', ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le v) hsig.le
    nlinarith
  rw [laguerreLOEQKernel_scaled_eq (hd n) hx_pos hy_pos, mul_add]
  have ha_pos : 0 < a n := laguerreRecCoeff_pos (by omega)
  have ha_sq : a n ^ (1 / 2 : ℝ) * a n ^ (1 / 2 : ℝ) = a n := by
    rw [← Real.rpow_add ha_pos]; norm_num
  congr 1; · ring
  calc laguerreRecCoeff (d n) (N n - 1) / a n / 2 *
        (σ n * a n ^ (1 / 2 : ℝ) * laguerrePsi (d n) (N n - 1) (μ n + σ n * u)) *
        (a n ^ (1 / 2 : ℝ) *
            ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume -
          1 / 2 * a n ^ (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2))
      = (a n ^ (1 / 2 : ℝ) * a n ^ (1 / 2 : ℝ)) / a n *
          (σ n * (laguerreRecCoeff (d n) (N n - 1) / 2 *
            laguerrePsi (d n) (N n - 1) (μ n + σ n * u) *
            (∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume -
              1 / 2 * laguerrePsiTotal (d n) (N n - 2)))) := by ring
    _ = σ n * (laguerreRecCoeff (d n) (N n - 1) / 2 *
          laguerrePsi (d n) (N n - 1) (μ n + σ n * u) *
          (∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume -
            1 / 2 * laguerrePsiTotal (d n) (N n - 2))) := by
        rw [ha_sq, div_self ha_pos.ne', one_mul]

private lemma uniform_row_bound_scaled_laguerreLOEQKernel {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (heven : ∀ n, Even (N n)) (hd : ∀ n, 1 ≤ d n)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ)) (s : ℝ) :
    ∃ AQ ≥ 0, ∀ᶠ n in atTop, ∀ u, s ≤ u → ∀ v, s ≤ v →
      |edgeScale (N n) (d n) * laguerreLOEQKernel (d n) (N n)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v)| ≤ AQ * Real.exp (-1 * u) := by
  let μ : ℕ → ℝ := fun n ↦ edgeCenter (N n) (d n)
  let σ : ℕ → ℝ := fun n ↦ edgeScale (N n) (d n)
  let a : ℕ → ℝ := fun n ↦ laguerreRecCoeff (d n) (N n)
  have hs1 := tendsto_edgeScale_div_edgeCenter (d := d) hN
  have hI_lim := tendsto_half_sqrt_recCoeff_mul_laguerrePsiTotal_even heven hd hN
  have hrat_a := tendsto_recCoeff_pred_div (d := d) hN
  obtain ⟨C_K, hCK_pos, N_K, hNK⟩ :=
    uniform_exp_bound_scaled_laguerreCDKernel hγ0 1 hN hratio s (by norm_num : (0 : ℝ) < 2)
  obtain ⟨C_p, hCp_pos, N_p, hNp⟩ :=
    uniform_exp_bound_scaled_laguerrePsi hγ0 1 hN hratio s zero_lt_one
  obtain ⟨C_t2, hCt2_pos, N_t2, hNt2⟩ :=
    uniform_exp_bound_scaled_laguerrePsi_tail hγ0 2 hN hratio s zero_lt_one
  let AQ : ℝ := Real.sqrt 2 * C_K * Real.exp (|s| - 2 * s) + C_p * (C_t2 * Real.exp (-s) + 2)
  refine ⟨AQ, by positivity, ?_⟩
  have h2 : ∀ᶠ n in atTop, σ n / μ n * |s| ≤ 1 / 2 := by
    have hlim : Tendsto (fun n ↦ σ n / μ n * |s|) atTop (nhds 0) := by
      simpa using hs1.mul_const |s|
    exact hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h3 : ∀ᶠ n in atTop, σ n / μ n ≤ 1 / 2 :=
    hs1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h4 : ∀ᶠ n in atTop,
      |(1 / 2 : ℝ) * a n ^ (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2)| ≤ 2 :=
    hI_lim.abs.eventually (eventually_le_nhds (by norm_num : |(1 : ℝ)| < 2))
  have h5 : ∀ᶠ n in atTop, laguerreRecCoeff (d n) (N n - 1) / a n ≤ 2 :=
    hrat_a.eventually (eventually_le_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hN.eventually (eventually_ge_atTop 2), eventually_ge_atTop N_K,
    eventually_ge_atTop N_p, eventually_ge_atTop N_t2, h2, h3, h4, h5]
    with n hN2 h1' h2' h3' hs_le hsm_le hI_bd hra_bd u hu v hv
  have hmu : 0 < μ n := edgeCenter_pos (by omega)
  have hsig : 0 < σ n := edgeScale_pos (by omega)
  have hx_pos : (1 / 2 : ℝ) * μ n ≤ μ n + σ n * u := by
    have : -(σ n / μ n * |s|) * μ n ≤ σ n * u := by
      rw [neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hmu.ne', ← mul_neg]
      exact mul_le_mul_of_nonneg_left ((neg_abs_le s).trans hu) hsig.le
    nlinarith
  have hy_pos : (1 / 2 : ℝ) * μ n ≤ μ n + σ n * v := by
    have : -(σ n / μ n * |s|) * μ n ≤ σ n * v := by
      rw [neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hmu.ne', ← mul_neg]
      exact mul_le_mul_of_nonneg_left ((neg_abs_le s).trans hv) hsig.le
    nlinarith
  rw [laguerreLOEQKernel_scaled_eq (hd n) (by linarith) (by linarith), mul_add]
  have hrat_xy : Real.sqrt ((μ n + σ n * v) / (μ n + σ n * u)) ≤
      Real.sqrt 2 * Real.exp (|s| + v) := by
    have hnum : μ n + σ n * v ≤ μ n * (1 + (1 / 2 : ℝ) * max 0 v) := by
      have h1 : σ n * v ≤ σ n * max 0 v := mul_le_mul_of_nonneg_left (le_max_right 0 v) hsig.le
      have h2' : σ n * max 0 v ≤ ((1 / 2 : ℝ) * μ n) * max 0 v := by
        have : σ n ≤ (1 / 2 : ℝ) * μ n := by rwa [div_le_iff₀ hmu] at hsm_le
        exact mul_le_mul_of_nonneg_right this (le_max_left 0 v)
      linarith
    have hdiv : (μ n + σ n * v) / (μ n + σ n * u) ≤ 2 * (1 + max 0 v) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_max_left (0 : ℝ) v]
    have hexp1 : 1 + max 0 v ≤ Real.exp (max 0 v) := by linarith [Real.add_one_le_exp (max 0 v)]
    have hexp2 : Real.exp (max 0 v) ≤ (Real.exp (|s| + v)) ^ 2 := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      push_cast; rcases le_total 0 v with h0 | h0
      · rw [max_eq_right h0]; linarith [abs_nonneg s]
      · rw [max_eq_left h0]; linarith [neg_abs_le s]
    calc Real.sqrt ((μ n + σ n * v) / (μ n + σ n * u))
        ≤ Real.sqrt (2 * (Real.exp (|s| + v)) ^ 2) :=
          Real.sqrt_le_sqrt
            (hdiv.trans (mul_le_mul_of_nonneg_left (hexp1.trans hexp2) zero_le_two))
      _ = Real.sqrt 2 * Real.exp (|s| + v) := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (Real.exp_pos _).le]
  have hterm1 : |σ n * (Real.sqrt ((μ n + σ n * v) / (μ n + σ n * u)) *
        laguerreCDKernel (d n) (N n - 1) (μ n + σ n * u) (μ n + σ n * v))| ≤
      Real.sqrt 2 * C_K * Real.exp (|s| - 2 * s) * Real.exp (-1 * u) := by
    have hrew : σ n * (Real.sqrt ((μ n + σ n * v) / (μ n + σ n * u)) *
          laguerreCDKernel (d n) (N n - 1) (μ n + σ n * u) (μ n + σ n * v)) =
        Real.sqrt ((μ n + σ n * v) / (μ n + σ n * u)) *
          (σ n * laguerreCDKernel (d n) (N n - 1) (μ n + σ n * u) (μ n + σ n * v)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hK := hNK n h1' u hu v hv
    calc Real.sqrt ((μ n + σ n * v) / (μ n + σ n * u)) *
          |σ n * laguerreCDKernel (d n) (N n - 1) (μ n + σ n * u) (μ n + σ n * v)|
        ≤ (Real.sqrt 2 * Real.exp (|s| + v)) * (C_K * Real.exp (-2 * (u + v))) :=
          mul_le_mul hrat_xy hK (abs_nonneg _) (by positivity)
      _ = Real.sqrt 2 * C_K * (Real.exp (|s| + v) * Real.exp (-2 * (u + v))) := by ring
      _ = Real.sqrt 2 * C_K * Real.exp ((|s| - v - u) + (-1 * u)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.sqrt 2 * C_K * Real.exp ((|s| - 2 * s) + (-1 * u)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = Real.sqrt 2 * C_K * Real.exp (|s| - 2 * s) * Real.exp (-1 * u) := by
          rw [Real.exp_add]; ring
  have hterm2 : |σ n * ((laguerreRecCoeff (d n) (N n - 1) / 2) *
        laguerrePsi (d n) (N n - 1) (μ n + σ n * u) *
        ((∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume) -
          (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2)))| ≤
      C_p * (C_t2 * Real.exp (-s) + 2) * Real.exp (-1 * u) := by
    have ha_pos : 0 < a n := laguerreRecCoeff_pos (by omega)
    have ha_sq : a n ^ (1 / 2 : ℝ) * a n ^ (1 / 2 : ℝ) = a n := by
      rw [← Real.rpow_add ha_pos]; norm_num
    have hfact : σ n * ((laguerreRecCoeff (d n) (N n - 1) / 2) *
          laguerrePsi (d n) (N n - 1) (μ n + σ n * u) *
          ((∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume) -
            (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2))) =
        (laguerreRecCoeff (d n) (N n - 1) / (2 * a n)) *
          (σ n * a n ^ (1 / 2 : ℝ) * laguerrePsi (d n) (N n - 1) (μ n + σ n * u)) *
          (a n ^ (1 / 2 : ℝ) *
              (∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume) -
            (1 / 2 : ℝ) * a n ^ (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2)) := by
      calc _ = (a n / a n) * (σ n * (laguerreRecCoeff (d n) (N n - 1) / 2 *
            laguerrePsi (d n) (N n - 1) (μ n + σ n * u) *
            ((∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume) -
              (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2)))) := by
            rw [div_self ha_pos.ne', one_mul]
        _ = ((a n ^ (1 / 2 : ℝ) * a n ^ (1 / 2 : ℝ)) / a n) *
            (σ n * (laguerreRecCoeff (d n) (N n - 1) / 2 *
              laguerrePsi (d n) (N n - 1) (μ n + σ n * u) *
              ((∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume) -
                (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2)))) := by rw [ha_sq]
        _ = _ := by ring
    rw [hfact, abs_mul, abs_mul]
    have hratio_le : |laguerreRecCoeff (d n) (N n - 1) / (2 * a n)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (laguerreRecCoeff_pos (by omega)).le (by positivity)),
        div_le_one (by positivity)]
      have := (div_le_iff₀ ha_pos).mp hra_bd; linarith
    have hp_bd := hNp n h2' u hu
    have ht_bd : |a n ^ (1 / 2 : ℝ) *
          (∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume) -
        (1 / 2 : ℝ) * a n ^ (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2)| ≤
        C_t2 * Real.exp (-s) + 2 := by
      calc _ ≤ |a n ^ (1 / 2 : ℝ) *
              (∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 2) w ∂volume)| +
            |(1 / 2 : ℝ) * a n ^ (1 / 2 : ℝ) * laguerrePsiTotal (d n) (N n - 2)| := abs_sub _ _
        _ ≤ C_t2 * Real.exp (-1 * v) + 2 := add_le_add (hNt2 n h3' v hv) hI_bd
        _ ≤ C_t2 * Real.exp (-s) + 2 := by gcongr; linarith
    calc _ ≤ 1 * (C_p * Real.exp (-1 * u)) * (C_t2 * Real.exp (-s) + 2) :=
          mul_le_mul (mul_le_mul hratio_le hp_bd (abs_nonneg _) zero_le_one) ht_bd
            (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans (by dsimp only [AQ]; linarith)

private lemma tendsto_fredholmDet_laguerreLOEQ {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (heven : ∀ n, Even (N n)) (hd : ∀ n, 1 ≤ d n)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦ bbpFredDet (laguerreLOEQKernel (d n) (N n))
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s))
      atTop (nhds (bbpFredDet airyLOEQKernel s)) := by
  obtain ⟨AQ, hAQ_nn, hQ_bd⟩ := uniform_row_bound_scaled_laguerreLOEQKernel hγ0 heven hd hN hratio s
  have hscaled : Tendsto (fun n ↦ bbpFredDet (fun u v ↦
      edgeScale (N n) (d n) * laguerreLOEQKernel (d n) (N n)
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * u)
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * v)) s)
      atTop (nhds (bbpFredDet airyLOEQKernel s)) := by
    refine tendsto_fredholmDet_of_row_exp_bound (l := atTop) (s := s) (c := 1) (A := AQ)
      zero_lt_one hAQ_nn (fun n ↦ ?_) ?_
      (fun u _ v _ ↦ tendsto_scaled_laguerreLOEQKernel hγ0 heven hd hN hratio u v)
    · exact measurable_const.mul ((measurable_laguerreLOEQKernel (hd n) (N n)).comp
        ((measurable_const.add (measurable_const.mul measurable_fst)).prodMk
          (measurable_const.add (measurable_const.mul measurable_snd))))
    · filter_upwards [hQ_bd] with n hn u hu v hv
      exact hn u hu.le v hv.le
  refine hscaled.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
  exact (fredholmDet_affine_rescaling (laguerreLOEQKernel (d n) (N n))
    (edgeCenter (N n) (d n)) (edgeScale_pos hn) s).symm

private lemma tendsto_fredholmDet_laguerreLOEP {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (heven : ∀ n, Even (N n)) (hd : ∀ n, 1 ≤ d n)
    (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦ bbpFredDet (laguerreLOEPKernel (d n) (N n)
          (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s))
        (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s))
      atTop (nhds (bbpFredDet (airyLOEPKernel s) s)) := by
  let μ : ℕ → ℝ := fun n ↦ edgeCenter (N n) (d n)
  let σ : ℕ → ℝ := fun n ↦ edgeScale (N n) (d n)
  let a : ℕ → ℝ := fun n ↦ laguerreRecCoeff (d n) (N n)
  have hs1 := tendsto_edgeScale_div_edgeCenter (d := d) hN
  have hc_lim := tendsto_laguerreLOECoeff_div_sqrt heven hd hN
  obtain ⟨AQ, hAQ_nn, hQ_bd⟩ := uniform_row_bound_scaled_laguerreLOEQKernel hγ0 heven hd hN hratio s
  obtain ⟨C_p, hCp_pos, N_p, hNp⟩ :=
    uniform_exp_bound_scaled_laguerrePsi hγ0 1 hN hratio s zero_lt_one
  obtain ⟨C_t1, hCt1_pos, N_t1, hNt1⟩ :=
    uniform_exp_bound_scaled_laguerrePsi_tail hγ0 1 hN hratio s zero_lt_one
  let AP : ℝ := AQ + (AQ + C_p) * (C_t1 * Real.exp (-s))
  have hhs : ∀ᶠ n in atTop, σ n / μ n * |s| ≤ 1 / 2 := by
    have hlim : Tendsto (fun n ↦ σ n / μ n * |s|) atTop (nhds 0) := by
      simpa using hs1.mul_const |s|
    exact hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hscaled : Tendsto (fun n ↦ bbpFredDet (fun u v ↦
      σ n * laguerreLOEPKernel (d n) (N n) (μ n + σ n * s) (μ n + σ n * u) (μ n + σ n * v)) s)
      atTop (nhds (bbpFredDet (airyLOEPKernel s) s)) := by
    refine tendsto_fredholmDet_of_row_exp_bound (l := atTop) (s := s) (c := 1) (A := AP)
      zero_lt_one (by positivity) (fun n ↦ ?_) ?_ ?_
    · exact measurable_const.mul
        ((measurable_laguerreLOEPKernel (hd n) (N n) (μ n + σ n * s)).comp
          ((measurable_const.add (measurable_const.mul measurable_fst)).prodMk
            (measurable_const.add (measurable_const.mul measurable_snd))))
    · filter_upwards [hN.eventually (eventually_ge_atTop 2), eventually_ge_atTop N_p,
        eventually_ge_atTop N_t1, hhs,
        hc_lim.abs.eventually (eventually_le_nhds (by norm_num : |(1 / 2 : ℝ)| < 1)), hQ_bd]
        with n hN2 h2' h4' hs_le hc_bd hQb u hu v hv
      have hmu : 0 < μ n := edgeCenter_pos (by omega)
      have hsig : 0 < σ n := edgeScale_pos (by omega)
      have hy_pos : 0 < μ n + σ n * v := by
        have : -(σ n / μ n * |s|) * μ n ≤ σ n * v := by
          rw [neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hmu.ne', ← mul_neg]
          exact mul_le_mul_of_nonneg_left ((neg_abs_le s).trans hv.le) hsig.le
        nlinarith
      obtain ⟨k, hk⟩ := heven n
      have hIodd : laguerrePsiTotal (d n) (N n - 1) = 0 := by
        rw [show N n - 1 = 2 * (k - 1) + 1 by omega]; exact laguerrePsiTotal_odd (hd n) (k - 1)
      have hE : laguerrePsiVolterra (d n) (N n - 1) (μ n + σ n * v) =
          ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 1) w ∂volume := by
        rw [laguerrePsiVolterra_eq_tail_sub_half_total (hd n) (N n - 1) hy_pos.le, hIodd]; ring
      have ha_ne : a n ^ (1 / 2 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (laguerreRecCoeff_pos (by omega)) _).ne'
      rw [laguerreLOEPKernel_def, hE, mul_sub]
      have hrew : σ n * (laguerreLOECoeff (d n) (N n) *
            (laguerreLOEQKernel (d n) (N n) (μ n + σ n * u) (μ n + σ n * s) +
              laguerreLOECoeff (d n) (N n) * laguerrePsi (d n) (N n - 1) (μ n + σ n * u)) *
            ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 1) w ∂volume) =
          (laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ)) *
            (σ n * laguerreLOEQKernel (d n) (N n) (μ n + σ n * u) (μ n + σ n * s) +
              (laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ)) *
                (σ n * a n ^ (1 / 2 : ℝ) * laguerrePsi (d n) (N n - 1) (μ n + σ n * u))) *
            (a n ^ (1 / 2 : ℝ) *
              ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 1) w ∂volume) := by
        field_simp [ha_ne]
      rw [hrew]
      have hQus := hQb u hu.le s le_rfl
      have hQuv := hQb u hu.le v hv.le
      have hpu := hNp n h2' u hu.le
      have htv : |a n ^ (1 / 2 : ℝ) *
          ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 1) w ∂volume| ≤
          C_t1 * Real.exp (-s) := by
        calc _ ≤ C_t1 * Real.exp (-1 * v) := hNt1 n h4' v hv.le
          _ ≤ C_t1 * Real.exp (-s) := by gcongr; linarith
      have hmid : |σ n * laguerreLOEQKernel (d n) (N n) (μ n + σ n * u) (μ n + σ n * s) +
          (laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ)) *
            (σ n * a n ^ (1 / 2 : ℝ) * laguerrePsi (d n) (N n - 1) (μ n + σ n * u))| ≤
          (AQ + C_p) * Real.exp (-1 * u) := by
        calc _ ≤ |σ n * laguerreLOEQKernel (d n) (N n) (μ n + σ n * u) (μ n + σ n * s)| +
              |(laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ)) *
                (σ n * a n ^ (1 / 2 : ℝ) * laguerrePsi (d n) (N n - 1) (μ n + σ n * u))| :=
              abs_add_le _ _
          _ ≤ AQ * Real.exp (-1 * u) + 1 * (C_p * Real.exp (-1 * u)) := by
              rw [abs_mul (laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ))]
              exact add_le_add hQus (mul_le_mul hc_bd hpu (abs_nonneg _) zero_le_one)
          _ = (AQ + C_p) * Real.exp (-1 * u) := by ring
      calc _ ≤ |σ n * laguerreLOEQKernel (d n) (N n) (μ n + σ n * u) (μ n + σ n * v)| +
            |(laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ)) *
              (σ n * laguerreLOEQKernel (d n) (N n) (μ n + σ n * u) (μ n + σ n * s) +
                (laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ)) *
                  (σ n * a n ^ (1 / 2 : ℝ) * laguerrePsi (d n) (N n - 1) (μ n + σ n * u))) *
              (a n ^ (1 / 2 : ℝ) *
                ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 1) w ∂volume)| :=
            abs_sub _ _
        _ ≤ AQ * Real.exp (-1 * u) +
              1 * ((AQ + C_p) * Real.exp (-1 * u)) * (C_t1 * Real.exp (-s)) := by
            rw [abs_mul ((laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ)) * _),
              abs_mul (laguerreLOECoeff (d n) (N n) / a n ^ (1 / 2 : ℝ))]
            exact add_le_add hQuv
              (mul_le_mul (mul_le_mul hc_bd hmid (abs_nonneg _) zero_le_one) htv
                (abs_nonneg _) (by positivity))
        _ = AP * Real.exp (-1 * u) := by dsimp only [AP]; ring
    · intro u _ v hv
      have hQ_uv := tendsto_scaled_laguerreLOEQKernel hγ0 heven hd hN hratio u v
      have hQ_us := tendsto_scaled_laguerreLOEQKernel hγ0 heven hd hN hratio u s
      have hpsi_neg : Tendsto (fun n ↦ σ n * a n ^ (1 / 2 : ℝ) *
          laguerrePsi (d n) (N n - 1) (μ n + σ n * u)) atTop (nhds (-Real.airyAi u)) := by
        refine (tendsto_scaled_laguerrePsi hγ0 1 hN hratio
          (tendsto_const_nhds (x := u))).neg.congr' ?_
        filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
        obtain ⟨k, hk⟩ := heven n
        rw [Odd.neg_one_pow (⟨k - 1, by omega⟩ : Odd (N n - 1))]; ring
      have htail1_neg : Tendsto (fun n ↦ a n ^ (1 / 2 : ℝ) *
          ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 1) w ∂volume)
          atTop (nhds (-(∫ w in Set.Ioi v, Real.airyAi w ∂volume))) := by
        refine (tendsto_scaled_laguerrePsi_tail hγ0 1 hN hratio v).neg.congr' ?_
        filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
        obtain ⟨k, hk⟩ := heven n
        rw [Odd.neg_one_pow (⟨k - 1, by omega⟩ : Odd (N n - 1))]; ring
      have hcomb := hQ_uv.sub ((hc_lim.mul (hQ_us.add (hc_lim.mul hpsi_neg))).mul htail1_neg)
      have hlim_eq : airyLOEQKernel u v -
          1 / 2 * (airyLOEQKernel u s + 1 / 2 * -Real.airyAi u) *
            -(∫ w in Set.Ioi v, Real.airyAi w ∂volume) =
          airyLOEPKernel s u v := by rw [airyLOEPKernel_def]; ring
      rw [hlim_eq] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hN.eventually (eventually_ge_atTop 2), hhs] with n hN2 hs_le
      have hmu : 0 < μ n := edgeCenter_pos (by omega)
      have hsig : 0 < σ n := edgeScale_pos (by omega)
      have hy_pos : 0 < μ n + σ n * v := by
        have : -(σ n / μ n * |s|) * μ n ≤ σ n * v := by
          rw [neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hmu.ne', ← mul_neg]
          exact mul_le_mul_of_nonneg_left ((neg_abs_le s).trans hv.le) hsig.le
        nlinarith
      obtain ⟨k, hk⟩ := heven n
      have hIodd : laguerrePsiTotal (d n) (N n - 1) = 0 := by
        rw [show N n - 1 = 2 * (k - 1) + 1 by omega]; exact laguerrePsiTotal_odd (hd n) (k - 1)
      have hE : laguerrePsiVolterra (d n) (N n - 1) (μ n + σ n * v) =
          ∫ w in Set.Ioi (μ n + σ n * v), laguerrePsi (d n) (N n - 1) w ∂volume := by
        rw [laguerrePsiVolterra_eq_tail_sub_half_total (hd n) (N n - 1) hy_pos.le, hIodd]; ring
      have ha_ne : a n ^ (1 / 2 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (laguerreRecCoeff_pos (by omega)) _).ne'
      rw [laguerreLOEPKernel_def, hE, mul_sub]
      dsimp only [μ, σ, a] at ha_ne ⊢
      field_simp [ha_ne]
  refine hscaled.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
  exact (fredholmDet_affine_rescaling (laguerreLOEPKernel (d n) (N n) (μ n + σ n * s)) (μ n)
    (edgeScale_pos hn) s).symm

/-! ### Part 3: Main soft-edge Tracy–Widom `F₁` and `F₂` theorems -/

/-- **Under standard Lean axioms, even-`N` Laguerre LOE (`β = 1`) soft-edge CDF convergence**: for
any even
sequence `N n → ∞` and `d n ≥ 1` with `N n / (N n + d n) → γ > 0`, the exact LOE largest-eigenvalue
CDF ratio at `edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s` converges to
`tracyWidomGOECdf s`. -/
theorem tendsto_laguerreLOE_ratio_edge_even {N d : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ)
    (heven : ∀ n, Even (N n)) (hd : ∀ n, 1 ≤ d n) (hN : Tendsto N atTop atTop)
    (hratio : Tendsto (fun n ↦ (N n : ℝ) / ((N n + d n : ℕ) : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦
        (∫ x in Set.univ.pi (fun _ : Fin (N n) ↦
            Set.Ioo 0 (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s)),
          laguerreLOEWeight (d n) x ∂volume) /
        (∫ x in posOrthant (N n), laguerreLOEWeight (d n) x ∂volume))
      atTop (nhds (tracyWidomGOECdf s)) := by
  let R : ℕ → ℝ := fun n ↦
    (∫ x in Set.univ.pi (fun _ : Fin (N n) ↦
        Set.Ioo 0 (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s)),
      laguerreLOEWeight (d n) x ∂volume) /
    (∫ x in posOrthant (N n), laguerreLOEWeight (d n) x ∂volume)
  have hQ_lim := tendsto_fredholmDet_laguerreLOEQ hγ0 heven hd hN hratio s
  have hP_lim := tendsto_fredholmDet_laguerreLOEP hγ0 heven hd hN hratio s
  have hc_lim := tendsto_laguerreLOECoeff_div_sqrt heven hd hN
  have htail_neg : Tendsto (fun n ↦ laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
      ∫ u in Set.Ioi (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s),
        laguerrePsi (d n) (N n - 1) u ∂volume)
      atTop (nhds (-(∫ w in Set.Ioi s, Real.airyAi w ∂volume))) := by
    refine (tendsto_scaled_laguerrePsi_tail hγ0 1 hN hratio s).neg.congr' ?_
    filter_upwards [hN.eventually (eventually_ge_atTop 2)] with n hn
    obtain ⟨k, hk⟩ := heven n
    rw [Odd.neg_one_pow (⟨k - 1, by omega⟩ : Odd (N n - 1))]; ring
  have hR_sq : Tendsto (fun n ↦ (R n) ^ 2) atTop (nhds ((tracyWidomGOECdf s) ^ 2)) := by
    have hcomb := ((hc_lim.mul htail_neg).mul hQ_lim).add hP_lim
    have hlim_eq : (1 / 2 * -(∫ w in Set.Ioi s, Real.airyAi w ∂volume)) *
          bbpFredDet airyLOEQKernel s + bbpFredDet (airyLOEPKernel s) s =
        (tracyWidomGOECdf s) ^ 2 := by
      have hid := airyLOE_fredholmDet_eq_sq s; linarith
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    have hs1 : Tendsto (fun n ↦ edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s|)
        atTop (nhds 0) := by
      simpa using (tendsto_edgeScale_div_edgeCenter (d := d) hN).mul_const |s|
    filter_upwards [hN.eventually (eventually_ge_atTop 2),
      hs1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hs_le
    have hmu : 0 < edgeCenter (N n) (d n) := edgeCenter_pos (by omega)
    have hsig : 0 < edgeScale (N n) (d n) := edgeScale_pos (by omega)
    have ht_pos : 0 < edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s := by
      have : -(edgeScale (N n) (d n) / edgeCenter (N n) (d n) * |s|) * edgeCenter (N n) (d n) ≤
          edgeScale (N n) (d n) * s := by
        rw [neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hmu.ne', ← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le s) hsig.le
      nlinarith
    obtain ⟨k, hk⟩ := heven n
    have hNk : N n = 2 * ((k - 1) + 1) := by omega
    have ha_ne : laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (laguerreRecCoeff_pos (by omega)) _).ne'
    have hcoeff : laguerreLOECoeff (d n) (N n) / laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
          (laguerreRecCoeff (d n) (N n) ^ (1 / 2 : ℝ) *
            ∫ u in Set.Ioi (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s),
              laguerrePsi (d n) (N n - 1) u ∂volume) =
        laguerreLOECoeff (d n) (N n) *
          ∫ u in Set.Ioi (edgeCenter (N n) (d n) + edgeScale (N n) (d n) * s),
            laguerrePsi (d n) (N n - 1) u ∂volume := by
      field_simp [ha_ne]
    rw [hcoeff]
    dsimp only [R]
    generalize hEq : N n = M at ht_pos ⊢
    have hM : M = 2 * ((k - 1) + 1) := hEq.symm.trans hNk
    subst hM
    exact (laguerreLOE_ratio_sq_eq_fredholmDet (k - 1) (hd n) ht_pos).symm
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hR_sq
  rw [Real.sqrt_sq (tracyWidomGOECdf_nonneg s)] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with n hn
  have hR_nn : 0 ≤ R n := by
    dsimp only [R]
    refine div_nonneg ?_ ?_
    · refine setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun x hx ↦ ?_
      rw [laguerreLOEWeight_def]
      refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_)
        (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ abs_nonneg _)
      exact mul_nonneg (Real.rpow_nonneg (hx i trivial).1.le _) (Real.exp_pos _).le
    · cases hNeq : N n with
      | zero => omega
      | succ m => exact (integral_laguerreLOEWeight_pos m (d n)).le
  dsimp only [Function.comp_def]
  exact Real.sqrt_sq hR_nn

private lemma stdRealMatrixMeasure_eigenvalues₀_max_le_add_right (N d : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    (stdRealMatrixMeasure N (N + d)).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hN⟩ ≤ t} =
      (∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLOEWeight d x ∂volume) /
        (∫ x in posOrthant N, laguerreLOEWeight d x ∂volume) := by
  have hcomm : N + d = d + N := Nat.add_comm N d
  cases N with
  | zero => omega
  | succ m =>
    have h := stdRealMatrixMeasure_eigenvalues₀_max_le m d t
    have heq : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ →
        (stdRealMatrixMeasure (m + 1) n₁).real
            {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
              ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} =
          (stdRealMatrixMeasure (m + 1) n₂).real
            {X | (Matrix.isHermitian_mul_conjTranspose_self (X.map Complex.ofReal)).eigenvalues₀
              ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ t} := by
      intro n₁ n₂ hn; subst hn; rfl
    rw [heq hcomm, h]

private lemma stdComplexMatrixMeasure_eigenvalues₀_max_le_add_right (N d : ℕ) (hN : 1 ≤ N)
    (t : ℝ) :
    (stdComplexMatrixMeasure N (N + d)).real
        {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
          ⟨0, by rw [Fintype.card_fin]; exact hN⟩ ≤ 2 * t} =
      (∫ x in Set.univ.pi (fun _ : Fin N ↦ Set.Ioo 0 t), laguerreLUEWeight d x ∂volume) /
        (∫ x in posOrthant N, laguerreLUEWeight d x ∂volume) := by
  have hcomm : N + d = d + N := Nat.add_comm N d
  cases N with
  | zero => omega
  | succ m =>
    have h := stdComplexMatrixMeasure_eigenvalues₀_max_le m d t
    have heq : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ →
        (stdComplexMatrixMeasure (m + 1) n₁).real
            {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
              ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} =
          (stdComplexMatrixMeasure (m + 1) n₂).real
            {X | (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
              ⟨0, by rw [Fintype.card_fin]; exact Nat.succ_pos m⟩ ≤ 2 * t} := by
      intro n₁ n₂ hn; subst hn; rfl
    rw [heq hcomm, h]

/-- **Under standard Lean axioms, soft-edge Tracy–Widom `F₁` convergence for real Gaussian Wishart
(`β = 1`)**:
for any `pDim : ℕ → ℕ` with `pDim n / n → γ > 0` (covering `γ < 1`, `γ = 1`, `γ > 1`, and all
parities), the BBP-rescaled largest eigenvalue of the real Gaussian sample covariance matrix
converges in distribution to `tracyWidomGOECdf`. -/
theorem tendsto_realGaussianDataMatrix_bbpRescaled_tracyWidomGOE
    {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦ (stdRealMatrixMeasure (pDim n) n).real
        {X | bbpRescaledTopEigenvalue n
          (realGaussianDataMatrix (pDim n) n X * (realGaussianDataMatrix (pDim n) n X)ᴴ)
          (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s})
      atTop (nhds (tracyWidomGOECdf s)) := by
  refine tendsto_realGaussianDataMatrix_bbpRescaled_of_even_odd continuous_tracyWidomGOECdf_zfc
    ?_ hγ hratio s
  intro N d γ₀ hγ₀ hNeven hN2 hdodd hNtop hrat u
  have hd1 : ∀ k, 1 ≤ d k := fun k ↦ by obtain ⟨r, hr⟩ := hdodd k; omega
  have hlim := tendsto_laguerreLOE_ratio_edge_even hγ₀ hNeven hd1 hNtop hrat u
  refine hlim.congr fun k ↦ ?_
  exact (stdRealMatrixMeasure_eigenvalues₀_max_le_add_right (N k) (d k)
    (by have := hN2 k; omega) _).symm

/-- **Under standard Lean axioms, soft-edge Tracy–Widom `F₂` convergence for complex Gaussian
Wishart (`β = 2`)**:
for any `pDim : ℕ → ℕ` with `pDim n / n → γ > 0` (covering `γ < 1`, `γ = 1`, `γ > 1`), the
BBP-rescaled largest eigenvalue of the complex Gaussian sample covariance matrix converges in
distribution to `tracyWidomGUECdf`. -/
theorem tendsto_complexGaussianDataMatrix_bbpRescaled_tracyWidomGUE
    {pDim : ℕ → ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hratio : Tendsto (fun n ↦ (pDim n : ℝ) / (n : ℝ)) atTop (nhds γ)) (s : ℝ) :
    Tendsto (fun n ↦ (stdComplexMatrixMeasure (pDim n) n).real
        {X | bbpRescaledTopEigenvalue n
          (complexGaussianDataMatrix (pDim n) n X * (complexGaussianDataMatrix (pDim n) n X)ᴴ)
          (Matrix.isHermitian_mul_conjTranspose_self _) ≤ s})
      atTop (nhds (tracyWidomGUECdf s)) := by
  refine tendsto_complexGaussianDataMatrix_bbpRescaled_of_le ?_ hγ hratio s
  intro N d γ₀ hγ₀ hN1 hNtop hrat u
  have hlim := tendsto_laguerreLUE_ratio_edge hγ₀ hNtop hrat u
  refine hlim.congr fun k ↦ ?_
  exact (stdComplexMatrixMeasure_eigenvalues₀_max_le_add_right (N k) (d k) (hN1 k) _).symm

end ProbabilityTheory
