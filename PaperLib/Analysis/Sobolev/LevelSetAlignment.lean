/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.MultiShellDrift
public import PaperLib.Analysis.Sobolev.NormalizedPolyaSzego

/-!
# Level-Set Center Alignment and Scale-Invariant Quantitative Pólya–Szegő Inequality

This module combines the nested optimal-ball drift estimate, the multi-shell half-space Sobolev
coarea calibration drift bound, and the symmetrization sign, Fraenkel-asymmetry, and flat-gradient
reductions to prove the scale-invariant Cianchi–Esposito–Fusco–Trombetti quantitative Pólya–Szegő
inequality in all dimensions `n ≥ 2` (`\label{thm:lsa-main}`).

## Main results

* `PaperLib.Analysis.Sobolev.normalizedQuantitativePolyaSzego_of_two_le`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization
  PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise symmDiff

/-! ### 1. Dimensional Exponents, Thresholds, and Pure-Real Scaling Bounds -/

private def lsaExpC (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 1))

private def lsaExpR (n : ℕ) : ℝ := 1 / (8 * ((n : ℝ) + 1))

private def lsaExpA (n : ℕ) : ℝ := 1 / (32 * ((n : ℝ) + 1))

private def lsaExpS (n : ℕ) : ℝ := 1 / (64 * ((n : ℝ) + 1))

private def lsaBadConst (n : ℕ) : ℝ :=
  1 / (n : ℝ) + fmpIsoperimetricConst n / (2 * (n : ℝ))

private def lsaBaseSmall (n : ℕ) : ℝ :=
  min (1 / 2) (min (nestedBallDriftThresh n / (32 + 3 * lsaBadConst n))
    (1 / (64 * nestedBallDriftConst n)))

private def lsaSmallThresh (n : ℕ) : ℝ :=
  (lsaBaseSmall n) ^ ((8 : ℝ) / (7 * lsaExpC n))

private def lsaDriftConst (n : ℕ) : ℝ :=
  let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  8 * lsaBadConst n + 4 + 12 * nestedBallDriftConst n +
    halfSpaceShellConst n * ωₙ *
      (Real.sqrt (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) +
        7 + fmpIsoperimetricConst n / 2)

private def lsaMainConst (n : ℕ) : ℝ :=
  let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  max ((4 + 2 * (n : ℝ) * lsaDriftConst n) * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) +
      2 * asymmetryIntegralConst n + 2 * signReductionConst n)
    ((2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * (lsaSmallThresh n) ^ (-lsaExpS n))

private lemma lsaExpC_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < lsaExpC n ∧ lsaExpC n ≤ 1 / 12 := by
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  dsimp only [lsaExpC]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private lemma lsaExpA_eq (n : ℕ) : lsaExpA n = lsaExpC n / 8 := by
  dsimp only [lsaExpA, lsaExpC]; rw [div_div]; congr 1; ring

private lemma lsaExpR_eq (n : ℕ) : lsaExpR n = lsaExpC n / 2 := by
  dsimp only [lsaExpR, lsaExpC]; rw [div_div]; congr 1; ring

private lemma lsaExpS_eq (n : ℕ) : lsaExpS n = lsaExpC n / 16 := by
  dsimp only [lsaExpS, lsaExpC]; rw [div_div]; congr 1; ring

private lemma lsaExpA_eq_two_mul_S (n : ℕ) : lsaExpA n = 2 * lsaExpS n := by
  rw [lsaExpA_eq, lsaExpS_eq]; ring

private lemma quarter_mul_gamma_eq (n : ℕ) :
    ((1 : ℝ) / 4) * ((2 : ℝ) / ((n : ℝ) + 1)) = 2 * lsaExpC n := by
  dsimp only [lsaExpC]; rw [div_mul_div_comm, one_mul, mul_one_div]

private lemma quarter_mul_two_gamma_eq (n : ℕ) :
    ((1 : ℝ) / 4) * (2 * ((2 : ℝ) / ((n : ℝ) + 1))) = 4 * lsaExpC n := by
  rw [← mul_assoc, mul_comm ((1 : ℝ) / 4) 2, mul_assoc, quarter_mul_gamma_eq]; ring

private lemma rpow_le_rpow_of_le_of_lt_one {x y p q : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) (hp : 0 ≤ p) (hpq : p ≤ q) :
    x ^ q ≤ y ^ p :=
  (Real.rpow_le_rpow hx.le hxy (hp.trans hpq)).trans
    (Real.rpow_le_rpow_of_exponent_ge (hx.trans_le hxy) hy1.le hpq)

private lemma lsaSmallThresh_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < lsaSmallThresh n ∧ lsaSmallThresh n ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hc := lsaExpC_bounds hn
  have hbad_pos : 0 < lsaBadConst n := by
    have := fmpIsoperimetricConst_pos hn; dsimp only [lsaBadConst]; positivity
  have hth_pos := (nestedBallDriftThresh_pos (n := n)).1
  have hnb_pos := nestedBallDriftConst_pos n
  have hbase_pos : 0 < lsaBaseSmall n := by
    dsimp only [lsaBaseSmall]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hbase_le : lsaBaseSmall n ≤ 1 / 2 := min_le_left _ _
  have hexp_ge1 : 1 ≤ (8 : ℝ) / (7 * lsaExpC n) :=
    (one_le_div (by linarith [hc.1])).2 (by linarith [hc.2])
  refine ⟨Real.rpow_pos_of_pos hbase_pos _, ?_⟩
  calc lsaSmallThresh n
      ≤ (lsaBaseSmall n) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hbase_pos (hbase_le.trans (by norm_num)) hexp_ge1
    _ = lsaBaseSmall n := Real.rpow_one _
    _ ≤ 1 / 2 := hbase_le

private lemma lsa_small_regime_bounds {n : ℕ} (hn : 2 ≤ n) {E_tilde Λ : ℝ}
    (hEt_pos : 0 < E_tilde) (hEt_le : E_tilde ≤ Λ) (hΛ_lt : Λ < lsaSmallThresh n) :
    let c := lsaExpC n
    let a := lsaExpA n
    let γ_n := (2 : ℝ) / ((n : ℝ) + 1)
    let β := E_tilde ^ ((1 : ℝ) / 4)
    let ε := E_tilde ^ c
    let θ_top := Λ ^ a
    let ε_step := 2 * ε * θ_top⁻¹
    0 < θ_top ∧ θ_top < 1 ∧
      0 < ε_step ∧ ε_step ≤ nestedBallDriftThresh n / 16 ∧
      4 * β ≤ nestedBallDriftThresh n ∧
      nestedBallDriftConst n * (4 * β) ^ γ_n ≤ 1 / 16 ∧
      (3 * lsaBadConst n + 2) * Λ ^ c ≤ nestedBallDriftThresh n * θ_top := by
  intro c a γ_n β ε θ_top ε_step
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have ⟨hc_pos, hc_le⟩ := lsaExpC_bounds hn
  have hΛ_pos : 0 < Λ := hEt_pos.trans_le hEt_le
  have hΛ_lt1 : Λ < 1 := hΛ_lt.trans_le ((lsaSmallThresh_bounds hn).2.trans (by norm_num))
  have ha_eq : a = c / 8 := lsaExpA_eq n
  have ha_pos : 0 < a := by linarith
  have hθ_pos : 0 < θ_top := Real.rpow_pos_of_pos hΛ_pos a
  have hθ_lt1 : θ_top < 1 := Real.rpow_lt_one hΛ_pos.le hΛ_lt1 ha_pos
  have h78_pos : 0 < 7 * c / 8 := by positivity
  have hΛ78 : Λ ^ (7 * c / 8) ≤ lsaBaseSmall n := by
    have hbase_nn : 0 ≤ lsaBaseSmall n := by
      have := fmpIsoperimetricConst_pos hn; have := (nestedBallDriftThresh_pos (n := n)).1
      have := nestedBallDriftConst_pos n
      dsimp only [lsaBaseSmall, lsaBadConst]
      exact le_min (by norm_num) (le_min (by positivity) (by positivity))
    have hexp1 : (8 : ℝ) / (7 * lsaExpC n) * (7 * c / 8) = 1 := by
      dsimp only [c]
      rw [div_mul_div_comm, mul_comm (8 : ℝ) (7 * lsaExpC n),
        div_self (mul_ne_zero (mul_ne_zero (by norm_num) hc_pos.ne') (by norm_num))]
    calc Λ ^ (7 * c / 8)
        ≤ (lsaSmallThresh n) ^ (7 * c / 8) := Real.rpow_le_rpow hΛ_pos.le hΛ_lt.le h78_pos.le
      _ = lsaBaseSmall n := by
          dsimp only [lsaSmallThresh]
          rw [← Real.rpow_mul hbase_nn, hexp1, Real.rpow_one]
  have hb1 : lsaBaseSmall n ≤ nestedBallDriftThresh n / (32 + 3 * lsaBadConst n) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hb2 : lsaBaseSmall n ≤ 1 / (64 * nestedBallDriftConst n) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hbad_pos : 0 < lsaBadConst n := by
    have := fmpIsoperimetricConst_pos hn; dsimp only [lsaBadConst]; positivity
  have hth_pos := (nestedBallDriftThresh_pos (n := n)).1
  have hden_pos : 0 < 32 + 3 * lsaBadConst n := by positivity
  have h78_mul : (32 + 3 * lsaBadConst n) * Λ ^ (7 * c / 8) ≤ nestedBallDriftThresh n := by
    calc (32 + 3 * lsaBadConst n) * Λ ^ (7 * c / 8)
        ≤ (32 + 3 * lsaBadConst n) * (nestedBallDriftThresh n / (32 + 3 * lsaBadConst n)) :=
          mul_le_mul_of_nonneg_left (hΛ78.trans hb1) hden_pos.le
      _ = nestedBallDriftThresh n := mul_div_cancel₀ _ hden_pos.ne'
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hEt_pos c
  have hεs_pos : 0 < ε_step := mul_pos (mul_pos zero_lt_two hε_pos) (inv_pos.2 hθ_pos)
  have hεs_le : ε_step ≤ nestedBallDriftThresh n / 16 := by
    have h1 : ε_step ≤ 2 * Λ ^ (7 * c / 8) := by
      dsimp only [ε_step, ε, θ_top]
      rw [← Real.rpow_neg hΛ_pos.le, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      calc E_tilde ^ c * Λ ^ (-a)
          ≤ Λ ^ c * Λ ^ (-a) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hEt_pos.le hEt_le hc_pos.le)
              (Real.rpow_nonneg hΛ_pos.le _)
        _ = Λ ^ (c + -a) := (Real.rpow_add hΛ_pos c (-a)).symm
        _ = Λ ^ (7 * c / 8) := by congr 1; rw [ha_eq]; ring
    have h2 : 32 * Λ ^ (7 * c / 8) ≤ (32 + 3 * lsaBadConst n) * Λ ^ (7 * c / 8) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hΛ_pos.le _)
    linarith
  have h4β_le : 4 * β ≤ nestedBallDriftThresh n := by
    have hβ_le : β ≤ Λ ^ (7 * c / 8) :=
      rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h78_pos.le (by linarith)
    have h4_le : 4 * Λ ^ (7 * c / 8) ≤ (32 + 3 * lsaBadConst n) * Λ ^ (7 * c / 8) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hΛ_pos.le _)
    linarith
  have hnb_le : nestedBallDriftConst n * (4 * β) ^ γ_n ≤ 1 / 16 := by
    have hγ_pos : 0 < γ_n := by dsimp only [γ_n]; positivity
    have hγ_le1 : γ_n ≤ 1 := by dsimp only [γ_n]; exact (div_le_one (by linarith)).2 (by linarith)
    have h4_pow : (4 : ℝ) ^ γ_n ≤ 4 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_le1
    have hβ_pow : β ^ γ_n ≤ Λ ^ (7 * c / 8) := by
      have heq : β ^ γ_n = E_tilde ^ (2 * c) := by
        dsimp only [β, γ_n, c]
        rw [← Real.rpow_mul hEt_pos.le, quarter_mul_gamma_eq]
      rw [heq]
      exact rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h78_pos.le (by linarith)
    have hprod : (4 * β) ^ γ_n ≤ 4 * (1 / (64 * nestedBallDriftConst n)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hEt_pos.le _)]
      exact (mul_le_mul h4_pow hβ_pow (Real.rpow_nonneg (Real.rpow_nonneg hEt_pos.le _) _)
        (by norm_num)).trans (mul_le_mul_of_nonneg_left (hΛ78.trans hb2) (by norm_num))
    have hnb_pos := nestedBallDriftConst_pos n
    calc nestedBallDriftConst n * (4 * β) ^ γ_n
        ≤ nestedBallDriftConst n * (4 * (1 / (64 * nestedBallDriftConst n))) :=
          mul_le_mul_of_nonneg_left hprod hnb_pos.le
      _ = 1 / 16 := by field_simp [hnb_pos.ne']; ring
  have hbad_th : (3 * lsaBadConst n + 2) * Λ ^ c ≤ nestedBallDriftThresh n * θ_top := by
    have hc_split : Λ ^ c = Λ ^ (7 * c / 8) * θ_top := by
      dsimp only [θ_top]
      rw [← Real.rpow_add hΛ_pos]; congr 1; rw [ha_eq]; ring
    have hcoef_le : (3 * lsaBadConst n + 2) * Λ ^ (7 * c / 8) ≤ nestedBallDriftThresh n :=
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hΛ_pos.le _)).trans h78_mul
    rw [hc_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef_le hθ_pos.le
  exact ⟨hθ_pos, hθ_lt1, hεs_pos, hεs_le, h4β_le, hnb_le, hbad_th⟩

private lemma lsa_bad_measure_and_gap_le {n : ℕ} (hn : 2 ≤ n)
    {E_tilde Λ Mδ Eu R₀ vol_bad : ℝ}
    (hEt_pos : 0 < E_tilde) (hEt_le : E_tilde ≤ Λ) (hΛ_lt : Λ < lsaSmallThresh n)
    (hMδ_nn : 0 ≤ Mδ) (hMδ_le : Mδ ≤ Λ) (hEu_nn : 0 ≤ Eu) (hEu_le : Eu ≤ E_tilde)
    (hR₀_pos : 0 < R₀)
    (hbad_raw : vol_bad ≤
      ((1 / (n : ℝ)) * Mδ +
        (fmpIsoperimetricConst n / (2 * (n : ℝ))) *
          (Eu / ((E_tilde ^ lsaExpR n) ^ 2 * (E_tilde ^ ((1 : ℝ) / 4)) ^ 2))) *
        (Λ ^ lsaExpA n) ^ (-((n : ℝ) - 1) / (n : ℝ)) * R₀) :
    let c := lsaExpC n
    let θ_top := Λ ^ lsaExpA n
    let R_top := θ_top ^ (n : ℝ)⁻¹ * R₀
    vol_bad ≤ lsaBadConst n * Λ ^ c * R₀ ∧
      3 * vol_bad + 2 * E_tilde ^ c * R₀ ≤ nestedBallDriftThresh n * R_top := by
  intro c θ_top R_top
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have ⟨hc_pos, hc_le⟩ := lsaExpC_bounds hn
  have hΛ_pos : 0 < Λ := hEt_pos.trans_le hEt_le
  have hΛ_lt1 : Λ < 1 := hΛ_lt.trans_le ((lsaSmallThresh_bounds hn).2.trans (by norm_num))
  obtain ⟨hθ_pos, hθ_lt1, _, _, _, _, hbad_th⟩ :=
    lsa_small_regime_bounds hn hEt_pos hEt_le hΛ_lt
  have ha_eq : lsaExpA n = c / 8 := lsaExpA_eq n
  have hθ_pow_le : θ_top ^ (-((n : ℝ) - 1) / (n : ℝ)) ≤ Λ ^ (-lsaExpA n) := by
    have hexp : -1 ≤ -((n : ℝ) - 1) / (n : ℝ) := by
      rw [neg_div, neg_le_neg_iff]; exact (div_le_one hn_pos).2 (by linarith)
    calc θ_top ^ (-((n : ℝ) - 1) / (n : ℝ))
        ≤ θ_top ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt1.le hexp
      _ = (Λ ^ lsaExpA n)⁻¹ := Real.rpow_neg_one θ_top
      _ = Λ ^ (-lsaExpA n) := (Real.rpow_neg hΛ_pos.le _).symm
  have hM_term : Mδ * Λ ^ (-lsaExpA n) ≤ Λ ^ c := by
    calc Mδ * Λ ^ (-lsaExpA n)
        ≤ Λ ^ (1 : ℝ) * Λ ^ (-lsaExpA n) := by
          rw [Real.rpow_one]
          exact mul_le_mul_of_nonneg_right hMδ_le (Real.rpow_nonneg hΛ_pos.le _)
      _ = Λ ^ (1 + -lsaExpA n) := (Real.rpow_add hΛ_pos _ _).symm
      _ ≤ Λ ^ c := Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ_lt1.le (by rw [ha_eq]; linarith)
  have hE_term : (Eu / ((E_tilde ^ lsaExpR n) ^ 2 * (E_tilde ^ ((1 : ℝ) / 4)) ^ 2)) *
      Λ ^ (-lsaExpA n) ≤ Λ ^ c := by
    have hden_eq : (E_tilde ^ lsaExpR n) ^ 2 * (E_tilde ^ ((1 : ℝ) / 4)) ^ 2 =
        E_tilde ^ (c + 1 / 2) := by
      rw [← Real.rpow_natCast (E_tilde ^ lsaExpR n) 2, ← Real.rpow_mul hEt_pos.le,
        ← Real.rpow_natCast (E_tilde ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hEt_pos.le,
        ← Real.rpow_add hEt_pos]
      congr 1; rw [lsaExpR_eq]; dsimp only [c]; ring
    rw [hden_eq]
    have hdiv : Eu / E_tilde ^ (c + 1 / 2) ≤ Λ ^ (1 / 2 - c) := by
      calc Eu / E_tilde ^ (c + 1 / 2)
          ≤ E_tilde ^ (1 : ℝ) / E_tilde ^ (c + 1 / 2) := by
            rw [Real.rpow_one]
            exact div_le_div_of_nonneg_right hEu_le (Real.rpow_pos_of_pos hEt_pos _).le
        _ = E_tilde ^ (1 - (c + 1 / 2)) := (Real.rpow_sub hEt_pos _ _).symm
        _ = E_tilde ^ (1 / 2 - c) := by congr 1; ring
        _ ≤ Λ ^ (1 / 2 - c) := Real.rpow_le_rpow hEt_pos.le hEt_le (by linarith)
    calc Eu / E_tilde ^ (c + 1 / 2) * Λ ^ (-lsaExpA n)
        ≤ Λ ^ (1 / 2 - c) * Λ ^ (-lsaExpA n) :=
          mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hΛ_pos.le _)
      _ = Λ ^ (1 / 2 - c + -lsaExpA n) := (Real.rpow_add hΛ_pos _ _).symm
      _ ≤ Λ ^ c := Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ_lt1.le (by rw [ha_eq]; linarith)
  have hfmp_nn := (fmpIsoperimetricConst_pos hn).le
  have hvol_le : vol_bad ≤ lsaBadConst n * Λ ^ c * R₀ := by
    have h1 : ((1 / (n : ℝ)) * Mδ +
          (fmpIsoperimetricConst n / (2 * (n : ℝ))) *
            (Eu / ((E_tilde ^ lsaExpR n) ^ 2 * (E_tilde ^ ((1 : ℝ) / 4)) ^ 2))) *
          (Λ ^ lsaExpA n) ^ (-((n : ℝ) - 1) / (n : ℝ)) ≤
        lsaBadConst n * Λ ^ c := by
      calc _ ≤ ((1 / (n : ℝ)) * Mδ +
            (fmpIsoperimetricConst n / (2 * (n : ℝ))) *
              (Eu / ((E_tilde ^ lsaExpR n) ^ 2 * (E_tilde ^ ((1 : ℝ) / 4)) ^ 2))) *
            Λ ^ (-lsaExpA n) := mul_le_mul_of_nonneg_left hθ_pow_le (by positivity)
        _ = (1 / (n : ℝ)) * (Mδ * Λ ^ (-lsaExpA n)) +
            (fmpIsoperimetricConst n / (2 * (n : ℝ))) *
              ((Eu / ((E_tilde ^ lsaExpR n) ^ 2 * (E_tilde ^ ((1 : ℝ) / 4)) ^ 2)) *
                Λ ^ (-lsaExpA n)) := by ring
        _ ≤ (1 / (n : ℝ)) * Λ ^ c + (fmpIsoperimetricConst n / (2 * (n : ℝ))) * Λ ^ c :=
          add_le_add (mul_le_mul_of_nonneg_left hM_term (by positivity))
            (mul_le_mul_of_nonneg_left hE_term (by positivity))
        _ = lsaBadConst n * Λ ^ c := by dsimp only [lsaBadConst]; ring
    exact hbad_raw.trans (mul_le_mul_of_nonneg_right h1 hR₀_pos.le)
  refine ⟨hvol_le, ?_⟩
  have hEt_c : E_tilde ^ c ≤ Λ ^ c := Real.rpow_le_rpow hEt_pos.le hEt_le hc_pos.le
  have hθ_le_Rtop : θ_top * R₀ ≤ R_top := by
    dsimp only [R_top]
    refine mul_le_mul_of_nonneg_right ?_ hR₀_pos.le
    have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt1.le hinv_le1
  have hth_nn := (nestedBallDriftThresh_pos (n := n)).1.le
  calc 3 * vol_bad + 2 * E_tilde ^ c * R₀
      ≤ 3 * (lsaBadConst n * Λ ^ c * R₀) + 2 * Λ ^ c * R₀ := by
        linarith [mul_le_mul_of_nonneg_right hEt_c hR₀_pos.le]
    _ = ((3 * lsaBadConst n + 2) * Λ ^ c) * R₀ := by ring
    _ ≤ (nestedBallDriftThresh n * θ_top) * R₀ :=
        mul_le_mul_of_nonneg_right hbad_th hR₀_pos.le
    _ = nestedBallDriftThresh n * (θ_top * R₀) := by ring
    _ ≤ nestedBallDriftThresh n * R_top := mul_le_mul_of_nonneg_left hθ_le_Rtop hth_nn

/-! ### 2. Pure-Real Mesh Construction and Center-Drift Algebra -/

private lemma lsa_grid_mesh_exists {R₁ R₀ ε vol_bad : ℝ}
    (hR₁_pos : 0 < R₁) (hε_pos : 0 < ε) (hR₀_pos : 0 < R₀) (hbad_nn : 0 ≤ vol_bad)
    (hgt : 2 * vol_bad + 2 * ε * R₀ < R₀ - R₁) :
    ∃ (M : ℕ) (ℓ : ℝ),
      1 ≤ M ∧ 0 < ℓ ∧ R₀ - R₁ = (M : ℝ) * ℓ ∧
      ℓ ≤ ε * R₀ ∧ (M : ℝ) ≤ 2 * ε⁻¹ ∧ vol_bad < R₀ - R₁ := by
  have hεR_pos : 0 < ε * R₀ := mul_pos hε_pos hR₀_pos
  have hspan_gt : 2 * ε * R₀ < R₀ - R₁ := by linarith
  have hq_gt4 : 4 < 2 * (R₀ - R₁) / (ε * R₀) := by
    rw [lt_div_iff₀ hεR_pos]; linarith
  let M : ℕ := ⌊2 * (R₀ - R₁) / (ε * R₀)⌋₊
  have hM_ge4 : 4 ≤ M := Nat.le_floor hq_gt4.le
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  let ℓ : ℝ := (R₀ - R₁) / (M : ℝ)
  have hℓ_pos : 0 < ℓ := div_pos (by linarith) hM_pos_r
  have hspan : R₀ - R₁ = (M : ℝ) * ℓ := (mul_div_cancel₀ _ hM_pos_r.ne').symm
  have hℓ_le : ℓ ≤ ε * R₀ := by
    have hlt_fl := Nat.lt_floor_add_one (2 * (R₀ - R₁) / (ε * R₀))
    change 2 * (R₀ - R₁) / (ε * R₀) < (M : ℝ) + 1 at hlt_fl
    rw [mul_div_assoc] at hlt_fl
    have hM4_r : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
    have hdiv_lt : (R₀ - R₁) / (ε * R₀) ≤ (M : ℝ) := by linarith
    rw [div_le_iff₀ hεR_pos] at hdiv_lt
    exact (div_le_iff₀ hM_pos_r).2 (by linarith)
  have hM_le : (M : ℝ) ≤ 2 * ε⁻¹ := by
    have hfl_le : (M : ℝ) ≤ 2 * (R₀ - R₁) / (ε * R₀) := Nat.floor_le (by positivity)
    have hsub_le : R₀ - R₁ ≤ R₀ := by linarith
    calc (M : ℝ)
        ≤ 2 * R₀ / (ε * R₀) :=
          hfl_le.trans (div_le_div_of_nonneg_right (by linarith) hεR_pos.le)
      _ = 2 * ε⁻¹ := by field_simp [hε_pos.ne', hR₀_pos.ne']
  exact ⟨M, ℓ, by omega, hℓ_pos, hspan, hℓ_le, hM_le, by linarith⟩

private lemma lsa_etot_sqrt_and_adj_le {n : ℕ} (hn : 2 ≤ n)
    {E_tilde Λ Eu Mδ card_adj : ℝ}
    (hEt_pos : 0 < E_tilde) (hEt_le : E_tilde ≤ Λ) (hΛ_lt1 : Λ < 1)
    (_hEu_nn : 0 ≤ Eu) (hEu_le : Eu ≤ E_tilde) (_hMδ_nn : 0 ≤ Mδ) (hMδ_le : Mδ ≤ Λ)
    (hcard_adj : card_adj ≤ 2 * (E_tilde ^ lsaExpC n)⁻¹) :
    let c := lsaExpC n
    let δ := E_tilde ^ lsaExpR n
    let ε := E_tilde ^ c
    let θ_top := Λ ^ lsaExpA n
    let ε_step := 2 * ε * θ_top⁻¹
    let β := E_tilde ^ ((1 : ℝ) / 4)
    let η := E_tilde ^ (7 * c / 4)
    let γ_n := (2 : ℝ) / ((n : ℝ) + 1)
    let E_tot := Eu / δ ^ 2 + halfSpaceShellConst n *
      ((ε_step ^ 2 + β ^ (2 * γ_n) + η) / δ ^ 2 +
        (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * η) + Eu / (δ ^ 2 * β ^ 2)) + Mδ)
    θ_top⁻¹ * (Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
        (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + card_adj * β) ≤
      (Real.sqrt (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) +
        7 + fmpIsoperimetricConst n / 2) * Λ ^ (c / 4) := by
  intro c δ ε θ_top ε_step β η γ_n E_tot
  have ⟨hc_pos, hc_le⟩ := lsaExpC_bounds hn
  have hΛ_pos : 0 < Λ := hEt_pos.trans_le hEt_le
  have ha_eq : lsaExpA n = c / 8 := lsaExpA_eq n
  have hδ_sq : δ ^ 2 = E_tilde ^ c := by
    dsimp only [δ, c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hEt_pos.le, lsaExpR_eq]; congr 1; ring
  have hβ_γ : β ^ γ_n = E_tilde ^ (2 * c) := by
    dsimp only [β, γ_n, c]
    rw [← Real.rpow_mul hEt_pos.le, quarter_mul_gamma_eq]
  have hβ_2γ : β ^ (2 * γ_n) = E_tilde ^ (4 * c) := by
    dsimp only [β, γ_n, c]
    rw [← Real.rpow_mul hEt_pos.le, quarter_mul_two_gamma_eq]
  have hβ_sq : β ^ 2 = E_tilde ^ ((1 : ℝ) / 2) := by
    dsimp only [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hEt_pos.le]; norm_num
  have h34_nn : 0 ≤ 3 * c / 4 := by positivity
  have h38_nn : 0 ≤ 3 * c / 8 := by positivity
  have ht1 : Eu / δ ^ 2 ≤ Λ ^ (3 * c / 4) := by
    rw [hδ_sq]
    calc Eu / E_tilde ^ c
        ≤ E_tilde ^ (1 : ℝ) / E_tilde ^ c := by
          rw [Real.rpow_one]
          exact div_le_div_of_nonneg_right hEu_le (Real.rpow_pos_of_pos hEt_pos c).le
      _ = E_tilde ^ (1 - c) := (Real.rpow_sub hEt_pos 1 c).symm
      _ ≤ Λ ^ (3 * c / 4) :=
          rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h34_nn (by linarith)
  have ht2 : ε_step ^ 2 / δ ^ 2 ≤ 4 * Λ ^ (3 * c / 4) := by
    rw [hδ_sq]; dsimp only [ε_step, ε, θ_top]
    have hθ_sq : ((Λ ^ lsaExpA n)⁻¹) ^ 2 = Λ ^ (-2 * lsaExpA n) := by
      rw [inv_pow, ← Real.rpow_natCast (Λ ^ lsaExpA n) 2, ← Real.rpow_mul hΛ_pos.le,
        ← Real.rpow_neg hΛ_pos.le]; congr 1; ring
    have halg : (2 * E_tilde ^ c * (Λ ^ lsaExpA n)⁻¹) ^ 2 / E_tilde ^ c =
        4 * (E_tilde ^ c * ((Λ ^ lsaExpA n)⁻¹) ^ 2) := by
      have hne := (Real.rpow_pos_of_pos hEt_pos c).ne'; field_simp [hne]; ring
    rw [halg, hθ_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc E_tilde ^ c * Λ ^ (-2 * lsaExpA n)
        ≤ Λ ^ c * Λ ^ (-2 * lsaExpA n) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hEt_pos.le hEt_le hc_pos.le)
            (Real.rpow_nonneg hΛ_pos.le _)
      _ = Λ ^ (c + -2 * lsaExpA n) := (Real.rpow_add hΛ_pos _ _).symm
      _ = Λ ^ (3 * c / 4) := by congr 1; rw [ha_eq]; ring
  have ht3 : β ^ (2 * γ_n) / δ ^ 2 ≤ Λ ^ (3 * c / 4) := by
    rw [hβ_2γ, hδ_sq, ← Real.rpow_sub hEt_pos, show 4 * c - c = 3 * c by ring]
    exact rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h34_nn (by linarith)
  have ht4 : η / δ ^ 2 ≤ Λ ^ (3 * c / 4) := by
    dsimp only [η]; rw [hδ_sq, ← Real.rpow_sub hEt_pos, show 7 * c / 4 - c = 3 * c / 4 by ring]
    exact Real.rpow_le_rpow hEt_pos.le hEt_le h34_nn
  have ht5 : Eu / (δ ^ 2 * η) ≤ Λ ^ (3 * c / 4) := by
    dsimp only [η]; rw [hδ_sq, ← Real.rpow_add hEt_pos]
    calc Eu / E_tilde ^ (c + 7 * c / 4)
        ≤ E_tilde ^ (1 : ℝ) / E_tilde ^ (c + 7 * c / 4) := by
          rw [Real.rpow_one]
          exact div_le_div_of_nonneg_right hEu_le (Real.rpow_pos_of_pos hEt_pos _).le
      _ = E_tilde ^ (1 - (c + 7 * c / 4)) := (Real.rpow_sub hEt_pos _ _).symm
      _ ≤ Λ ^ (3 * c / 4) :=
          rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h34_nn (by linarith)
  have ht6_base : Eu / (δ ^ 2 * β ^ 2) ≤ E_tilde ^ (1 / 2 - c) := by
    rw [hδ_sq, hβ_sq, ← Real.rpow_add hEt_pos]
    calc Eu / E_tilde ^ (c + 1 / 2)
        ≤ E_tilde ^ (1 : ℝ) / E_tilde ^ (c + 1 / 2) := by
          rw [Real.rpow_one]
          exact div_le_div_of_nonneg_right hEu_le (Real.rpow_pos_of_pos hEt_pos _).le
      _ = E_tilde ^ (1 - (c + 1 / 2)) := (Real.rpow_sub hEt_pos _ _).symm
      _ = E_tilde ^ (1 / 2 - c) := by congr 1; ring
  have ht6 : Eu / (δ ^ 2 * β ^ 2) ≤ Λ ^ (3 * c / 4) :=
    ht6_base.trans (rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h34_nn (by linarith))
  have ht6_38 : Eu / (δ ^ 2 * β ^ 2) ≤ Λ ^ (3 * c / 8) :=
    ht6_base.trans (rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h38_nn (by linarith))
  have ht7 : Mδ ≤ Λ ^ (3 * c / 4) := by
    calc Mδ ≤ Λ ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hMδ_le
      _ ≤ Λ ^ (3 * c / 4) := Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ_lt1.le (by linarith)
  have ht7_38 : Mδ ≤ Λ ^ (3 * c / 8) := by
    calc Mδ ≤ Λ ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hMδ_le
      _ ≤ Λ ^ (3 * c / 8) := Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ_lt1.le (by linarith)
  have hc_sh := (halfSpaceShellConst_pos hn).le
  have hfmp_nn := (fmpIsoperimetricConst_pos hn).le
  have hEtot_le : E_tot ≤
      (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) * Λ ^ (3 * c / 4) := by
    have hinner : (ε_step ^ 2 + β ^ (2 * γ_n) + η) / δ ^ 2 +
        (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * η) + Eu / (δ ^ 2 * β ^ 2)) + Mδ ≤
        (7 + fmpIsoperimetricConst n) * Λ ^ (3 * c / 4) := by
      rw [add_div, add_div]
      linarith [mul_le_mul_of_nonneg_left (add_le_add ht5 ht6) (by positivity :
        0 ≤ fmpIsoperimetricConst n / 2)]
    dsimp only [E_tot]
    linarith [mul_le_mul_of_nonneg_left hinner hc_sh]
  have hsqrt_Etot : Real.sqrt E_tot ≤
      Real.sqrt (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) * Λ ^ (3 * c / 8) := by
    refine (Real.sqrt_le_sqrt hEtot_le).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Λ ^ _), ← Real.rpow_mul hΛ_pos.le]
    congr 2; ring
  have hεs_38 : ε_step ≤ 2 * Λ ^ (3 * c / 8) := by
    dsimp only [ε_step, ε, θ_top]
    rw [← Real.rpow_neg hΛ_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc E_tilde ^ c * Λ ^ (-lsaExpA n)
        ≤ Λ ^ c * Λ ^ (-lsaExpA n) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hEt_pos.le hEt_le hc_pos.le)
            (Real.rpow_nonneg hΛ_pos.le _)
      _ = Λ ^ (c + -lsaExpA n) := (Real.rpow_add hΛ_pos _ _).symm
      _ ≤ Λ ^ (3 * c / 8) :=
          Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ_lt1.le (by rw [ha_eq]; linarith)
  have hβγ_38 : β ^ γ_n ≤ Λ ^ (3 * c / 8) := by
    rw [hβ_γ]; exact rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h38_nn (by linarith)
  have hcard_38 : card_adj * β ≤ 2 * Λ ^ (3 * c / 8) := by
    calc card_adj * β
        ≤ (2 * (E_tilde ^ c)⁻¹) * E_tilde ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hcard_adj (Real.rpow_nonneg hEt_pos.le _)
      _ = 2 * (E_tilde ^ (-c) * E_tilde ^ ((1 : ℝ) / 4)) := by
          rw [← Real.rpow_neg hEt_pos.le]; ring
      _ = 2 * E_tilde ^ (-c + 1 / 4) := by rw [← Real.rpow_add hEt_pos]
      _ ≤ 2 * Λ ^ (3 * c / 8) := mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 h38_nn (by linarith)) zero_le_two
  have hsum_38 : Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
      (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + card_adj * β ≤
      (Real.sqrt (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) +
        7 + fmpIsoperimetricConst n / 2) * Λ ^ (3 * c / 8) := by
    linarith [mul_le_mul_of_nonneg_left ht6_38 (by positivity : 0 ≤ fmpIsoperimetricConst n / 2)]
  have hθ_inv_pos : 0 < θ_top⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos hΛ_pos _)
  calc θ_top⁻¹ * (Real.sqrt E_tot + (ε_step + β ^ γ_n) + 2 * Mδ +
        (fmpIsoperimetricConst n / 2) * (Eu / (δ ^ 2 * β ^ 2)) + card_adj * β)
      ≤ θ_top⁻¹ * ((Real.sqrt (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) +
          7 + fmpIsoperimetricConst n / 2) * Λ ^ (3 * c / 8)) :=
        mul_le_mul_of_nonneg_left hsum_38 hθ_inv_pos.le
    _ = (Real.sqrt (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) +
          7 + fmpIsoperimetricConst n / 2) * (Λ ^ (-lsaExpA n) * Λ ^ (3 * c / 8)) := by
        dsimp only [θ_top]; rw [← Real.rpow_neg hΛ_pos.le]; ring
    _ = _ := by rw [← Real.rpow_add hΛ_pos]; congr 2; rw [ha_eq]; ring

private lemma lsa_caseA_and_caseB_drift_le {n : ℕ} (hn : 2 ≤ n)
    {E_tilde Λ Eu Mδ R₀ vol_bad : ℝ}
    (hEt_pos : 0 < E_tilde) (hEt_le : E_tilde ≤ Λ) (hΛ_lt1 : Λ < 1)
    (hEu_nn : 0 ≤ Eu) (hEu_le : Eu ≤ E_tilde) (hMδ_nn : 0 ≤ Mδ) (hMδ_le : Mδ ≤ Λ)
    (hR₀_pos : 0 < R₀) (hvol_le : vol_bad ≤ lsaBadConst n * Λ ^ lsaExpC n * R₀) :
    let c := lsaExpC n
    let β := E_tilde ^ ((1 : ℝ) / 4)
    let γ_n := (2 : ℝ) / ((n : ℝ) + 1)
    let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (0 ≤ ωₙ →
      2 * (2 * vol_bad + 2 * E_tilde ^ c * R₀) +
        nestedBallDriftConst n * (4 * β) ^ γ_n * R₀ ≤ lsaDriftConst n * Λ ^ (c / 4) * R₀) ∧
    ∀ {ℓ card_gaps card_adj d_near d_gaps d_adj : ℝ},
      ℓ ≤ E_tilde ^ c * R₀ →
      card_gaps ≤ 2 * (E_tilde ^ c)⁻¹ →
      card_adj ≤ 2 * (E_tilde ^ c)⁻¹ →
      d_near ≤ 2 * (vol_bad + 2 * ℓ) + nestedBallDriftConst n * (4 * β) ^ γ_n * R₀ →
      d_gaps ≤ 6 * vol_bad + card_gaps * (nestedBallDriftConst n * (4 * β) ^ γ_n * R₀) →
      d_adj ≤ halfSpaceShellConst n * ωₙ * (Λ ^ lsaExpA n)⁻¹ *
        (Real.sqrt (Eu / (E_tilde ^ lsaExpR n) ^ 2 + halfSpaceShellConst n *
            (((2 * E_tilde ^ c * (Λ ^ lsaExpA n)⁻¹) ^ 2 + β ^ (2 * γ_n) +
                E_tilde ^ (7 * c / 4)) / (E_tilde ^ lsaExpR n) ^ 2 +
              (fmpIsoperimetricConst n / 2) *
                (Eu / ((E_tilde ^ lsaExpR n) ^ 2 * E_tilde ^ (7 * c / 4)) +
                  Eu / ((E_tilde ^ lsaExpR n) ^ 2 * β ^ 2)) + Mδ)) +
          (2 * E_tilde ^ c * (Λ ^ lsaExpA n)⁻¹ + β ^ γ_n) + 2 * Mδ +
          (fmpIsoperimetricConst n / 2) * (Eu / ((E_tilde ^ lsaExpR n) ^ 2 * β ^ 2)) +
          card_adj * β) * R₀ →
      d_near + d_gaps + d_adj ≤ lsaDriftConst n * Λ ^ (c / 4) * R₀ := by
  intro c β γ_n ωₙ
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have ⟨hc_pos, _⟩ := lsaExpC_bounds hn
  have hΛ_pos : 0 < Λ := hEt_pos.trans_le hEt_le
  have hc4_nn : 0 ≤ c / 4 := by positivity
  have hΛc_le : Λ ^ c ≤ Λ ^ (c / 4) :=
    Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ_lt1.le (by linarith)
  have hEtc_le : E_tilde ^ c ≤ Λ ^ (c / 4) :=
    rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 hc4_nn (by linarith)
  have hbad_pos : 0 < lsaBadConst n := by
    have := fmpIsoperimetricConst_pos hn; dsimp only [lsaBadConst]; positivity
  have hvol_c4 : vol_bad ≤ lsaBadConst n * Λ ^ (c / 4) * R₀ :=
    hvol_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΛc_le hbad_pos.le) hR₀_pos.le)
  have h4β_pow : (4 * β) ^ γ_n ≤ 4 * E_tilde ^ (2 * c) := by
    have hγ_le1 : γ_n ≤ 1 := by dsimp only [γ_n]; exact (div_le_one (by linarith)).2 (by linarith)
    have h4p : (4 : ℝ) ^ γ_n ≤ 4 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_le1
    have hβp : β ^ γ_n = E_tilde ^ (2 * c) := by
      dsimp only [β, γ_n, c]; rw [← Real.rpow_mul hEt_pos.le, quarter_mul_gamma_eq]
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hEt_pos.le _), hβp]
    exact mul_le_mul_of_nonneg_right h4p (Real.rpow_nonneg hEt_pos.le _)
  have hnb_pos := nestedBallDriftConst_pos n
  have hnb_single : nestedBallDriftConst n * (4 * β) ^ γ_n * R₀ ≤
      4 * nestedBallDriftConst n * Λ ^ (c / 4) * R₀ := by
    have h2c : E_tilde ^ (2 * c) ≤ Λ ^ (c / 4) :=
      rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 hc4_nn (by linarith)
    have h1 : (4 * β) ^ γ_n ≤ 4 * Λ ^ (c / 4) := h4β_pow.trans (by linarith)
    calc nestedBallDriftConst n * (4 * β) ^ γ_n * R₀
        ≤ nestedBallDriftConst n * (4 * Λ ^ (c / 4)) * R₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hnb_pos.le) hR₀_pos.le
      _ = 4 * nestedBallDriftConst n * Λ ^ (c / 4) * R₀ := by ring
  have hc_sh := (halfSpaceShellConst_pos hn).le
  have hfmp_nn := (fmpIsoperimetricConst_pos hn).le
  refine ⟨fun hω_nn ↦ ?_, fun {ℓ cg ca dn dg da} hℓ hcg hca hdn hdg hda ↦ ?_⟩
  · have hsh_nn : 0 ≤ halfSpaceShellConst n * ωₙ *
        (Real.sqrt (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) +
          7 + fmpIsoperimetricConst n / 2) := by positivity
    have hΛR_pos : 0 < Λ ^ (c / 4) * R₀ := mul_pos (Real.rpow_pos_of_pos hΛ_pos _) hR₀_pos
    dsimp only [lsaDriftConst]
    nlinarith [mul_le_mul_of_nonneg_right hEtc_le hR₀_pos.le]
  · have hω_nn : 0 ≤ ωₙ := measureReal_nonneg
    have hℓ_c4 : ℓ ≤ Λ ^ (c / 4) * R₀ :=
      hℓ.trans (mul_le_mul_of_nonneg_right hEtc_le hR₀_pos.le)
    have hcg_term : cg * (nestedBallDriftConst n * (4 * β) ^ γ_n * R₀) ≤
        8 * nestedBallDriftConst n * Λ ^ (c / 4) * R₀ := by
      have hterm_nn : 0 ≤ nestedBallDriftConst n * (4 * β) ^ γ_n * R₀ :=
        mul_nonneg (mul_nonneg hnb_pos.le
          (Real.rpow_nonneg (by positivity) _)) hR₀_pos.le
      calc cg * (nestedBallDriftConst n * (4 * β) ^ γ_n * R₀)
          ≤ (2 * (E_tilde ^ c)⁻¹) *
              (nestedBallDriftConst n * (4 * E_tilde ^ (2 * c)) * R₀) := by
            refine (mul_le_mul_of_nonneg_right hcg hterm_nn).trans
              (mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h4β_pow hnb_pos.le) hR₀_pos.le
        _ = 8 * nestedBallDriftConst n * (E_tilde ^ (-c) * E_tilde ^ (2 * c)) * R₀ := by
            rw [← Real.rpow_neg hEt_pos.le]; ring
        _ = 8 * nestedBallDriftConst n * E_tilde ^ c * R₀ := by
            rw [← Real.rpow_add hEt_pos, show -c + 2 * c = c by ring]
        _ ≤ 8 * nestedBallDriftConst n * Λ ^ (c / 4) * R₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEtc_le (by positivity))
              hR₀_pos.le
    have hadj_core := lsa_etot_sqrt_and_adj_le hn hEt_pos hEt_le hΛ_lt1 hEu_nn hEu_le
      hMδ_nn hMδ_le hca
    have hda_c4 : da ≤ halfSpaceShellConst n * ωₙ *
        (Real.sqrt (1 + halfSpaceShellConst n * (7 + fmpIsoperimetricConst n)) +
          7 + fmpIsoperimetricConst n / 2) * Λ ^ (c / 4) * R₀ := by
      rw [mul_assoc (halfSpaceShellConst n * ωₙ) (Λ ^ lsaExpA n)⁻¹] at hda
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hadj_core (mul_nonneg hc_sh hω_nn)) hR₀_pos.le
      exact (hda.trans hstep).trans_eq (by dsimp only [c]; ring)
    dsimp only [lsaDriftConst]
    linarith

/-! ### 3. Telescoping Sum, Pair Level-Set Drift, and Uniform Small-`Λ` Drift -/

private lemma norm_sub_triangle {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  simpa only [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)

private lemma norm_sub_le_sum_fin {E : Type*} [SeminormedAddCommGroup E]
    {K : ℕ} (hk : 1 ≤ K) (y : Fin K → E) (j₀ : Fin K) :
    ‖y j₀ - y ⟨0, hk⟩‖ ≤
      ∑ j : Fin (K - 1), ‖y ⟨j.val, by omega⟩ - y ⟨j.val + 1, by omega⟩‖ := by
  have hstep : ∀ (m : ℕ) (hm : m < K),
      ‖y ⟨m, hm⟩ - y ⟨0, hk⟩‖ ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (K - 1) ↦ j.val < m),
          ‖y ⟨j.val, by omega⟩ - y ⟨j.val + 1, by omega⟩‖ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hem : (Finset.univ.filter fun j : Fin (K - 1) ↦ j.val < 0) = ∅ := by
        ext j; simp
      have heq : (⟨0, hm⟩ : Fin K) = ⟨0, hk⟩ := rfl
      rw [hem, Finset.sum_empty, heq, sub_self, norm_zero]
    | succ m ih =>
      intro hm1
      have hm : m < K := by omega
      let jm : Fin (K - 1) := ⟨m, by omega⟩
      have hflt : (Finset.univ.filter fun j : Fin (K - 1) ↦ j.val < m + 1) =
          insert jm (Finset.univ.filter fun j : Fin (K - 1) ↦ j.val < m) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ by
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with heq | hlt
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr hlt,
          fun h ↦ h.elim (fun heq ↦ by rw [heq]; dsimp [jm]; omega) (fun hlt ↦ by omega)⟩
      have hnot : jm ∉ Finset.univ.filter (fun j : Fin (K - 1) ↦ j.val < m) := by
        simp [jm]
      rw [hflt, Finset.sum_insert hnot]
      have htri := norm_sub_triangle (y ⟨m + 1, hm1⟩) (y ⟨m, hm⟩) (y ⟨0, hk⟩)
      have hrev : ‖y ⟨m + 1, hm1⟩ - y ⟨m, hm⟩‖ =
          ‖y ⟨jm.val, by omega⟩ - y ⟨jm.val + 1, by omega⟩‖ := norm_sub_rev _ _
      linarith [ih hm]
  exact (hstep j₀.val j₀.isLt).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _)

private lemma rpow_inv_nat_pow_mul {μ ω : ℝ} {n : ℕ} (hn : 1 ≤ n) (hμ : 0 < μ) (hω : 0 < ω) :
    ((μ / ω) ^ (n : ℝ)⁻¹) ^ n * ω = μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  rw [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (div_pos hμ hω).le,
    inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hω.ne']

private lemma pair_drift_of_levels {n : ℕ} (hn : 2 ≤ n)
    {U : ℝ → Set (EuclideanSpace ℝ (Fin n))}
    (hU_anti : Antitone U) (hU_fin : ∀ t, volume (U t) ≠ ∞)
    {t₁ t₂ : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {ρ₁ ρ₂ R_top R₀ β : ℝ}
    (hRtop_pos : 0 < R_top) (hρ₁_ge : R_top ≤ ρ₁) (hρ₂_ge : R_top ≤ ρ₂)
    (hρ₁_le : ρ₁ ≤ R₀) (hρ₂_le : ρ₂ ≤ R₀)
    (hρ_ord : (t₁ ≤ t₂ → ρ₂ ≤ ρ₁) ∧ (t₂ ≤ t₁ → ρ₁ ≤ ρ₂))
    (hΔρ : |ρ₁ - ρ₂| ≤ nestedBallDriftThresh n * R_top)
    (hβ_pos : 0 < β) (h4β : 4 * β ≤ nestedBallDriftThresh n)
    (hU₁ : volume.real (U t₁ ∆ ball x₁ ρ₁) ≤
      2 * β * (ρ₁ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hU₂ : volume.real (U t₂ ∆ ball x₂ ρ₂) ≤
      2 * β * (ρ₂ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    ‖x₁ - x₂‖ ≤ 2 * |ρ₁ - ρ₂| +
      nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * R₀ := by
  have hnb_nn : 0 ≤ nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) :=
    mul_nonneg (nestedBallDriftConst_pos n).le (Real.rpow_nonneg (by positivity) _)
  have hth_nn := (nestedBallDriftThresh_pos (n := n)).1.le
  rcases le_total t₁ t₂ with h12 | h21
  · have hρ21 := hρ_ord.1 h12
    have hdiff_eq : ρ₁ - ρ₂ = |ρ₁ - ρ₂| := (abs_of_nonneg (sub_nonneg.2 hρ21)).symm
    have hΔ1 : ρ₁ - ρ₂ ≤ nestedBallDriftThresh n * ρ₂ := by
      rw [hdiff_eq]
      exact hΔρ.trans (mul_le_mul_of_nonneg_left hρ₂_ge hth_nn)
    have hd := norm_sub_le_of_subset_of_symmDiff_ball hn (hU_anti h12) (hU_fin t₁)
      (hRtop_pos.trans_le hρ₂_ge) hρ21 hΔ1 (by positivity) (by positivity)
      (by linarith) hU₁ hU₂
    rw [show 2 * β + 2 * β = 4 * β by ring, hdiff_eq] at hd
    exact hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hρ₂_le hnb_nn))
  · have hρ12 := hρ_ord.2 h21
    have hdiff_eq : ρ₂ - ρ₁ = |ρ₁ - ρ₂| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hρ12)]
    have hΔ2 : ρ₂ - ρ₁ ≤ nestedBallDriftThresh n * ρ₁ := by
      rw [hdiff_eq]
      exact hΔρ.trans (mul_le_mul_of_nonneg_left hρ₁_ge hth_nn)
    have hd := norm_sub_le_of_subset_of_symmDiff_ball hn (hU_anti h21) (hU_fin t₂)
      (hRtop_pos.trans_le hρ₁_ge) hρ12 hΔ2 (by positivity) (by positivity)
      (by linarith) hU₂ hU₁
    rw [norm_sub_rev x₂ x₁, show 2 * β + 2 * β = 4 * β by ring, hdiff_eq] at hd
    exact hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hρ₁_le hnb_nn))

private lemma exists_near_optimal_ball_at_level {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) {t β : ℝ} (hβ : 0 < β)
    (hμ_pos : 0 < distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω 2)) t)
    (hα_le : fraenkelAsymmetry volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      t < |W1p.value (u : W1p volume Ω 2) x|} ≤ β) :
    let E := EuclideanSpace ℝ (Fin n)
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let ωₙ := volume.real (ball (0 : E) 1)
    ∃ y : E, volume.real ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
        ball y ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) ≤ 2 * β * μu t := by
  intro E μu ωₙ
  let Ut := {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
  have hU_vol : volume.real Ut = μu t :=
    (distributionFun_restrict_eq (W1p.value (u : W1p volume Ω 2)) t).symm
  have hU_fin : volume Ut ≠ ∞ := ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
  have hU_ne0 : volume Ut ≠ 0 := fun hz ↦ by
    have h0 : μu t = 0 := by rw [← hU_vol, measureReal_def, hz, ENNReal.toReal_zero]
    exact hμ_pos.ne' h0
  obtain ⟨y, hy⟩ := exists_ball_near_fraenkelAsymmetry hU_ne0 hU_fin hβ
  have hsym : symmetrizedRadius volume Ut = (μu t / ωₙ) ^ (n : ℝ)⁻¹ := by
    rw [symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (by omega), hU_vol]
  rw [hsym, hU_vol] at hy
  exact ⟨y, hy.trans (mul_le_mul_of_nonneg_right (by linarith only [hα_le]) hμ_pos.le)⟩

private lemma two_mul_eps_mul_le_step {d ε R₀ θ r : ℝ}
    (hθ : 0 < θ) (hε : 0 < ε) (hd : d ≤ 2 * (ε * R₀)) (hθR : θ * R₀ ≤ r) :
    d ≤ (2 * ε * θ⁻¹) * r := by
  have h1 : 2 * (ε * R₀) = (2 * ε * θ⁻¹) * (θ * R₀) := by
    rw [show (2 * ε * θ⁻¹) * (θ * R₀) = 2 * ε * (θ⁻¹ * θ) * R₀ by ring,
      inv_mul_cancel₀ hθ.ne', mul_one]
    ring
  exact (hd.trans_eq h1).trans (mul_le_mul_of_nonneg_left hθR (by positivity))

private lemma abstract_caseB_grid {n : ℕ} (hn1 : 1 ≤ n)
    {tMax R₁ R₀ ε θ_top β : ℝ} (v ρ α : ℝ → ℝ) {B_bad : Set ℝ}
    (hR₀_pos : 0 < R₀) (hε_pos : 0 < ε) (hθ_pos : 0 < θ_top) (hθ_lt1 : θ_top < 1)
    (hRtop_le_R₁ : θ_top ^ (n : ℝ)⁻¹ * R₀ ≤ R₁) (hR₁_lt_R₀ : R₁ < R₀)
    (hm_Bbad : MeasurableSet B_bad) (hBbad_sub : B_bad ⊆ Ioo R₁ R₀)
    (hgood : ∀ r ∈ Ioo R₁ R₀ \ B_bad,
      v r ∈ Ioo 0 tMax ∧ ρ (v r) = r ∧ α (v r) ≤ β ∧ ∀ y ∈ Ioo 0 r, v r < v y)
    (hCaseB : 2 * volume.real B_bad + 2 * ε * R₀ < R₀ - R₁) :
    ∃ (ℓ : ℝ) (K : ℕ) (hk : 1 ≤ K) (tAnchor rAnchor : Fin K → ℝ)
      (Adj Gaps : Finset (Fin (K - 1))),
      ℓ ≤ ε * R₀ ∧
      StrictAnti tAnchor ∧
      (∀ j : Fin K, tAnchor j ∈ Ioo 0 tMax) ∧
      (∀ j : Fin K, ρ (tAnchor j) = rAnchor j) ∧
      (∀ j : Fin K, θ_top ^ (n : ℝ)⁻¹ * R₀ ≤ rAnchor j) ∧
      (∀ j : Fin K, α (tAnchor j) ≤ β) ∧
      (∀ j ∈ Adj, rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩ ≤
        (2 * ε * θ_top⁻¹) * rAnchor ⟨j.val, by omega⟩) ∧
      (∑ j ∈ Gaps, (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩) ≤
        3 * volume.real B_bad) ∧
      (∀ r ∈ Ioo R₁ R₀, ∃ j₀ : Fin K, |r - rAnchor j₀| ≤ volume.real B_bad + 2 * ℓ) ∧
      (∀ S : Finset (Fin (K - 1)), (S.card : ℝ) ≤ 2 * ε⁻¹) ∧
      Disjoint Gaps Adj ∧ Gaps ∪ Adj = Finset.univ ∧ StrictMono rAnchor := by
  have hRtop_pos : 0 < θ_top ^ (n : ℝ)⁻¹ * R₀ := mul_pos (Real.rpow_pos_of_pos hθ_pos _) hR₀_pos
  obtain ⟨M, ℓ, hM1, hℓ_pos, hspan, hℓ_le, hM_le, hB_lt⟩ :=
    lsa_grid_mesh_exists (hRtop_pos.trans_le hRtop_le_R₁) hε_pos hR₀_pos
      measureReal_nonneg hCaseB
  obtain ⟨K, hk, hkM, mAnchor, rAnchor, _, hr_strict, hr_mem, hadj_2ℓ, hgap_sum, hnear⟩ :=
    one_dim_good_grid_and_gaps hR₁_lt_R₀ hℓ_pos hM1 hspan hm_Bbad hBbad_sub hB_lt
  let tAnchor : Fin K → ℝ := fun j ↦ v (rAnchor j)
  have ht_anti : StrictAnti tAnchor := fun i j hij ↦
    (hgood (rAnchor j) (hr_mem j)).2.2.2 (rAnchor i)
      ⟨(hRtop_pos.trans_le hRtop_le_R₁).trans (hr_mem i).1.1, hr_strict hij⟩
  have ht_mem : ∀ j : Fin K, tAnchor j ∈ Ioo 0 tMax := fun j ↦ (hgood _ (hr_mem j)).1
  have hr_eq : ∀ j : Fin K, ρ (tAnchor j) = rAnchor j := fun j ↦ (hgood _ (hr_mem j)).2.1
  have hr_ge : ∀ j : Fin K, θ_top ^ (n : ℝ)⁻¹ * R₀ ≤ rAnchor j := fun j ↦
    hRtop_le_R₁.trans (hr_mem j).1.1.le
  have hα_le : ∀ j : Fin K, α (tAnchor j) ≤ β := fun j ↦ (hgood _ (hr_mem j)).2.2.1
  let Adj := Finset.univ.filter fun j : Fin (K - 1) ↦
    (mAnchor ⟨j.val + 1, by omega⟩).val = (mAnchor ⟨j.val, by omega⟩).val + 1
  let Gaps := Finset.univ.filter fun j : Fin (K - 1) ↦
    (mAnchor ⟨j.val + 1, by omega⟩).val ≠ (mAnchor ⟨j.val, by omega⟩).val + 1
  have hadj_step : ∀ j ∈ Adj,
      rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩ ≤
        (2 * ε * θ_top⁻¹) * rAnchor ⟨j.val, by omega⟩ := fun j hj ↦ by
    have h2ℓ := hadj_2ℓ j (Finset.mem_filter.1 hj).2
    have hθ_le : θ_top * R₀ ≤ rAnchor ⟨j.val, by omega⟩ := by
      refine (mul_le_mul_of_nonneg_right ?_ hR₀_pos.le).trans (hr_ge _)
      have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt1.le hinv_le1
    exact two_mul_eps_mul_le_step hθ_pos hε_pos
      (h2ℓ.trans (mul_le_mul_of_nonneg_left hℓ_le zero_le_two)) hθ_le
  have hcard_bound : ∀ S : Finset (Fin (K - 1)), (S.card : ℝ) ≤ 2 * ε⁻¹ := fun S ↦ by
    have hc1 : S.card ≤ M := ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _)).trans
      ((Nat.sub_le K 1).trans hkM)
    exact (Nat.cast_le.2 hc1).trans hM_le
  have hdisj : Disjoint Gaps Adj := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1 h2
  have hunion : Gaps ∪ Adj = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Gaps, Adj]
    rw [iff_true]; exact ne_or_eq _ _
  exact ⟨ℓ, K, hk, tAnchor, rAnchor, Adj, Gaps, hℓ_le, ht_anti, ht_mem, hr_eq, hr_ge, hα_le,
    hadj_step, hgap_sum, hnear, hcard_bound, hdisj, hunion, hr_strict⟩

private lemma abstract_caseB_telescope_and_bound {E : Type*} [SeminormedAddCommGroup E]
    {K : ℕ} (hk : 1 ≤ K) {tMax R₁ R₀ thresh vol_bad ℓ ε nb_step : ℝ}
    {ρ : ℝ → ℝ} {tAnchor rAnchor : Fin K → ℝ} {yAnchor : Fin K → E}
    {Adj Gaps : Finset (Fin (K - 1))} (P_opt : ℝ → E → Prop)
    (hε_pos : 0 < ε) (hR₀_pos : 0 < R₀) (hvol_nn : 0 ≤ vol_bad)
    (hℓ_le : ℓ ≤ ε * R₀) (h3bad_le : 3 * vol_bad + 2 * ε * R₀ ≤ thresh)
    (hpair : ∀ {t₁ t₂ : ℝ} {x₁ x₂ : E},
      t₁ ∈ Ioo 0 tMax → t₂ ∈ Ioo 0 tMax → |ρ t₁ - ρ t₂| ≤ thresh →
      P_opt t₁ x₁ → P_opt t₂ x₂ → ‖x₁ - x₂‖ ≤ 2 * |ρ t₁ - ρ t₂| + nb_step)
    (ht_mem : ∀ j : Fin K, tAnchor j ∈ Ioo 0 tMax)
    (hr_eq : ∀ j : Fin K, ρ (tAnchor j) = rAnchor j)
    (hr_strict : StrictMono rAnchor)
    (hy_opt_t : ∀ j : Fin K, P_opt (tAnchor j) (yAnchor j))
    (hgap_sum : ∑ j ∈ Gaps, (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩) ≤
      3 * vol_bad)
    (hnear : ∀ r ∈ Ioo R₁ R₀, ∃ j₀ : Fin K, |r - rAnchor j₀| ≤ vol_bad + 2 * ℓ)
    (hdisj : Disjoint Gaps Adj) (hunion : Gaps ∪ Adj = Finset.univ)
    {t : ℝ} (ht : t ∈ Ioo 0 tMax) (hρt : ρ t ∈ Ioo R₁ R₀) {x : E} (hx : P_opt t x) :
    ‖x - yAnchor ⟨0, hk⟩‖ ≤
      (2 * (vol_bad + 2 * ℓ) + nb_step) +
      (6 * vol_bad + (Gaps.card : ℝ) * nb_step) +
      ∑ j ∈ Adj, ‖yAnchor ⟨j.val, by omega⟩ - yAnchor ⟨j.val + 1, by omega⟩‖ := by
  have h2εR_nn : 0 ≤ 2 * ε * R₀ := mul_nonneg (mul_nonneg zero_le_two hε_pos.le) hR₀_pos.le
  have hgap_drift : ∑ j ∈ Gaps, ‖yAnchor ⟨j.val, by omega⟩ - yAnchor ⟨j.val + 1, by omega⟩‖ ≤
      6 * vol_bad + (Gaps.card : ℝ) * nb_step := by
    have heach : ∀ j ∈ Gaps, ‖yAnchor ⟨j.val, by omega⟩ - yAnchor ⟨j.val + 1, by omega⟩‖ ≤
        2 * (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩) + nb_step :=
      fun j hj ↦ by
        have hpos_j : ∀ i ∈ Gaps,
            0 ≤ rAnchor ⟨i.val + 1, by omega⟩ - rAnchor ⟨i.val, by omega⟩ := fun i _ ↦
          sub_nonneg.2 (hr_strict (Fin.lt_def.2 (Nat.lt_succ_self i.val))).le
        have hsingle := (Finset.single_le_sum hpos_j hj).trans hgap_sum
        have habs : |ρ (tAnchor ⟨j.val, by omega⟩) - ρ (tAnchor ⟨j.val + 1, by omega⟩)| =
            rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩ := by
          rw [hr_eq, hr_eq, abs_sub_comm, abs_of_nonneg (hpos_j j hj)]
        have hp := hpair (ht_mem ⟨j.val, by omega⟩) (ht_mem ⟨j.val + 1, by omega⟩)
          (by rw [habs]; linarith only [hsingle, h3bad_le, h2εR_nn])
          (hy_opt_t _) (hy_opt_t _)
        rwa [habs] at hp
    have h23 : 2 * (∑ j ∈ Gaps, (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩)) ≤
        6 * vol_bad := (mul_le_mul_of_nonneg_left hgap_sum zero_le_two).trans_eq (by ring)
    calc ∑ j ∈ Gaps, ‖yAnchor ⟨j.val, by omega⟩ - yAnchor ⟨j.val + 1, by omega⟩‖
        ≤ ∑ j ∈ Gaps,
            (2 * (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩) + nb_step) :=
          Finset.sum_le_sum heach
      _ = 2 * (∑ j ∈ Gaps, (rAnchor ⟨j.val + 1, by omega⟩ - rAnchor ⟨j.val, by omega⟩)) +
            (Gaps.card : ℝ) * nb_step := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 6 * vol_bad + (Gaps.card : ℝ) * nb_step := add_le_add h23 le_rfl
  obtain ⟨j₀, hj₀⟩ := hnear (ρ t) hρt
  have hnear_drift : ‖x - yAnchor j₀‖ ≤ 2 * (vol_bad + 2 * ℓ) + nb_step := by
    have h2ℓ_le : 2 * ℓ ≤ 2 * ε * R₀ :=
      (mul_le_mul_of_nonneg_left hℓ_le zero_le_two).trans_eq (mul_assoc 2 ε R₀).symm
    have hΔ : |ρ t - ρ (tAnchor j₀)| ≤ thresh := by
      rw [hr_eq j₀]; linarith only [hj₀, h2ℓ_le, h3bad_le, hvol_nn]
    have hp := hpair ht (ht_mem j₀) hΔ hx (hy_opt_t j₀)
    rw [hr_eq j₀] at hp
    exact hp.trans (add_le_add (mul_le_mul_of_nonneg_left hj₀ zero_le_two) le_rfl)
  have htele : ‖yAnchor j₀ - yAnchor ⟨0, hk⟩‖ ≤
      (∑ j ∈ Gaps, ‖yAnchor ⟨j.val, by omega⟩ - yAnchor ⟨j.val + 1, by omega⟩‖) +
        ∑ j ∈ Adj, ‖yAnchor ⟨j.val, by omega⟩ - yAnchor ⟨j.val + 1, by omega⟩‖ := by
    rw [← Finset.sum_union hdisj, hunion]
    exact norm_sub_le_sum_fin hk yAnchor j₀
  exact (norm_sub_triangle x (yAnchor j₀) (yAnchor ⟨0, hk⟩)).trans
    ((add_le_add hnear_drift (htele.trans (add_le_add hgap_drift le_rfl))).trans_eq
      (add_assoc _ _ _).symm)

private abbrev superlevelAbs {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p0 volume Ω 2) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < |W1p.value (u : W1p volume Ω 2) x|}

private abbrev distFunW1p0 {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p0 volume Ω 2) (t : ℝ) : ℝ :=
  distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (W1p.value (u : W1p volume Ω 2)) t

private abbrev symmRadW1p0 {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p0 volume Ω 2) (t : ℝ) : ℝ :=
  (distFunW1p0 Ω u t / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹

private abbrev suppRadW1p0 {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (u : W1p0 volume Ω 2) : ℝ :=
  (volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0} /
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹

private lemma level_pair_drift_w1p {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    {tMax R₁ R_top R₀ β : ℝ}
    (hRtop_pos : 0 < R_top) (hRtop_le_R₁ : R_top ≤ R₁)
    (hβ_pos : 0 < β) (h4β_le : 4 * β ≤ nestedBallDriftThresh n)
    (hρ_on_Ioo : ∀ t ∈ Ioo 0 tMax,
      0 < distFunW1p0 Ω u t ∧ R₁ < symmRadW1p0 Ω u t ∧ symmRadW1p0 Ω u t < R₀)
    {t₁ t₂ : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (ht₁ : t₁ ∈ Ioo 0 tMax) (ht₂ : t₂ ∈ Ioo 0 tMax)
    (hΔ : |symmRadW1p0 Ω u t₁ - symmRadW1p0 Ω u t₂| ≤ nestedBallDriftThresh n * R_top)
    (hx₁ : volume.real (superlevelAbs Ω u t₁ ∆ ball x₁ (symmRadW1p0 Ω u t₁)) ≤
      2 * β * distFunW1p0 Ω u t₁)
    (hx₂ : volume.real (superlevelAbs Ω u t₂ ∆ ball x₂ (symmRadW1p0 Ω u t₂)) ≤
      2 * β * distFunW1p0 Ω u t₂) :
    ‖x₁ - x₂‖ ≤ 2 * |symmRadW1p0 Ω u t₁ - symmRadW1p0 Ω u t₂| +
      nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * R₀ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hU_anti : Antitone (superlevelAbs Ω u) := fun _ _ h12 _ hx ↦
    ⟨hx.1, lt_of_le_of_lt h12 hx.2⟩
  have hU_fin : ∀ t, volume (superlevelAbs Ω u t) ≠ ∞ := fun _ ↦
    ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
  have hρ_anti : Antitone (symmRadW1p0 Ω u) := fun _ _ h12 ↦ Real.rpow_le_rpow
    (div_nonneg (distributionFun_nonneg _ _ _) hω_pos.le)
    (div_le_div_of_nonneg_right (antitone_distributionFun _ _ h12) hω_pos.le)
    (inv_nonneg.2 hn_pos.le)
  exact pair_drift_of_levels hn hU_anti hU_fin hRtop_pos
    (hRtop_le_R₁.trans (hρ_on_Ioo t₁ ht₁).2.1.le)
    (hRtop_le_R₁.trans (hρ_on_Ioo t₂ ht₂).2.1.le)
    (hρ_on_Ioo t₁ ht₁).2.2.le (hρ_on_Ioo t₂ ht₂).2.2.le
    ⟨fun h ↦ hρ_anti h, fun h ↦ hρ_anti h⟩ hΔ hβ_pos h4β_le
    (hx₁.trans_eq (congrArg (2 * β * ·)
      (rpow_inv_nat_pow_mul hn1 (hρ_on_Ioo t₁ ht₁).1 hω_pos).symm))
    (hx₂.trans_eq (congrArg (2 * β * ·)
      (rpow_inv_nat_pow_mul hn1 (hρ_on_Ioo t₂ ht₂).1 hω_pos).symm))

private lemma exists_center_drift_caseA_w1p {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    {tMax R₁ R_top R₀ ε β vol_bad D_out : ℝ}
    (hRtop_pos : 0 < R_top) (hRtop_le_R₁ : R_top ≤ R₁)
    (hβ_pos : 0 < β) (h4β_le : 4 * β ≤ nestedBallDriftThresh n)
    (hvol_nn : 0 ≤ vol_bad)
    (h3bad_le : 3 * vol_bad + 2 * ε * R₀ ≤ nestedBallDriftThresh n * R_top)
    (hcaseA_alg : 2 * (2 * vol_bad + 2 * ε * R₀) +
      nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * R₀ ≤ D_out)
    (hρ_on_Ioo : ∀ t ∈ Ioo 0 tMax,
      0 < distFunW1p0 Ω u t ∧ R₁ < symmRadW1p0 Ω u t ∧ symmRadW1p0 Ω u t < R₀)
    (hCaseA : R₀ - R₁ ≤ 2 * vol_bad + 2 * ε * R₀) :
    ∃ c₀ : EuclideanSpace ℝ (Fin n), ∀ t ∈ Ioo 0 tMax,
      fraenkelAsymmetry volume (superlevelAbs Ω u t) ≤ β →
      ∀ x : EuclideanSpace ℝ (Fin n),
        volume.real (superlevelAbs Ω u t ∆ ball x (symmRadW1p0 Ω u t)) ≤
          2 * β * distFunW1p0 Ω u t →
        ‖x - c₀‖ ≤ D_out := by
  by_cases hex : ∃ t₀ ∈ Ioo 0 tMax, fraenkelAsymmetry volume (superlevelAbs Ω u t₀) ≤ β
  · obtain ⟨t₀, ht₀, hα₀⟩ := hex
    obtain ⟨c₀, hc₀⟩ := exists_near_optimal_ball_at_level hn hΩ u hβ_pos
      (hρ_on_Ioo t₀ ht₀).1 hα₀
    refine ⟨c₀, fun t ht _ x hx ↦ ?_⟩
    have hΔ : |symmRadW1p0 Ω u t - symmRadW1p0 Ω u t₀| ≤ 2 * vol_bad + 2 * ε * R₀ := by
      have h1 := (hρ_on_Ioo t ht).2; have h2 := (hρ_on_Ioo t₀ ht₀).2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hCaseA]
    have hp := level_pair_drift_w1p hn hΩ u hRtop_pos hRtop_le_R₁ hβ_pos h4β_le hρ_on_Ioo
      ht ht₀ (hΔ.trans (by linarith only [h3bad_le, hvol_nn])) hx hc₀
    exact hp.trans ((add_le_add (mul_le_mul_of_nonneg_left hΔ zero_le_two) le_rfl).trans
      hcaseA_alg)
  · exact ⟨0, fun t ht hα _ _ ↦ False.elim (hex ⟨t, ht, hα⟩)⟩

private lemma exists_center_drift_caseB_w1p {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {tMax R₁ θ_top ε δ β η D_out : ℝ} {v : ℝ → ℝ} {B_bad : Set ℝ}
    (htMax_pos : 0 < tMax) (hθ_pos : 0 < θ_top) (hθ_lt1 : θ_top < 1)
    (hε_pos : 0 < ε)
    (hεs_pos : 0 < 2 * ε * θ_top⁻¹) (hεs_le : 2 * ε * θ_top⁻¹ ≤ nestedBallDriftThresh n / 16)
    (hδ_pos : 0 < δ) (hβ_pos : 0 < β) (h4β_le : 4 * β ≤ nestedBallDriftThresh n)
    (hnb_small : nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1)
    (hRtop_le_R₁ : θ_top ^ (n : ℝ)⁻¹ * suppRadW1p0 Ω u ≤ R₁)
    (hR₁_lt_R₀ : R₁ < suppRadW1p0 Ω u)
    (hρ_on_Ioo : ∀ t ∈ Ioo 0 tMax,
      0 < distFunW1p0 Ω u t ∧ R₁ < symmRadW1p0 Ω u t ∧ symmRadW1p0 Ω u t < suppRadW1p0 Ω u)
    (hm_Bbad : MeasurableSet B_bad)
    (hBbad_sub : B_bad ⊆ Ioo R₁ (suppRadW1p0 Ω u))
    (h3bad_le : 3 * volume.real B_bad + 2 * ε * suppRadW1p0 Ω u ≤
      nestedBallDriftThresh n * (θ_top ^ (n : ℝ)⁻¹ * suppRadW1p0 Ω u))
    (hgood : ∀ r ∈ Ioo R₁ (suppRadW1p0 Ω u) \ B_bad,
      v r ∈ Ioo 0 tMax ∧ symmRadW1p0 Ω u (v r) = r ∧
        fraenkelAsymmetry volume (superlevelAbs Ω u (v r)) ≤ β ∧ ∀ y ∈ Ioo 0 r, v r < v y)
    (hCaseB : 2 * volume.real B_bad + 2 * ε * suppRadW1p0 Ω u < suppRadW1p0 Ω u - R₁)
    (hcaseB_alg : ∀ {ℓ cg ca dn dg da : ℝ},
      ℓ ≤ ε * suppRadW1p0 Ω u → cg ≤ 2 * ε⁻¹ → ca ≤ 2 * ε⁻¹ →
      dn ≤ 2 * (volume.real B_bad + 2 * ℓ) +
        nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * suppRadW1p0 Ω u →
      dg ≤ 6 * volume.real B_bad + cg *
        (nestedBallDriftConst n * (4 * β) ^ ((2 : ℝ) / ((n : ℝ) + 1)) * suppRadW1p0 Ω u) →
      da ≤ halfSpaceShellConst n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        θ_top⁻¹ *
        (Real.sqrt (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) / δ ^ 2 +
            halfSpaceShellConst n *
            (((2 * ε * θ_top⁻¹) ^ 2 + β ^ (2 * ((2 : ℝ) / ((n : ℝ) + 1))) + η) / δ ^ 2 +
              (fmpIsoperimetricConst n / 2) *
                (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) / (δ ^ 2 * η) +
                  polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) / (δ ^ 2 * β ^ 2)) +
              normalizedFlatGradientRatio hΩ u δ)) +
          (2 * ε * θ_top⁻¹ + β ^ ((2 : ℝ) / ((n : ℝ) + 1))) +
          2 * normalizedFlatGradientRatio hΩ u δ +
          (fmpIsoperimetricConst n / 2) *
            (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) / (δ ^ 2 * β ^ 2)) +
          ca * β) * suppRadW1p0 Ω u →
      dn + dg + da ≤ D_out) :
    ∃ c₀ : EuclideanSpace ℝ (Fin n), ∀ t ∈ Ioo 0 tMax,
      fraenkelAsymmetry volume (superlevelAbs Ω u t) ≤ β →
      ∀ x : EuclideanSpace ℝ (Fin n),
        volume.real (superlevelAbs Ω u t ∆ ball x (symmRadW1p0 Ω u t)) ≤
          2 * β * distFunW1p0 Ω u t →
        ‖x - c₀‖ ≤ D_out := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hR₀_pos : 0 < suppRadW1p0 Ω u := Real.rpow_pos_of_pos (div_pos hsupp hω_pos) _
  have hRtop_pos : 0 < θ_top ^ (n : ℝ)⁻¹ * suppRadW1p0 Ω u :=
    mul_pos (Real.rpow_pos_of_pos hθ_pos _) hR₀_pos
  obtain ⟨ℓ, K, hk, tAnchor, rAnchor, Adj, Gaps, hℓ_le, ht_anti, ht_mem, hr_eq, hr_ge,
    hα_le, hadj_step, hgap_sum, hnear, hcard_bound, hdisj, hunion, hr_strict⟩ :=
    abstract_caseB_grid hn1 v (symmRadW1p0 Ω u)
      (fun t ↦ fraenkelAsymmetry volume (superlevelAbs Ω u t))
      hR₀_pos hε_pos hθ_pos hθ_lt1 hRtop_le_R₁ hR₁_lt_R₀ hm_Bbad hBbad_sub hgood hCaseB
  have hy_ex : ∀ j : Fin K, ∃ y : EuclideanSpace ℝ (Fin n),
      volume.real (superlevelAbs Ω u (tAnchor j) ∆ ball y (rAnchor j)) ≤
        2 * β * distFunW1p0 Ω u (tAnchor j) := fun j ↦ by
    rw [← hr_eq j]
    exact exists_near_optimal_ball_at_level hn hΩ u hβ_pos
      (hρ_on_Ioo _ (ht_mem j)).1 (hα_le j)
  obtain ⟨yAnchor, hy_opt⟩ := Classical.axiomOfChoice hy_ex
  have hy_opt_t : ∀ j : Fin K,
      volume.real (superlevelAbs Ω u (tAnchor j) ∆
          ball (yAnchor j) (symmRadW1p0 Ω u (tAnchor j))) ≤
        2 * β * distFunW1p0 Ω u (tAnchor j) := fun j ↦ by rw [hr_eq j]; exact hy_opt j
  have hadj_sum := sum_adjacent_shell_drift_le hn hΩ u hsupp hE htMax_pos hθ_pos hθ_lt1
    hεs_pos hεs_le hδ_pos hβ_pos h4β_le hnb_small hη_pos hη_le1
    (fun t ht ↦ (hρ_on_Ioo t ht).1) hk ht_anti ht_mem hr_eq hr_ge hy_opt Adj hadj_step
  refine ⟨yAnchor ⟨0, hk⟩, fun t ht _ x hx ↦ ?_⟩
  have htot := abstract_caseB_telescope_and_bound hk
    (fun s z ↦ volume.real (superlevelAbs Ω u s ∆ ball z (symmRadW1p0 Ω u s)) ≤
      2 * β * distFunW1p0 Ω u s)
    hε_pos hR₀_pos measureReal_nonneg hℓ_le h3bad_le
    (fun ht₁ ht₂ hΔ hx₁ hx₂ ↦
      level_pair_drift_w1p hn hΩ u hRtop_pos hRtop_le_R₁ hβ_pos h4β_le hρ_on_Ioo
        ht₁ ht₂ hΔ hx₁ hx₂)
    ht_mem hr_eq hr_strict hy_opt_t hgap_sum hnear hdisj hunion ht
    ⟨(hρ_on_Ioo t ht).2.1, (hρ_on_Ioo t ht).2.2⟩ hx
  exact htot.trans (hcaseB_alg hℓ_le (hcard_bound Gaps) (hcard_bound Adj)
    le_rfl le_rfl hadj_sum)

private lemma exists_center_drift_bound_small_lambda {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {E_tilde : ℝ} (hEt_pos : 0 < E_tilde)
    (hEu_le : polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ≤ E_tilde)
    (hΛ_lt : normalizedFlatGradientRatio hΩ u (E_tilde ^ lsaExpR n) + E_tilde <
      lsaSmallThresh n) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let ωₙ := volume.real (ball (0 : E) 1)
    let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
    let Λ := normalizedFlatGradientRatio hΩ u (E_tilde ^ lsaExpR n) + E_tilde
    let θ_top := Λ ^ lsaExpA n
    let β := E_tilde ^ ((1 : ℝ) / 4)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    ∃ (c₀ : E) (tMax : ℝ),
      0 < tMax ∧
      tMax ≤ ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * θ_top⁻¹ *
        m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) ∧
      μu tMax ≤ θ_top * m₀ ∧
      (∀ t ∈ Ioo 0 tMax, 0 < μu t ∧ (μu t / ωₙ) ^ (n : ℝ)⁻¹ < R₀) ∧
      (∀ t ∈ Ioo 0 tMax,
        fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ≤ β →
        ∀ x : E, volume.real ({y ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) y|} ∆
            ball x ((μu t / ωₙ) ^ (n : ℝ)⁻¹)) ≤ 2 * β * μu t →
          ‖x - c₀‖ ≤ lsaDriftConst n * Λ ^ (lsaExpC n / 4) * R₀) := by
  intro E m₀ ωₙ R₀ Λ θ_top β Ωs uStar μu
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos (div_pos hsupp hω_pos) _
  let δ := E_tilde ^ lsaExpR n
  let c := lsaExpC n
  let ε := E_tilde ^ c
  let η := E_tilde ^ (7 * c / 4)
  let Mδ := normalizedFlatGradientRatio hΩ u δ
  let Eu := polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)
  have hMδ_nn : 0 ≤ Mδ := normalizedFlatGradientRatio_nonneg hΩ u δ
  have hEu_nn : 0 ≤ Eu := polyaSzegoDeficit_nonneg hΩ u (by norm_num) (by norm_num)
  have hEt_le : E_tilde ≤ Λ := le_add_of_nonneg_left hMδ_nn
  have hMδ_le : Mδ ≤ Λ := le_add_of_nonneg_right hEt_pos.le
  have hΛ_lt1 : Λ < 1 := hΛ_lt.trans_le ((lsaSmallThresh_bounds hn).2.trans (by norm_num))
  have hEt_lt1 : E_tilde < 1 := hEt_le.trans_lt hΛ_lt1
  obtain ⟨hθ_pos, hθ_lt1, hεs_pos, hεs_le, h4β_le, hnb_small, _⟩ :=
    lsa_small_regime_bounds hn hEt_pos hEt_le hΛ_lt
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hEt_pos _
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos hEt_pos _
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hEt_pos _
  have hc_pos : 0 < c := (lsaExpC_bounds hn).1
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hEt_pos _
  have hη_le1 : η ≤ 1 :=
    (Real.rpow_lt_one hEt_pos.le hEt_lt1
      (div_pos (mul_pos (by norm_num) hc_pos) (by norm_num))).le
  have hRtop_pos : 0 < θ_top ^ (n : ℝ)⁻¹ * R₀ :=
    mul_pos (Real.rpow_pos_of_pos hθ_pos _) hR₀_pos
  obtain ⟨tMax, R₁, v, B_bad, htMax_pos, htMax_le, hμ_tMax_le, hRtop_le_R₁, hR₁_lt_R₀,
    hρ_on_Ioo, _, hm_Bbad, hBbad_sub, hBbad_raw, hgood⟩ :=
    exists_radial_shell_truncation hn hΩ u hsupp hE hθ_pos hθ_lt1 hδ_pos hβ_pos
  obtain ⟨hvol_le, h3bad_le⟩ := lsa_bad_measure_and_gap_le hn hEt_pos hEt_le hΛ_lt
    hMδ_nn hMδ_le hEu_nn hEu_le hR₀_pos hBbad_raw
  obtain ⟨hcaseA_alg, hcaseB_alg⟩ := lsa_caseA_and_caseB_drift_le hn hEt_pos hEt_le hΛ_lt1
    hEu_nn hEu_le hMδ_nn hMδ_le hR₀_pos hvol_le
  have hρ_basic : ∀ t ∈ Ioo 0 tMax, 0 < μu t ∧ (μu t / ωₙ) ^ (n : ℝ)⁻¹ < R₀ :=
    fun t ht ↦ ⟨(hρ_on_Ioo t ht).1, (hρ_on_Ioo t ht).2.2⟩
  have hc₀_ex : ∃ c₀ : E, ∀ t ∈ Ioo 0 tMax,
      fraenkelAsymmetry volume (superlevelAbs Ω u t) ≤ β →
      ∀ x : E, volume.real (superlevelAbs Ω u t ∆ ball x (symmRadW1p0 Ω u t)) ≤
        2 * β * distFunW1p0 Ω u t →
      ‖x - c₀‖ ≤ lsaDriftConst n * Λ ^ (lsaExpC n / 4) * R₀ := by
    rcases le_or_gt (R₀ - R₁) (2 * volume.real B_bad + 2 * ε * R₀) with hCaseA | hCaseB
    · exact exists_center_drift_caseA_w1p hn hΩ u hRtop_pos hRtop_le_R₁ hβ_pos h4β_le
        measureReal_nonneg h3bad_le (hcaseA_alg hω_pos.le) hρ_on_Ioo hCaseA
    · exact exists_center_drift_caseB_w1p hn hΩ u hsupp hE htMax_pos hθ_pos hθ_lt1 hε_pos
        hεs_pos hεs_le hδ_pos hβ_pos h4β_le hnb_small hη_pos hη_le1 hRtop_le_R₁ hR₁_lt_R₀
        hρ_on_Ioo hm_Bbad hBbad_sub h3bad_le hgood hCaseB hcaseB_alg
  obtain ⟨c₀, hc₀⟩ := hc₀_ex
  exact ⟨c₀, tMax, htMax_pos, htMax_le, hμ_tMax_le, hρ_basic, hc₀⟩

/-! ### 4. Final `L¹` Layer-Cake Assembly and Sequential Limit at `E(u) = 0` -/

private lemma lsa_final_l1_algebra {n : ℕ} (hn : 2 ≤ n)
    {d1 m₀ Gs E_tilde Λ : ℝ}
    (hm₀ : 0 < m₀) (hGs : 0 < Gs) (hEt_pos : 0 < E_tilde) (hEt_le : E_tilde ≤ Λ)
    (hΛ_lt : Λ < lsaSmallThresh n)
    {I_low I_high I_sign μ_tMax tMax Eu : ℝ}
    (hd1 : d1 ≤ (I_low + I_high) + 2 * I_sign)
    (hEu_nn : 0 ≤ Eu) (hEu_le : Eu ≤ E_tilde)
    (hμ_nn : 0 ≤ μ_tMax) (hμ_le : μ_tMax ≤ Λ ^ lsaExpA n * m₀)
    (htMax_nn : 0 ≤ tMax)
    (htMax_le : tMax ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (-(n : ℝ)⁻¹) / (n : ℝ) *
        (Λ ^ lsaExpA n)⁻¹ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gs)
    (hhigh : I_high ≤
      2 * (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
        μ_tMax ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs)
    (hlow : I_low ≤
      (2 * E_tilde ^ ((1 : ℝ) / 4) * m₀ +
        2 * (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ((m₀ / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹) ^ (n - 1) *
          (lsaDriftConst n * Λ ^ (lsaExpC n / 4) *
            (m₀ / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (n : ℝ)⁻¹)) * tMax +
        (2 / E_tilde ^ ((1 : ℝ) / 4)) * asymmetryIntegralConst n *
          m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs * Real.sqrt Eu)
    (hsign : I_sign ≤
      signReductionConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs * Eu ^ ((1 : ℝ) / 8)) :
    d1 / (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs) ≤ lsaMainConst n * Λ ^ lsaExpS n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have ⟨hc_pos, hc_le⟩ := lsaExpC_bounds hn
  have hΛ_pos : 0 < Λ := hEt_pos.trans_le hEt_le
  have hΛ_lt1 : Λ < 1 := hΛ_lt.trans_le ((lsaSmallThresh_bounds hn).2.trans (by norm_num))
  let s := lsaExpS n
  have hs_eq : s = lsaExpC n / 16 := lsaExpS_eq n
  have ha_eq : lsaExpA n = 2 * s := lsaExpA_eq_two_mul_S n
  have hs_pos : 0 < s := by linarith
  let S_scale := m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs
  have hS_pos : 0 < S_scale := mul_pos (Real.rpow_pos_of_pos hm₀ _) hGs
  have hexp_pos : (0 : ℝ) < (n : ℝ)⁻¹ + (2 : ℝ)⁻¹ := add_pos (inv_pos.2 hn_pos) (by norm_num)
  have hb_high : I_high ≤ 2 * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * S_scale * Λ ^ s := by
    have hθ_pos : 0 < Λ ^ lsaExpA n := Real.rpow_pos_of_pos hΛ_pos _
    have hθ_lt1 : Λ ^ lsaExpA n < 1 :=
      Real.rpow_lt_one hΛ_pos.le hΛ_lt1 (by rw [ha_eq]; positivity)
    have h1 : μ_tMax ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) ≤ Λ ^ s * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) := by
      calc μ_tMax ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹)
          ≤ (Λ ^ lsaExpA n * m₀) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) :=
            Real.rpow_le_rpow hμ_nn hμ_le hexp_pos.le
        _ = (Λ ^ lsaExpA n) ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) :=
            Real.mul_rpow hθ_pos.le hm₀.le
        _ ≤ (Λ ^ lsaExpA n) ^ ((2 : ℝ)⁻¹) * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ_lt1.le
                (le_add_of_nonneg_left (inv_nonneg.2 hn_pos.le)))
              (Real.rpow_nonneg hm₀.le _)
        _ = Λ ^ s * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) := by
            rw [← Real.rpow_mul hΛ_pos.le, ha_eq]; congr 2; ring
    exact hhigh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) hGs.le).trans_eq (by dsimp [S_scale]; ring))
  have hb_low : I_low ≤ ((2 + 2 * (n : ℝ) * lsaDriftConst n) * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) +
      2 * asymmetryIntegralConst n) * S_scale * Λ ^ s := by
    let R₀ := (m₀ / ωₙ) ^ (n : ℝ)⁻¹
    have hR0_m0 : ωₙ * R₀ ^ (n - 1) * R₀ = m₀ := by
      have h1 : R₀ ^ (n - 1) * R₀ = R₀ ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn1]
      rw [mul_assoc, h1, mul_comm, rpow_inv_nat_pow_mul hn1 hm₀ hω_pos]
    have hβ_c4 : E_tilde ^ ((1 : ℝ) / 4) ≤ Λ ^ (lsaExpC n / 4) :=
      rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 (by positivity) (by linarith)
    have hdr_nn : 0 ≤ lsaDriftConst n := by
      have := fmpIsoperimetricConst_pos hn; have := nestedBallDriftConst_pos n
      have := halfSpaceShellConst_pos hn
      dsimp only [lsaDriftConst, lsaBadConst]; positivity
    have hbracket : 2 * E_tilde ^ ((1 : ℝ) / 4) * m₀ +
        2 * (n : ℝ) * ωₙ * R₀ ^ (n - 1) * (lsaDriftConst n * Λ ^ (lsaExpC n / 4) * R₀) ≤
        (2 + 2 * (n : ℝ) * lsaDriftConst n) * Λ ^ (lsaExpC n / 4) * m₀ := by
      have hrew : 2 * (n : ℝ) * ωₙ * R₀ ^ (n - 1) *
          (lsaDriftConst n * Λ ^ (lsaExpC n / 4) * R₀) =
          2 * (n : ℝ) * lsaDriftConst n * Λ ^ (lsaExpC n / 4) * (ωₙ * R₀ ^ (n - 1) * R₀) := by
        ring
      rw [hrew, hR0_m0]
      linarith [mul_le_mul_of_nonneg_right hβ_c4 hm₀.le]
    have hm_prod : m₀ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) = m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) := by
      conv_lhs => lhs; rw [← Real.rpow_one m₀]
      rw [← Real.rpow_add hm₀]; congr 1; ring
    have hΛ_prod : Λ ^ (lsaExpC n / 4) * (Λ ^ lsaExpA n)⁻¹ ≤ Λ ^ s := by
      rw [← Real.rpow_neg hΛ_pos.le, ← Real.rpow_add hΛ_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hΛ_pos hΛ_lt1.le
        (by rw [ha_eq, hs_eq]; linarith)
    have hpart1 : (2 * E_tilde ^ ((1 : ℝ) / 4) * m₀ +
        2 * (n : ℝ) * ωₙ * R₀ ^ (n - 1) * (lsaDriftConst n * Λ ^ (lsaExpC n / 4) * R₀)) * tMax ≤
        (2 + 2 * (n : ℝ) * lsaDriftConst n) * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * S_scale * Λ ^ s := by
      have hp := mul_le_mul hbracket htMax_le htMax_nn (by positivity)
      refine hp.trans ?_
      have hrew : (2 + 2 * (n : ℝ) * lsaDriftConst n) * Λ ^ (lsaExpC n / 4) * m₀ *
          (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ) * (Λ ^ lsaExpA n)⁻¹ *
            m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gs) =
          (2 + 2 * (n : ℝ) * lsaDriftConst n) * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) *
            (m₀ * m₀ ^ ((n : ℝ)⁻¹ - (2 : ℝ)⁻¹) * Gs) *
            (Λ ^ (lsaExpC n / 4) * (Λ ^ lsaExpA n)⁻¹) := by ring
      rw [hrew, hm_prod]
      exact mul_le_mul_of_nonneg_left hΛ_prod (by positivity)
    have hpart2 : (2 / E_tilde ^ ((1 : ℝ) / 4)) * asymmetryIntegralConst n *
        m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs * Real.sqrt Eu ≤
        2 * asymmetryIntegralConst n * S_scale * Λ ^ s := by
      have hasym_nn := (asymmetryIntegralConst_pos hn).le
      have hsq_le : (2 / E_tilde ^ ((1 : ℝ) / 4)) * Real.sqrt Eu ≤ 2 * Λ ^ s := by
        calc (2 / E_tilde ^ ((1 : ℝ) / 4)) * Real.sqrt Eu
            ≤ (2 / E_tilde ^ ((1 : ℝ) / 4)) * E_tilde ^ ((1 : ℝ) / 2) := by
              rw [← Real.sqrt_eq_rpow]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEu_le) (by positivity)
          _ = 2 * (E_tilde ^ ((1 : ℝ) / 2) / E_tilde ^ ((1 : ℝ) / 4)) := by ring
          _ = 2 * E_tilde ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_sub hEt_pos]; norm_num
          _ ≤ 2 * Λ ^ s := mul_le_mul_of_nonneg_left
              (rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 hs_pos.le
                (by rw [hs_eq]; linarith)) zero_le_two
      calc (2 / E_tilde ^ ((1 : ℝ) / 4)) * asymmetryIntegralConst n *
            m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs * Real.sqrt Eu
          = asymmetryIntegralConst n * S_scale *
              ((2 / E_tilde ^ ((1 : ℝ) / 4)) * Real.sqrt Eu) := by dsimp [S_scale]; ring
        _ ≤ asymmetryIntegralConst n * S_scale * (2 * Λ ^ s) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 2 * asymmetryIntegralConst n * S_scale * Λ ^ s := by ring
    exact hlow.trans ((add_le_add hpart1 hpart2).trans_eq (by ring))
  have hb_sign : 2 * I_sign ≤ 2 * signReductionConst n * S_scale * Λ ^ s := by
    have hsr_nn := (signReductionConst_pos hn).le
    have hEu_s : Eu ^ ((1 : ℝ) / 8) ≤ Λ ^ s :=
      (Real.rpow_le_rpow hEu_nn hEu_le (by norm_num)).trans
        (rpow_le_rpow_of_le_of_lt_one hEt_pos hEt_le hΛ_lt1 hs_pos.le
          (by rw [hs_eq]; linarith))
    calc 2 * I_sign
        ≤ 2 * (signReductionConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs * Eu ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left hsign zero_le_two
      _ = 2 * signReductionConst n * S_scale * Eu ^ ((1 : ℝ) / 8) := by dsimp [S_scale]; ring
      _ ≤ 2 * signReductionConst n * S_scale * Λ ^ s :=
          mul_le_mul_of_nonneg_left hEu_s (by positivity)
  have htot : d1 ≤ ((4 + 2 * (n : ℝ) * lsaDriftConst n) * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) +
      2 * asymmetryIntegralConst n + 2 * signReductionConst n) * S_scale * Λ ^ s := by
    linarith [hd1, hb_high, hb_low, hb_sign]
  have hmax_l : (4 + 2 * (n : ℝ) * lsaDriftConst n) * (ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) +
      2 * asymmetryIntegralConst n + 2 * signReductionConst n ≤ lsaMainConst n :=
    le_max_left _ _
  rw [div_le_iff₀ hS_pos]
  exact htot.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmax_l hS_pos.le)
    (Real.rpow_nonneg hΛ_pos.le s)).trans_eq (by dsimp only [s, S_scale]; ring))

private lemma normalized_l1_le_of_deficit_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2)
    {E_tilde : ℝ} (hEt_pos : 0 < E_tilde)
    (hEu_le : polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ≤ E_tilde) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    schwarzL1Distance hΩ u /
      (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
        Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2)) ≤
      lsaMainConst n *
        (normalizedFlatGradientRatio hΩ u (E_tilde ^ lsaExpR n) + E_tilde) ^ lsaExpS n := by
  intro E m₀ Ωs uStar
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ωₙ := volume.real (ball (0 : E) 1)
  let Gs := Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2)
  have hGs_pos : 0 < Gs := Real.sqrt_pos.2 hE
  let Λ := normalizedFlatGradientRatio hΩ u (E_tilde ^ lsaExpR n) + E_tilde
  have hEt_le : E_tilde ≤ Λ :=
    le_add_of_nonneg_left (normalizedFlatGradientRatio_nonneg hΩ u _)
  have hΛ_pos : 0 < Λ := hEt_pos.trans_le hEt_le
  rcases le_or_gt (lsaSmallThresh n) Λ with hlarge | hsmall
  · have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
      (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
    have hglob := schwarzL1Distance_le_mul hn hΩ u
    dsimp only [m₀, ωₙ, Ωs] at hglob
    have hS_pos : 0 < m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs :=
      mul_pos (Real.rpow_pos_of_pos hsupp _) hGs_pos
    rw [div_le_iff₀ hS_pos]
    have hs_pos : 0 < lsaExpS n := by dsimp only [lsaExpS]; positivity
    have hth_pos := (lsaSmallThresh_bounds hn).1
    have h1_le : 1 ≤ (lsaSmallThresh n) ^ (-lsaExpS n) * Λ ^ lsaExpS n := by
      calc (1 : ℝ)
          = (lsaSmallThresh n) ^ (-lsaExpS n) * (lsaSmallThresh n) ^ lsaExpS n := by
            rw [← Real.rpow_add hth_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ (lsaSmallThresh n) ^ (-lsaExpS n) * Λ ^ lsaExpS n :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hth_pos.le hlarge hs_pos.le)
              (Real.rpow_nonneg hth_pos.le _)
    have hmax_r : (2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * (lsaSmallThresh n) ^ (-lsaExpS n) ≤
        lsaMainConst n := le_max_right _ _
    calc schwarzL1Distance hΩ u
        ≤ (2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs) * 1 := by
          linarith only [hglob]
      _ ≤ (2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs) *
            ((lsaSmallThresh n) ^ (-lsaExpS n) * Λ ^ lsaExpS n) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = ((2 * ωₙ ^ (-(n : ℝ)⁻¹) / (n : ℝ)) * (lsaSmallThresh n) ^ (-lsaExpS n)) *
            Λ ^ lsaExpS n * (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs) := by ring
      _ ≤ lsaMainConst n * Λ ^ lsaExpS n * (m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * Gs) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmax_r (Real.rpow_nonneg hΛ_pos.le _)) hS_pos.le
  · obtain ⟨c₀, tMax, htMax_pos, htMax_le, hμ_tMax_le, hρ_on_Ioo, hdrift⟩ :=
      exists_center_drift_bound_small_lambda hn hΩ u hsupp hE hEt_pos hEu_le hsmall
    have hsr := schwarzL1Distance_le_integral_abs_add_two_min hΩ u c₀
    obtain ⟨hsd_int, hlay_eq⟩ := integral_abs_indicator_sub_schwarzSymmetrization_eq hn hΩ u c₀
    have hunion_Ioi : Ioo (0 : ℝ) tMax ∪ Ici tMax = Ioi 0 := by
      ext t; simp only [mem_union, mem_Ioo, mem_Ici, mem_Ioi]
      exact ⟨fun h ↦ h.elim (·.1) (htMax_pos.trans_le ·),
        fun h ↦ (lt_or_ge t tMax).imp (⟨h, ·⟩) id⟩
    have hdisj_Ioi : Disjoint (Ioo (0 : ℝ) tMax) (Ici tMax) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    have hsplit_int : ∫ t in Ioi (0 : ℝ), volume.real
        ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
          ball c₀ ((distributionFun (volume.restrict (Ω : Set E))
            (W1p.value (u : W1p volume Ω 2)) t / ωₙ) ^ (n : ℝ)⁻¹)) =
        (∫ t in Ioo 0 tMax, volume.real
          ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
            ball c₀ ((distributionFun (volume.restrict (Ω : Set E))
              (W1p.value (u : W1p volume Ω 2)) t / ωₙ) ^ (n : ℝ)⁻¹))) +
        ∫ t in Ici tMax, volume.real
          ({x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ∆
            ball c₀ ((distributionFun (volume.restrict (Ω : Set E))
              (W1p.value (u : W1p volume Ω 2)) t / ωₙ) ^ (n : ℝ)⁻¹)) := by
      rw [← hunion_Ioi]
      exact setIntegral_union hdisj_Ioi measurableSet_Ici
        (hsd_int.mono_set (Ioo_subset_Ioi_self : Ioo 0 tMax ⊆ Ioi 0))
        (hsd_int.mono_set (show Ici tMax ⊆ Ioi 0 from fun _ ht ↦ htMax_pos.trans_le ht))
    have hhigh := setIntegral_symmDiff_Ici_le hn hΩ u c₀ htMax_pos
    have hD_nn : 0 ≤ lsaDriftConst n * Λ ^ (lsaExpC n / 4) * ((m₀ / ωₙ) ^ (n : ℝ)⁻¹) := by
      have := fmpIsoperimetricConst_pos hn; have := nestedBallDriftConst_pos n
      have := halfSpaceShellConst_pos hn
      dsimp only [lsaDriftConst, lsaBadConst]; positivity
    have hlow := setIntegral_symmDiff_Ioo_le_of_center_drift hn hΩ u hsupp hE c₀
      htMax_pos (Real.rpow_pos_of_pos hEt_pos _) hD_nn hρ_on_Ioo hdrift
    have hEu_le1 : polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) ≤ 1 :=
      hEu_le.trans (hEt_le.trans (hsmall.le.trans
        ((lsaSmallThresh_bounds hn).2.trans (by norm_num))))
    have hsign := min_setIntegral_posPart_negPart_le hn hΩ u hsupp hE hEu_le1
    exact lsa_final_l1_algebra hn hsupp hGs_pos hEt_pos hEt_le hsmall
      (hsr.trans_eq (by rw [hlay_eq, hsplit_int]))
      (polyaSzegoDeficit_nonneg hΩ u (by norm_num) (by norm_num)) hEu_le
      (distributionFun_nonneg (volume.restrict (Ω : Set E))
        (W1p.value (u : W1p volume Ω 2)) tMax)
      hμ_tMax_le htMax_pos.le htMax_le hhigh hlow hsign

/-- **Scale-invariant quantitative Pólya–Szegő inequality** (A. Cianchi, L. Esposito, N. Fusco,
and C. Trombetti, *J. Reine Angew. Math.* **614** (2008), Theorem 1.1, `\label{thm:lsa-main}`):
for every integer `n ≥ 2`, `NormalizedQuantitativePolyaSzegoStatement n` holds. -/
theorem normalizedQuantitativePolyaSzego_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    NormalizedQuantitativePolyaSzegoStatement n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hr_pos : 0 < lsaExpR n := by dsimp only [lsaExpR]; positivity
  have hs_pos : 0 < lsaExpS n := by dsimp only [lsaExpS]; positivity
  have hC_pos : 0 < lsaMainConst n := by
    unfold lsaMainConst
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hth_pos := (lsaSmallThresh_bounds hn).1
    exact mul_pos (div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hω_pos _)) hn_pos)
      (Real.rpow_pos_of_pos hth_pos _)
  rw [normalizedQuantitativePolyaSzegoStatement_def]
  refine ⟨by omega, lsaExpR n, lsaExpS n, lsaMainConst n, hr_pos, hs_pos, hC_pos,
    fun Ω hΩ u hsupp hE ↦ ?_⟩
  rcases eq_or_lt_of_le (polyaSzegoDeficit_nonneg hΩ u (by norm_num) (by norm_num)) with
    hEu0 | hEu_pos
  · rw [← hEu0, Real.zero_rpow hr_pos.ne', add_zero]
    let E_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hEs_pos : ∀ k : ℕ, 0 < E_seq k := fun _ ↦ by dsimp only [E_seq]; positivity
    have hEs_anti : Antitone E_seq := fun i j hij ↦ by
      dsimp only [E_seq]
      exact one_div_le_one_div_of_le (by positivity)
        (add_le_add (Nat.cast_le.2 hij) le_rfl)
    have hEs_lim : Tendsto E_seq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let δSeq : ℕ → ℝ := fun k ↦ (E_seq k) ^ lsaExpR n
    have hδ_anti : Antitone δSeq := fun _ _ hij ↦
      Real.rpow_le_rpow (hEs_pos _).le (hEs_anti hij) hr_pos.le
    have hδ_nn : ∀ k : ℕ, 0 ≤ δSeq k := fun k ↦ Real.rpow_nonneg (hEs_pos k).le _
    have hδ_lim : Tendsto δSeq atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hr_pos.ne'] using
        ((Real.continuous_rpow_const hr_pos.le).tendsto 0).comp hEs_lim
    have hM_lim := tendsto_normalizedFlatGradientRatio_atTop_zero hΩ u hδ_anti hδ_nn hδ_lim
    have hsum_lim : Tendsto (fun k : ℕ ↦ normalizedFlatGradientRatio hΩ u (δSeq k) + E_seq k)
        atTop (𝓝 (normalizedFlatGradientRatio hΩ u 0)) := by
      simpa only [add_zero] using hM_lim.add hEs_lim
    have hrhs_lim : Tendsto
        (fun k : ℕ ↦ lsaMainConst n *
          (normalizedFlatGradientRatio hΩ u (δSeq k) + E_seq k) ^ lsaExpS n)
        atTop (𝓝 (lsaMainConst n * (normalizedFlatGradientRatio hΩ u 0) ^ lsaExpS n)) :=
      (((Real.continuous_rpow_const hs_pos.le).tendsto _).comp hsum_lim).const_mul _
    exact ge_of_tendsto hrhs_lim (.of_forall fun k ↦
      normalized_l1_le_of_deficit_le hn hΩ u hsupp hE (hEs_pos k)
        (hEu0.symm ▸ (hEs_pos k).le))
  · exact normalized_l1_le_of_deficit_le hn hΩ u hsupp hE hEu_pos le_rfl

end PaperLib.Analysis.Sobolev

end
