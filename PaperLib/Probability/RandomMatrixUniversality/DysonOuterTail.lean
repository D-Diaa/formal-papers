/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DeformedGueSchur

import PaperLib.Probability.RandomMatrixUniversality.DeformedGueBootstrap
import PaperLib.Probability.RandomMatrixUniversality.DysonPerturbation
import PaperLib.Probability.RandomMatrixUniversality.LevelRepulsion

/-!
# Resolvent Entry Bounds and Outer-Tail Comparison for Deformed GUE

This module establishes single-point Schur diagonal resolvent upper bounds and local-Lipschitz
outer-tail comparison estimates for short-time matrix Ornstein--Uhlenbeck (deformed GUE)
interpolations `M_u(d, g) = √(1 - u) diag(d) + √u G_N(g)` (`u ∈ [0, 1]`), proved unconditionally
under standard Lean axioms.

## Main results

* `PaperLib.Probability.RandomMatrixUniversality.deformed_entry_im_le_of_ld`: single-point Schur
  upper bound on the diagonal resolvent imaginary part
  `((M - z • 1)⁻¹ b b).im ≤ (1 + 2 * θ) * ((√(1 - u) d b - z)⁻¹).im` on `deformedLDEvent`.
* `PaperLib.Probability.RandomMatrixUniversality.abs_eigAsc_sub_le_of_outer_tail`: pointwise
  first-order eigenvalue perturbation bound for outer-tail diagonal perturbations separated from
  the local classical location.
* `PaperLib.Probability.RandomMatrixUniversality.bulkGapTuple_lipschitz_of_diagPerturb`: global
  Weyl--Lipschitz bound for bulk gap observables under diagonal perturbations.
* `PaperLib.Probability.RandomMatrixUniversality.outer_tail_comparison`: local-Lipschitz
  interpolation showing that modifying outer-tail eigenvalues outside
  `[κ'/4 · N, (1 - κ'/4) · N]` with normalized `ℓ¹` discrepancy `O(N ^ (-ε_w))` perturbs
  short-time bulk gap expectations (`0 < u ≤ N ^ (-1 + ε_u)`) by
  `O(N ^ (-min (ε_w - 2 * ε_a) (D_tail - 1)))`, assuming a deformed-GUE local law and coarse
  bulk rigidity bound.

## References

* L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes
  in Mathematics **28**, American Mathematical Society, 2017, doi:10.1090/cln/028.
* B. Landon and H.-T. Yau, "Convergence of Local Statistics of Dyson Brownian Motion", *Comm.
  Math. Phys.* **355** (2017), 949–1000, doi:10.1007/s00220-017-2955-1.
* B. Landon, P. Sosoe, and H.-T. Yau, "Fixed energy universality of Dyson Brownian motion",
  *Adv. Math.* **346** (2019), 1137–1332, doi:10.1016/j.aim.2019.02.010.
-/

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

public section

noncomputable section

namespace PaperLib.Probability.RandomMatrixUniversality

/-! ### Section 1: Single-point Schur diagonal resolvent imaginary part bound -/

section DeformedEntryBound

private lemma exists_nat_rpow_le_ot {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

private lemma sqrt_one_sub_le_one {u : ℝ} (hu0 : 0 ≤ u) : Real.sqrt (1 - u) ≤ 1 := by
  calc Real.sqrt (1 - u) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith only [hu0])
    _ = 1 := Real.sqrt_one

/-- **Single-point diagonal resolvent imaginary part bound**: on `deformedLDEvent` with bounded
averaged Stieltjes transform `‖m_M(z)‖ ≤ C_m`, every diagonal resolvent entry satisfies
`((M - z • 1)⁻¹ b b).im ≤ (1 + 2 * θ) * ((√(1 - u) d b - z)⁻¹).im`. -/
public theorem deformed_entry_im_le_of_ld {N : ℕ} (hN : 1 ≤ N) {d : Fin N → ℝ} {u : ℝ}
    (hu0 : 0 ≤ u) {z : ℂ} (hz_pos : 0 < z.im) (hNz_ge1 : 1 ≤ (N : ℝ) * z.im)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS_eq : ∀ i a : Fin N, i ≠ a → S i a = (N : ℝ)⁻¹)
    {ε₁ C_m θ : ℝ} (hθ0 : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4)
    (hfactor : (N : ℝ) ^ ε₁ * Real.sqrt (C_m + 1) ≤ Real.sqrt ((N : ℝ) * z.im))
    (hsmall : (C_m + 3) * u + Real.sqrt u * ((N : ℝ) ^ ε₁ / Real.sqrt N) ≤ θ * z.im)
    {x : BUpIdx N → ℂ} (hLD : x ∈ deformedLDEvent d u z ε₁ S)
    (hm_bd : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (deformedMat d u x - z • 1)⁻¹ i i‖ ≤ C_m)
    (b : Fin N) :
    ((deformedMat d u x - z • 1)⁻¹ b b).im ≤
      (1 + 2 * θ) * ((((Real.sqrt (1 - u) * d b : ℝ) : ℂ) - z)⁻¹).im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set M := deformedMat d u x
  have hM : M.IsHermitian := isHermitian_deformedMat d u x
  set G := hermMatrixOfUpper x
  set d_u : Fin N → ℝ := fun a ↦ Real.sqrt (1 - u) * d a
  set mM : ℂ := ((N : ℂ)⁻¹) * ∑ a : Fin N, (M - z • 1)⁻¹ a a
  have hCm_nn : 0 ≤ C_m := (norm_nonneg mM).trans hm_bd
  have hR0_all (a : Fin N) : bMinRes M ∅ z a a = (M - z • 1)⁻¹ a a := by rw [bMinRes_empty]
  have hschur := inv_minorRes_self_eq hM ∅ hz_pos (Finset.notMem_empty b)
  rw [hR0_all b] at hschur
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ k ∉ insert b (∅ : Finset (Fin N))) =
      Finset.univ.erase b := by ext k; simp
  have hins : insert b (∅ : Finset (Fin N)) = {b} := rfl
  rw [hfilt, hins] at hschur
  have hM_bb : M b b = (d_u b : ℂ) + ((Real.sqrt u : ℝ) : ℂ) * G b b := by
    simp [M, d_u, G, deformedMat_def, diagReal_apply]
  have hM_off {p q : Fin N} (hpq : p ≠ q) : M p q = ((Real.sqrt u : ℝ) : ℂ) * G p q := by
    simp [M, G, deformedMat_def, diagReal_apply, hpq]
  have hprod_off {p q : Fin N} (hp : p ∈ Finset.univ.erase b) (hq : q ∈ Finset.univ.erase b) :
      M b p * bMinRes M {b} z p q * M q b =
        (u : ℂ) * (G b p * bMinRes M {b} z p q * G q b) := by
    rw [hM_off (Finset.ne_of_mem_erase hp).symm, hM_off (Finset.ne_of_mem_erase hq)]
    have hsq : ((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) = (u : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu0]
    calc ((Real.sqrt u : ℝ) : ℂ) * G b p * bMinRes M {b} z p q *
            (((Real.sqrt u : ℝ) : ℂ) * G q b)
        = (((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ)) *
            (G b p * bMinRes M {b} z p q * G q b) := by ring
      _ = (u : ℂ) * (G b p * bMinRes M {b} z p q * G q b) := by rw [hsq]
  have hsplit_sum :
      ∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
        M b p * bMinRes M {b} z p q * M q b =
      (u : ℂ) * (∑ p ∈ Finset.univ.erase b,
          ((‖G b p‖ ^ 2 : ℝ) : ℂ) * bMinRes M {b} z p p +
        ∑ p ∈ Finset.univ.erase b, ∑ q ∈ (Finset.univ.erase b).erase p,
          G b p * bMinRes M {b} z p q * G q b) := by
    have h1 : ∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
          M b p * bMinRes M {b} z p q * M q b =
        (u : ℂ) * ∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
          G b p * bMinRes M {b} z p q * G q b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q hq ↦ hprod_off hp hq
    rw [h1]; congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.add_sum_erase _ _ hp]; congr 1
    have hstar : G p b = (starRingEnd ℂ) (G b p) :=
      ((isHermitian_hermMatrixOfUpper x).apply p b).symm
    rw [hstar]
    calc G b p * bMinRes M {b} z p p * (starRingEnd ℂ) (G b p)
        = (G b p * (starRingEnd ℂ) (G b p)) * bMinRes M {b} z p p := by ring
      _ = ((‖G b p‖ ^ 2 : ℝ) : ℂ) * bMinRes M {b} z p p := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hdiag_split :
      ∑ p ∈ Finset.univ.erase b, ((‖G b p‖ ^ 2 : ℝ) : ℂ) * bMinRes M {b} z p p =
      ((N : ℂ)⁻¹) * (∑ p : Fin N, bMinRes M {b} z p p) +
      ∑ p ∈ Finset.univ.erase b, ((‖G b p‖ ^ 2 - S b p : ℝ) : ℂ) * bMinRes M {b} z p p := by
    have htr : ∑ p : Fin N, bMinRes M {b} z p p =
        ∑ p ∈ Finset.univ.erase b, bMinRes M {b} z p p := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
        minorRes_apply_of_mem_left M {b} z (Finset.mem_singleton_self b), zero_add]
    rw [htr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hS_eq b p (Finset.ne_of_mem_erase hp).symm, Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_natCast]; ring
  set T1 : ℂ := -(u : ℂ) * mM
  set T2 : ℂ := (u : ℂ) * (mM - ((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p)
  set T3 : ℂ := ((Real.sqrt u : ℝ) : ℂ) * G b b
  set T4 : ℂ := -(u : ℂ) * ∑ p ∈ Finset.univ.erase b,
      ((‖G b p‖ ^ 2 - S b p : ℝ) : ℂ) * bMinRes M {b} z p p
  set T5 : ℂ := -(u : ℂ) * ∑ p ∈ Finset.univ.erase b, ∑ q ∈ (Finset.univ.erase b).erase p,
      G b p * bMinRes M {b} z p q * G q b
  set Δ : ℂ := T1 + T2 + T3 + T4 + T5
  have hinv_eq : ((M - z • 1)⁻¹ b b)⁻¹ = (d_u b : ℂ) - z + Δ := by
    rw [hschur, hM_bb, hsplit_sum, hdiag_split]; dsimp only [Δ, T1, T2, T3, T4, T5]; ring
  have hT1 : ‖T1‖ ≤ C_m * u := by
    dsimp only [T1]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left hm_bd hu0).trans_eq (mul_comm u C_m)
  have htr_diff : ‖mM - ((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p‖ ≤
      ((N : ℝ) * z.im)⁻¹ := by
    have hm_eq : ((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M ∅ z p p = mM := by
      dsimp only [mM]; congr 1; exact Finset.sum_congr rfl fun p _ ↦ hR0_all p
    have hmul : ‖mM - ((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p‖ =
        (N : ℝ)⁻¹ * ‖∑ p : Fin N, bMinRes M ∅ z p p - ∑ p : Fin N, bMinRes M {b} z p p‖ := by
      rw [← hm_eq, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
    rw [hmul, mul_inv]
    have h1' : ‖∑ p : Fin N, bMinRes M ∅ z p p - ∑ p : Fin N, bMinRes M {b} z p p‖ ≤ z.im⁻¹ := by
      have := norm_minorRes_trace_sub_insert_le hM ∅ hz_pos (Finset.notMem_empty b)
      simpa only [hins, ← Finset.sum_sub_distrib] using this
    exact mul_le_mul_of_nonneg_left h1' (by positivity)
  obtain ⟨hLD_diag, hLD_lin, hLD_off⟩ := hLD b
  have hT2 : ‖T2‖ ≤ u := by
    dsimp only [T2]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left
      (htr_diff.trans (inv_le_one_of_one_le₀ hNz_ge1)) hu0).trans_eq (mul_one u)
  have hT3 : ‖T3‖ ≤ Real.sqrt u * ((N : ℝ) ^ ε₁ / Real.sqrt N) := by
    dsimp only [T3]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hLD_diag (Real.sqrt_nonneg _)
  have hfrob_le :
      (N : ℝ)⁻¹ * Real.sqrt (∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
        ‖bMinRes M {b} z p q‖ ^ 2) ≤ Real.sqrt (C_m + 1) / Real.sqrt ((N : ℝ) * z.im) := by
    have hsq_id : ∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
          ‖bMinRes M {b} z p q‖ ^ 2 ≤ z.im⁻¹ * ∑ p : Fin N, (bMinRes M {b} z p p).im := by
      have h1 : ∀ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
          ‖bMinRes M {b} z p q‖ ^ 2 ≤ (bMinRes M {b} z p p).im / z.im := fun p _ ↦ by
        have hs := sum_norm_minorRes_sq hM {b} hz_pos p
        have hsub : ∑ q ∈ Finset.univ.erase b, ‖bMinRes M {b} z p q‖ ^ 2 ≤
            ∑ q : Fin N, ‖bMinRes M {b} z p q‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        linarith only [hs, hsub]
      calc ∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b, ‖bMinRes M {b} z p q‖ ^ 2
          ≤ ∑ p ∈ Finset.univ.erase b, ((bMinRes M {b} z p p).im / z.im) := Finset.sum_le_sum h1
        _ = z.im⁻¹ * ∑ p ∈ Finset.univ.erase b, (bMinRes M {b} z p p).im := by
            simp_rw [div_eq_inv_mul, ← Finset.mul_sum]
        _ = z.im⁻¹ * ∑ p : Fin N, (bMinRes M {b} z p p).im := by
            congr 1
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
              minorRes_apply_of_mem_left M {b} z (Finset.mem_singleton_self b),
              Complex.zero_im, zero_add]
    have him_avg_le : (N : ℝ)⁻¹ * ∑ p : Fin N, (bMinRes M {b} z p p).im ≤ C_m + 1 := by
      have heq : (N : ℝ)⁻¹ * ∑ p : Fin N, (bMinRes M {b} z p p).im =
          (((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p).im := by
        rw [Complex.mul_im, Complex.im_sum]
        have hre : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
        have him0 : ((N : ℂ)⁻¹).im = 0 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
        rw [hre, him0, zero_mul, add_zero]
      rw [heq]
      have htri : ‖((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p‖ ≤ C_m + 1 := by
        have h1 : ‖((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p‖ ≤
            ‖mM‖ + ‖mM - ((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p‖ := by
          have hsub : ((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p =
              mM - (mM - ((N : ℂ)⁻¹) * ∑ p : Fin N, bMinRes M {b} z p p) := by ring
          conv_lhs => rw [hsub]
          exact norm_sub_le _ _
        linarith only [h1, hm_bd, htr_diff, inv_le_one_of_one_le₀ hNz_ge1]
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans htri
    have htot_sq : ∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
          ‖bMinRes M {b} z p q‖ ^ 2 ≤ (N : ℝ) * (C_m + 1) / z.im := by
      have hsum_le : ∑ p : Fin N, (bMinRes M {b} z p p).im ≤ (N : ℝ) * (C_m + 1) := by
        have := mul_le_mul_of_nonneg_left him_avg_le hN_pos.le
        rwa [mul_inv_cancel_left₀ hN_pos.ne'] at this
      calc _ ≤ z.im⁻¹ * ∑ p : Fin N, (bMinRes M {b} z p p).im := hsq_id
        _ ≤ z.im⁻¹ * ((N : ℝ) * (C_m + 1)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (N : ℝ) * (C_m + 1) / z.im := by ring
    calc (N : ℝ)⁻¹ * Real.sqrt (∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
            ‖bMinRes M {b} z p q‖ ^ 2)
        ≤ (N : ℝ)⁻¹ * Real.sqrt ((N : ℝ) * (C_m + 1) / z.im) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot_sq) (by positivity)
      _ = Real.sqrt (C_m + 1) / Real.sqrt ((N : ℝ) * z.im) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul hN_pos.le, Real.sqrt_mul hN_pos.le]
          have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
          have hsqz_ne : Real.sqrt z.im ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
          field_simp [hN_pos.ne', hsqN_ne, hsqz_ne]
          rw [Real.sq_sqrt hN_pos.le]
  have hfactor_le1 :
      (N : ℝ) ^ ε₁ * (Real.sqrt (C_m + 1) / Real.sqrt ((N : ℝ) * z.im)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one (Real.sqrt_pos.mpr (by positivity))]; exact hfactor
  have hT4 : ‖T4‖ ≤ u := by
    dsimp only [T4]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    have hsum_le : ∑ p ∈ Finset.univ.erase b, ‖bMinRes M {b} z p p‖ ^ 2 ≤
        ∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b, ‖bMinRes M {b} z p q‖ ^ 2 :=
      Finset.sum_le_sum fun p hp ↦
        Finset.single_le_sum (f := fun q ↦ ‖bMinRes M {b} z p q‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hp
    have h2 : (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ p ∈ Finset.univ.erase b, ‖bMinRes M {b} z p p‖ ^ 2) ≤ 1 := by
      calc _ ≤ (N : ℝ) ^ ε₁ * ((N : ℝ)⁻¹ *
              Real.sqrt (∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
                ‖bMinRes M {b} z p q‖ ^ 2)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity))
              (by positivity)
        _ ≤ (N : ℝ) ^ ε₁ * (Real.sqrt (C_m + 1) / Real.sqrt ((N : ℝ) * z.im)) :=
            mul_le_mul_of_nonneg_left hfrob_le (by positivity)
        _ ≤ 1 := hfactor_le1
    exact (mul_le_mul_of_nonneg_left (hLD_lin.trans h2) hu0).trans_eq (mul_one u)
  have hT5 : ‖T5‖ ≤ u := by
    dsimp only [T5]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    have hsum_le : ∑ p ∈ Finset.univ.erase b, ∑ q ∈ (Finset.univ.erase b).erase p,
          ‖bMinRes M {b} z p q‖ ^ 2 ≤
        ∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b, ‖bMinRes M {b} z p q‖ ^ 2 :=
      Finset.sum_le_sum fun p _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have h2 : (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
          Real.sqrt (∑ p ∈ Finset.univ.erase b, ∑ q ∈ (Finset.univ.erase b).erase p,
            ‖bMinRes M {b} z p q‖ ^ 2) ≤ 1 := by
      calc _ ≤ (N : ℝ) ^ ε₁ * ((N : ℝ)⁻¹ *
              Real.sqrt (∑ p ∈ Finset.univ.erase b, ∑ q ∈ Finset.univ.erase b,
                ‖bMinRes M {b} z p q‖ ^ 2)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity))
              (by positivity)
        _ ≤ (N : ℝ) ^ ε₁ * (Real.sqrt (C_m + 1) / Real.sqrt ((N : ℝ) * z.im)) :=
            mul_le_mul_of_nonneg_left hfrob_le (by positivity)
        _ ≤ 1 := hfactor_le1
    exact (mul_le_mul_of_nonneg_left (hLD_off.trans h2) hu0).trans_eq (mul_one u)
  have hΔ : ‖Δ‖ ≤ (C_m + 3) * u + Real.sqrt u * ((N : ℝ) ^ ε₁ / Real.sqrt N) := by
    have h1 := norm_add_le (T1 + T2 + T3 + T4) T5
    have h2 := norm_add_le (T1 + T2 + T3) T4
    have h3 := norm_add_le (T1 + T2) T3
    have h4 := norm_add_le T1 T2
    linarith only [h1, h2, h3, h4, hT1, hT2, hT3, hT4, hT5]
  have hΔ_le : ‖Δ‖ ≤ θ * z.im := hΔ.trans hsmall
  have hΔ_small : ‖Δ‖ ≤ z.im / 4 := hΔ_le.trans (by nlinarith only [hθ4, hz_pos])
  have hpert := norm_inv_sub_diag_le hz_pos hinv_eq hΔ_small
  have him_nn : 0 ≤ (((d_u b : ℂ) - z)⁻¹).im := by rw [im_inv_real_sub (d_u b) z]; positivity
  have hcoeff : 2 * ‖Δ‖ / z.im ≤ 2 * θ := by
    rw [div_le_iff₀ hz_pos, ← abs_of_nonneg hθ0]
    exact (mul_le_mul_of_nonneg_left hΔ_le zero_le_two).trans_eq (by rw [abs_of_nonneg hθ0]; ring)
  have hdiff_im : ((M - z • 1)⁻¹ b b).im - (((d_u b : ℂ) - z)⁻¹).im ≤
      (2 * θ) * (((d_u b : ℂ) - z)⁻¹).im := by
    calc ((M - z • 1)⁻¹ b b).im - (((d_u b : ℂ) - z)⁻¹).im
        = ((M - z • 1)⁻¹ b b - ((d_u b : ℂ) - z)⁻¹).im := (Complex.sub_im _ _).symm
      _ ≤ |((M - z • 1)⁻¹ b b - ((d_u b : ℂ) - z)⁻¹).im| := le_abs_self _
      _ ≤ ‖(M - z • 1)⁻¹ b b - ((d_u b : ℂ) - z)⁻¹‖ := Complex.abs_im_le_norm _
      _ ≤ (2 * ‖Δ‖ / z.im) * (((d_u b : ℂ) - z)⁻¹).im := hpert
      _ ≤ (2 * θ) * (((d_u b : ℂ) - z)⁻¹).im := mul_le_mul_of_nonneg_right hcoeff him_nn
  linarith only [hdiff_im]

end DeformedEntryBound

/-! ### Section 2: Pointwise perturbation, Weyl--Lipschitz bound, and outer-tail comparison -/

section OuterTailComparison

private lemma stdSemicircleDensity_classicalLocation_le_one (N : ℕ) (i : Fin N) :
    0 ≤ stdSemicircleDensity (semicircleClassicalLocation N i.rev) ∧
      stdSemicircleDensity (semicircleClassicalLocation N i.rev) ≤ 1 := by
  refine ⟨stdSemicircleDensity_nonneg _, ?_⟩
  have hle := stdSemicircleDensity_le_inv_pi (semicircleClassicalLocation N i.rev)
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith only [Real.two_le_pi]
  exact hle.trans (inv_le_one_of_one_le₀ hpi)

private lemma semicircleClassicalLocation_rev_eq {N : ℕ} (hN_pos : (0 : ℝ) < N) (a : Fin N) :
    semicircleClassicalLocation N a.rev =
      semicircleQuantile (((a.val : ℝ) + 1 / 2) / (N : ℝ)) := by
  have hrev : (a.rev.val : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub a.isLt, Nat.cast_succ]; ring
  rw [semicircleClassicalLocation_def, hrev]
  congr 1; field_simp [hN_pos.ne']; ring

private lemma eigAsc_matrixOUMix_congr {N : ℕ} {u : ℝ} {x y : Fin N → ℝ} (hxy : x = y)
    (g : Fin N × Fin N → ℝ) (a : Fin N) :
    eigAsc (matrixOUMix u (diagReal x) g) (isHermitian_matrixOUMix u (isHermitian_diagReal x) g) a =
      eigAsc (matrixOUMix u (diagReal y) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal y) g) a := by
  subst hxy; rfl

private lemma bulkGapTuple_matrixOUMix_congr {N m : ℕ} {u : ℝ} {x y : Fin N → ℝ} (hxy : x = y)
    (g : Fin N × Fin N → ℝ) (i : Fin N) :
    bulkGapTuple (matrixOUMix u (diagReal x) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal x) g) i m =
      bulkGapTuple (matrixOUMix u (diagReal y) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal y) g) i m := by
  subst hxy; rfl

private lemma measurable_eigAsc_matrixOUMix {N : ℕ}
    (hmeas_gue : ∀ a b : Fin N,
      Measurable fun g : Fin N × Fin N → ℝ ↦ TauCeti.Probability.gaussianEnsemble 2 N g a b)
    (u : ℝ) (d : Fin N → ℝ) :
    Measurable fun g : Fin N × Fin N → ℝ ↦
      eigAsc (matrixOUMix u (diagReal d) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) := by
  have hm_mat : Measurable (fun g : Fin N × Fin N → ℝ ↦ matrixOUMix u (diagReal d) g) := by
    rw [Matrix.measurable_iff]; intro a b; simp only [matrixOUMix_apply]
    exact measurable_const.add (measurable_const.mul (hmeas_gue a b))
  exact measurable_eigAsc_of_measurable hm_mat
    (fun g ↦ isHermitian_matrixOUMix u (isHermitian_diagReal d) g)

private lemma abs_sub_bulkGapTuple_le_of_eig_diff {N m : ℕ} (hN_ge1 : 1 ≤ N)
    {O : (Fin m → ℝ) → ℝ} {L_O δ : ℝ} (hLO : 0 ≤ L_O)
    (hO_lip : ∀ w₁ w₂ : Fin m → ℝ, |O w₁ - O w₂| ≤ L_O * ∑ r : Fin m, |w₁ r - w₂ r|)
    {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian)
    {i : Fin N} (him : i.val + 1 + m ≤ N)
    (hdiff : ∀ k : Fin (m + 1),
      |eigAsc M₁ h₁ ⟨i.val + k.val, by omega⟩ - eigAsc M₂ h₂ ⟨i.val + k.val, by omega⟩| ≤ δ) :
    |O (bulkGapTuple M₁ h₁ i m) - O (bulkGapTuple M₂ h₂ i m)| ≤
      2 * L_O * (m : ℝ) * ((N : ℝ) * δ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  obtain ⟨hρ_nn, hρ_le1⟩ := stdSemicircleDensity_classicalLocation_le_one N i
  have hterm : ∀ r : Fin m,
      |bulkGapTuple M₁ h₁ i m r - bulkGapTuple M₂ h₂ i m r| ≤ 2 * ((N : ℝ) * δ) := fun r ↦ by
    have hr_lt : i.val + (r.val + 1) < N := by omega
    have hbg : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian),
        bulkGapTuple M hM i m r =
          (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
            (if h : i.val + (r.val + 1) < N then
              eigAsc M hM ⟨i.val + (r.val + 1), h⟩ - eigAsc M hM i else 0) :=
      fun _ _ ↦ rfl
    rw [hbg, hbg]
    simp only [hr_lt, ↓reduceDIte, ← mul_sub]
    rw [abs_mul ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev))]
    have hfac : |(N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)| ≤
        (N : ℝ) := by
      rw [abs_of_nonneg (mul_nonneg hN_pos.le hρ_nn)]
      exact (mul_le_mul_of_nonneg_left hρ_le1 hN_pos.le).trans_eq (mul_one _)
    have h1 := hdiff ⟨r.val + 1, by omega⟩
    have h0 := hdiff ⟨0, by omega⟩
    have h0' : (⟨i.val + (0 : ℕ), by omega⟩ : Fin N) = i := by ext; simp
    simp only [h0'] at h0
    have hsub_le : |(eigAsc M₁ h₁ ⟨i.val + (r.val + 1), hr_lt⟩ - eigAsc M₁ h₁ i) -
        (eigAsc M₂ h₂ ⟨i.val + (r.val + 1), hr_lt⟩ - eigAsc M₂ h₂ i)| ≤ 2 * δ := by
      have heq : (eigAsc M₁ h₁ ⟨i.val + (r.val + 1), hr_lt⟩ - eigAsc M₁ h₁ i) -
          (eigAsc M₂ h₂ ⟨i.val + (r.val + 1), hr_lt⟩ - eigAsc M₂ h₂ i) =
        (eigAsc M₁ h₁ ⟨i.val + (r.val + 1), hr_lt⟩ -
          eigAsc M₂ h₂ ⟨i.val + (r.val + 1), hr_lt⟩) -
        (eigAsc M₁ h₁ i - eigAsc M₂ h₂ i) := by ring
      rw [heq]; exact (abs_sub _ _).trans (by linarith only [h1, h0])
    calc |(N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)| *
          |(eigAsc M₁ h₁ ⟨i.val + (r.val + 1), hr_lt⟩ - eigAsc M₁ h₁ i) -
           (eigAsc M₂ h₂ ⟨i.val + (r.val + 1), hr_lt⟩ - eigAsc M₂ h₂ i)|
        ≤ (N : ℝ) * (2 * δ) := mul_le_mul hfac hsub_le (abs_nonneg _) hN_pos.le
      _ = 2 * ((N : ℝ) * δ) := by ring
  calc |O (bulkGapTuple M₁ h₁ i m) - O (bulkGapTuple M₂ h₂ i m)|
      ≤ L_O * ∑ r : Fin m, |bulkGapTuple M₁ h₁ i m r - bulkGapTuple M₂ h₂ i m r| := hO_lip _ _
    _ ≤ L_O * ∑ _r : Fin m, (2 * ((N : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) hLO
    _ = 2 * L_O * (m : ℝ) * ((N : ℝ) * δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Pointwise outer-tail eigenvalue perturbation bound**: under the local spectral-gap,
rigidity, outer-tail separation, single-point Schur large-deviation, and averaged Stieltjes
conditions at `z_a = γ_a + i η_a`, perturbing `dα` by `(β - α) * v` shifts `eigAsc · a` by at most
`(2 * (1 + 2 * θ) * η_a ^ 2 * (∑ b : Fin N, |v b|) / c_gap ^ 2 + err_quad) * |β - α|`. -/
public theorem abs_eigAsc_sub_le_of_outer_tail {N : ℕ} (hN_ge1 : 1 ≤ N)
    {dα v : Fin N → ℝ}
    {u α β r₀ η_a C_m ε₁ θ c_gap B_v err_quad : ℝ}
    (hu0 : 0 ≤ u) (hr₀_pos : 0 < r₀) (hηa_pos : 0 < η_a)
    (hNη_ge1 : 1 ≤ (N : ℝ) * η_a) (hθ0 : 0 ≤ θ) (hθ4 : θ ≤ 1 / 4)
    (hcgap_pos : 0 < c_gap) (hBv : 0 ≤ B_v)
    (hfactor : (N : ℝ) ^ ε₁ * Real.sqrt (C_m + 1) ≤ Real.sqrt ((N : ℝ) * η_a))
    (hsmall : (C_m + 3) * u + Real.sqrt u * ((N : ℝ) ^ ε₁ / Real.sqrt N) ≤ θ * η_a)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS_eq : ∀ a b : Fin N, a ≠ b → S a b = (N : ℝ)⁻¹)
    (hv_bd : ∀ b : Fin N, |v b| ≤ B_v)
    (hdist1 : B_v * |β - α| ≤ r₀ / 4)
    (hdist2 : 16 * B_v ^ 2 * |β - α| ≤ r₀ * err_quad)
    {g : Fin N × Fin N → ℝ}
    (hgap_g : ∀ p q : Fin N, p < q →
      r₀ ≤ eigAsc (matrixOUMix u (diagReal dα) g)
          (isHermitian_matrixOUMix u (isHermitian_diagReal dα) g) q -
        eigAsc (matrixOUMix u (diagReal dα) g)
          (isHermitian_matrixOUMix u (isHermitian_diagReal dα) g) p)
    {a : Fin N}
    (hrig_a : |eigAsc (matrixOUMix u (diagReal dα) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal dα) g) a -
      semicircleClassicalLocation N a.rev| ≤ η_a)
    (hgap_b : ∀ b : Fin N, v b ≠ 0 →
      c_gap ≤ |Real.sqrt (1 - u) * dα b - semicircleClassicalLocation N a.rev|)
    (hLD_a : upperMap (TauCeti.Probability.gaussianEnsemble 2 N) g ∈
      deformedLDEvent dα u ⟨semicircleClassicalLocation N a.rev, η_a⟩ ε₁ S)
    (hm_a : ‖((N : ℂ)⁻¹) * ∑ c : Fin N,
      (deformedMat dα u (upperMap (TauCeti.Probability.gaussianEnsemble 2 N) g) -
        (⟨semicircleClassicalLocation N a.rev, η_a⟩ : ℂ) • 1)⁻¹ c c‖ ≤ C_m) :
    |eigAsc (matrixOUMix u (diagReal (fun b ↦ dα b + (β - α) * v b)) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal _) g) a -
     eigAsc (matrixOUMix u (diagReal dα) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal dα) g) a| ≤
      (2 * (1 + 2 * θ) * η_a ^ 2 * (∑ b : Fin N, |v b|) / c_gap ^ 2 + err_quad) * |β - α| := by
  set z_a : ℂ := ⟨semicircleClassicalLocation N a.rev, η_a⟩
  obtain ⟨U, hU⟩ := exists_unitary_eq_conj_diagReal_eigAsc
    (isHermitian_matrixOUMix u (isHermitian_diagReal dα) g)
  have hmat_eq : matrixOUMix u (diagReal (fun b ↦ dα b + (β - α) * v b)) g =
      matrixOUMix u (diagReal dα) g +
      diagReal (fun b ↦ Real.sqrt (1 - u) * (β - α) * v b) := by
    ext p q; simp only [matrixOUMix_apply, Matrix.add_apply, diagReal_apply]
    split_ifs with hpq
    · subst hpq; push_cast; ring
    · simp
  have hsq_le1 := sqrt_one_sub_le_one hu0
  have hpert := eigenvalue_first_order_perturbation_diagReal
    (isHermitian_matrixOUMix u (isHermitian_diagReal dα) g) hU
    hr₀_pos (by positivity : 0 ≤ B_v * |β - α|) hdist1 hgap_g
    (v := fun b ↦ Real.sqrt (1 - u) * (β - α) * v b)
    (fun b ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (1 - u) * |β - α| * |v b| ≤ 1 * |β - α| * B_v :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsq_le1 (abs_nonneg _)) (hv_bd b)
              (abs_nonneg _) (by positivity)
        _ = B_v * |β - α| := by ring) a
  have hsub_eig : eigAsc (matrixOUMix u (diagReal (fun b ↦ dα b + (β - α) * v b)) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal _) g) a =
      eigAsc (matrixOUMix u (diagReal dα) g +
        diagReal (fun b ↦ Real.sqrt (1 - u) * (β - α) * v b))
        ((isHermitian_matrixOUMix u (isHermitian_diagReal dα) g).add
          (isHermitian_diagReal _)) a := by
    have hcong : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
        X = Y → eigAsc X hX a = eigAsc Y hY a := by rintro X _ hX hY rfl; rfl
    exact hcong _ _ hmat_eq
  rw [← hsub_eig] at hpert
  have hquad : 16 * (B_v * |β - α|) ^ 2 / r₀ ≤ err_quad * |β - α| := by
    rw [div_le_iff₀ hr₀_pos]
    calc 16 * (B_v * |β - α|) ^ 2 = (16 * B_v ^ 2 * |β - α|) * |β - α| := by ring
      _ ≤ (r₀ * err_quad) * |β - α| := mul_le_mul_of_nonneg_right hdist2 (abs_nonneg _)
      _ = err_quad * |β - α| * r₀ := by ring
  have hU_bd : ∀ b : Fin N, v b ≠ 0 →
      ‖U.1 b a‖ ^ 2 ≤ 2 * (1 + 2 * θ) * η_a ^ 2 / c_gap ^ 2 := by
    intro b hvb
    have hvec := eigenvector_sq_le_two_mul_im_resolvent
      (isHermitian_matrixOUMix u (isHermitian_diagReal dα) g) hU hηa_pos hrig_a b
    have him := deformed_entry_im_le_of_ld hN_ge1 hu0 hηa_pos hNη_ge1 hS_eq
      hθ0 hθ4 hfactor hsmall hLD_a hm_a b
    rw [deformedMat_upperMap_eq] at him
    have him_diag : ((((Real.sqrt (1 - u) * dα b : ℝ) : ℂ) - z_a)⁻¹).im ≤ η_a / c_gap ^ 2 := by
      rw [im_inv_real_sub _ z_a]
      have hden : c_gap ^ 2 ≤ (Real.sqrt (1 - u) * dα b - z_a.re) ^ 2 + z_a.im ^ 2 := by
        have hsq := pow_le_pow_left₀ hcgap_pos.le (hgap_b b hvb) 2
        rw [sq_abs] at hsq
        have h1 : z_a.re = semicircleClassicalLocation N a.rev := rfl
        rw [h1]; linarith only [hsq, sq_nonneg z_a.im]
      exact div_le_div_of_nonneg_left hηa_pos.le (sq_pos_of_pos hcgap_pos) hden
    calc ‖U.1 b a‖ ^ 2
        ≤ 2 * η_a * ((matrixOUMix u (diagReal dα) g - z_a • 1)⁻¹ b b).im := hvec
      _ ≤ 2 * η_a *
            ((1 + 2 * θ) * ((((Real.sqrt (1 - u) * dα b : ℝ) : ℂ) - z_a)⁻¹).im) :=
          mul_le_mul_of_nonneg_left him (by positivity)
      _ ≤ 2 * η_a * ((1 + 2 * θ) * (η_a / c_gap ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left him_diag (by linarith only [hθ0])) (by positivity)
      _ = 2 * (1 + 2 * θ) * η_a ^ 2 / c_gap ^ 2 := by ring
  have hfirst : |∑ b : Fin N, ‖U.1 b a‖ ^ 2 * (Real.sqrt (1 - u) * (β - α) * v b)| ≤
      (2 * (1 + 2 * θ) * η_a ^ 2 * (∑ b : Fin N, |v b|) / c_gap ^ 2) * |β - α| := by
    have hterm_b : ∀ b : Fin N,
        |‖U.1 b a‖ ^ 2 * (Real.sqrt (1 - u) * (β - α) * v b)| ≤
          ((2 * (1 + 2 * θ) * η_a ^ 2 / c_gap ^ 2) * |β - α|) * |v b| := fun b ↦ by
      by_cases hvb : v b = 0
      · simp [hvb]
      · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 := hU_bd b hvb
        have h2 : Real.sqrt (1 - u) * |β - α| * |v b| ≤ 1 * |β - α| * |v b| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsq_le1 (abs_nonneg _)) (abs_nonneg _)
        linarith only [mul_le_mul h1 h2 (by positivity) (by positivity)]
    calc |∑ b : Fin N, ‖U.1 b a‖ ^ 2 * (Real.sqrt (1 - u) * (β - α) * v b)|
        ≤ ∑ b : Fin N, |‖U.1 b a‖ ^ 2 * (Real.sqrt (1 - u) * (β - α) * v b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin N, ((2 * (1 + 2 * θ) * η_a ^ 2 / c_gap ^ 2) * |β - α|) * |v b| :=
          Finset.sum_le_sum fun b _ ↦ hterm_b b
      _ = ((2 * (1 + 2 * θ) * η_a ^ 2 / c_gap ^ 2) * |β - α|) * ∑ b : Fin N, |v b| :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * (1 + 2 * θ) * η_a ^ 2 * (∑ b : Fin N, |v b|) / c_gap ^ 2) * |β - α| := by ring
  have htri := abs_sub_abs_le_abs_sub
    (eigAsc (matrixOUMix u (diagReal (fun b ↦ dα b + (β - α) * v b)) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal _) g) a -
     eigAsc (matrixOUMix u (diagReal dα) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal dα) g) a)
    (∑ b : Fin N, ‖U.1 b a‖ ^ 2 * (Real.sqrt (1 - u) * (β - α) * v b))
  linarith only [htri, hpert, hfirst, hquad]

/-- **Global Weyl--Lipschitz bound for bulk gap observables**: perturbing the diagonal spectrum
along `v` with `|v b| ≤ B_v` changes
`O (bulkGapTuple (matrixOUMix u (diagReal (d₀ + s • v)) g) _ i m)` by at most
`(2 * B_v * L_O * m * N) * |β - α|`. -/
public theorem bulkGapTuple_lipschitz_of_diagPerturb {N m : ℕ} (hN_ge1 : 1 ≤ N)
    {O : (Fin m → ℝ) → ℝ} {L_O B_v u α β : ℝ} (hLO : 0 ≤ L_O) (hBv : 0 ≤ B_v) (hu0 : 0 ≤ u)
    (hO_lip : ∀ w₁ w₂ : Fin m → ℝ, |O w₁ - O w₂| ≤ L_O * ∑ r : Fin m, |w₁ r - w₂ r|)
    {d₀ v : Fin N → ℝ} (hv_bd : ∀ b : Fin N, |v b| ≤ B_v)
    {i : Fin N} (him : i.val + 1 + m ≤ N) (g : Fin N × Fin N → ℝ) :
    let d_α : ℝ → Fin N → ℝ := fun s b ↦ d₀ b + s * v b
    |O (bulkGapTuple (matrixOUMix u (diagReal (d_α β)) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α β)) g) i m) -
     O (bulkGapTuple (matrixOUMix u (diagReal (d_α α)) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) i m)| ≤
      (2 * B_v * L_O * (m : ℝ) * (N : ℝ)) * |β - α| := by
  intro d_α
  let hHβ := isHermitian_matrixOUMix u (isHermitian_diagReal (d_α β)) g
  let hHα := isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g
  have hmat_diff : matrixOUMix u (diagReal (d_α β)) g - matrixOUMix u (diagReal (d_α α)) g =
      diagReal (fun b ↦ Real.sqrt (1 - u) * (β - α) * v b) := by
    ext p q; simp only [Matrix.sub_apply, matrixOUMix_apply, diagReal_apply]
    split_ifs with hpq
    · subst hpq; dsimp only [d_α]; push_cast; ring
    · simp
  have hpert_norm : ‖matrixOUMix u (diagReal (d_α β)) g -
      matrixOUMix u (diagReal (d_α α)) g‖ ≤ B_v * |β - α| := by
    rw [hmat_diff]
    refine norm_diagReal_le (by positivity) fun b ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - u) * |β - α| * |v b| ≤ 1 * |β - α| * B_v :=
          mul_le_mul (mul_le_mul_of_nonneg_right (sqrt_one_sub_le_one hu0) (abs_nonneg _))
            (hv_bd b) (abs_nonneg _) (by positivity)
      _ = B_v * |β - α| := by ring
  have hbd := abs_sub_bulkGapTuple_le_of_eig_diff hN_ge1 hLO hO_lip hHβ hHα him fun k ↦
    (abs_eigAsc_sub_le_norm hHβ hHα ⟨i.val + k.val, by omega⟩).trans hpert_norm
  exact hbd.trans_eq (by ring)

private lemma abs_integral_sub_le_of_event_split {N m : ℕ} (hN_ge1 : 1 ≤ N)
    {Fβ Fα : (Fin N × Fin N → ℝ) → ℝ}
    (hFβ : Integrable Fβ (gaussianMatrixMeasure N))
    (hFα : Integrable Fα (gaussianMatrixMeasure N))
    {Bad_m S_gap : Set (Fin N × Fin N → ℝ)}
    (hBadm_meas : MeasurableSet Bad_m) (hSgap_meas : MeasurableSet S_gap)
    (hSgap_sub : S_gap ⊆ Bad_mᶜ)
    {L_O C_W c_gap B_v θ ε_a ε_w D_tail α β C_A : ℝ}
    (hLO : 0 ≤ L_O) (hCW : 0 ≤ C_W) (hcgap : 0 < c_gap) (hBv : 0 ≤ B_v) (hθ : 0 ≤ θ)
    (hCA : L_O * (m : ℝ) *
        (4 * (1 + 2 * θ) * C_W / c_gap ^ 2 + 2 * B_v * ((m : ℝ) + 2) + 3) ≤ C_A)
    (hSgap_prob : (gaussianMatrixMeasure N).real S_gap * (2 * B_v * (N : ℝ)) ≤
      (N : ℝ) ^ (-D_tail))
    (hBadm_prob : (gaussianMatrixMeasure N).real Bad_m ≤
      ((m : ℝ) + 2) * (N : ℝ) ^ (-D_tail))
    (hgood_pt : ∀ g ∈ Bad_mᶜ \ S_gap,
      |Fβ g - Fα g| ≤
        (2 * L_O * (m : ℝ) *
          ((2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (2 * ε_a - ε_w) +
            (N : ℝ) ^ (1 - D_tail))) * |β - α|)
    (hweyl_pt : ∀ g : Fin N × Fin N → ℝ,
      |Fβ g - Fα g| ≤ (2 * B_v * L_O * (m : ℝ) * (N : ℝ)) * |β - α|) :
    |(∫ g, Fβ g ∂gaussianMatrixMeasure N) - (∫ g, Fα g ∂gaussianMatrixMeasure N)| ≤
      C_A * (N : ℝ) ^ (-min (ε_w - 2 * ε_a) (D_tail - 1)) * |β - α| := by
  set c_out : ℝ := min (ε_w - 2 * ε_a) (D_tail - 1)
  have hc_w : c_out ≤ ε_w - 2 * ε_a := min_le_left _ _
  have hc_D : c_out ≤ D_tail - 1 := min_le_right _ _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  let G_sep : Set (Fin N × Fin N → ℝ) := Bad_mᶜ \ S_gap
  have hGsep_meas : MeasurableSet G_sep := hBadm_meas.compl.diff hSgap_meas
  set M_good : ℝ :=
    (2 * L_O * (m : ℝ) *
      ((2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (2 * ε_a - ε_w) +
        (N : ℝ) ^ (1 - D_tail))) * |β - α|
  set M_weyl : ℝ := (2 * B_v * L_O * (m : ℝ) * (N : ℝ)) * |β - α|
  have hMgood_nn : 0 ≤ M_good := by dsimp only [M_good]; positivity
  let boundFn : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    G_sep.indicator (fun _ ↦ M_good) g +
    S_gap.indicator (fun _ ↦ M_weyl) g +
    Bad_m.indicator (fun _ ↦ M_weyl) g
  have hpt_bd : ∀ g : Fin N × Fin N → ℝ, |Fβ g - Fα g| ≤ boundFn g := fun g ↦ by
    dsimp only [boundFn]
    by_cases h1 : g ∈ G_sep
    · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h1.2,
        Set.indicator_of_notMem h1.1, add_zero, add_zero]
      exact hgood_pt g h1
    · by_cases h2 : g ∈ S_gap
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (hSgap_sub h2), zero_add, add_zero]
        exact hweyl_pt g
      · have h3 : g ∈ Bad_m := by by_contra hnb; exact h1 ⟨hnb, h2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem h3, zero_add, zero_add]
        exact hweyl_pt g
  have hint_diff : Integrable (fun g ↦ |Fβ g - Fα g|) (gaussianMatrixMeasure N) :=
    (hFβ.sub hFα).abs
  have hint_bd : Integrable boundFn (gaussianMatrixMeasure N) :=
    ((integrable_const M_good).indicator hGsep_meas).add
      ((integrable_const M_weyl).indicator hSgap_meas) |>.add
      ((integrable_const M_weyl).indicator hBadm_meas)
  have hint_boundFn : ∫ g, boundFn g ∂gaussianMatrixMeasure N =
      (gaussianMatrixMeasure N).real G_sep * M_good +
      (gaussianMatrixMeasure N).real S_gap * M_weyl +
      (gaussianMatrixMeasure N).real Bad_m * M_weyl := by
    dsimp only [boundFn]
    have h12 : Integrable (fun g ↦ G_sep.indicator (fun _ ↦ M_good) g +
        S_gap.indicator (fun _ ↦ M_weyl) g) (gaussianMatrixMeasure N) :=
      ((integrable_const M_good).indicator hGsep_meas).add
        ((integrable_const M_weyl).indicator hSgap_meas)
    rw [integral_add h12 ((integrable_const M_weyl).indicator hBadm_meas),
      integral_add ((integrable_const M_good).indicator hGsep_meas)
        ((integrable_const M_weyl).indicator hSgap_meas),
      integral_indicator_const _ hGsep_meas,
      integral_indicator_const _ hSgap_meas,
      integral_indicator_const _ hBadm_meas]
    simp only [smul_eq_mul]
  have hGsep_le1 : (gaussianMatrixMeasure N).real G_sep ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (by
      rw [Measure.real, measure_univ, ENNReal.toReal_one])
  have hN_w : (N : ℝ) ^ (2 * ε_a - ε_w) ≤ (N : ℝ) ^ (-c_out) :=
    Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith only [hc_w])
  have hN_D1 : (N : ℝ) ^ (1 - D_tail) ≤ (N : ℝ) ^ (-c_out) :=
    Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith only [hc_D])
  have hN_D0 : (N : ℝ) ^ (-D_tail) ≤ (N : ℝ) ^ (-c_out) :=
    Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith only [hc_D])
  have hNpow_D : (N : ℝ) ^ (-D_tail) * (N : ℝ) = (N : ℝ) ^ (1 - D_tail) := by
    rw [show (N : ℝ) ^ (-D_tail) * (N : ℝ) =
          (N : ℝ) ^ (-D_tail) * (N : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hN_pos]
    congr 1; ring
  have hterm1 : (gaussianMatrixMeasure N).real G_sep * M_good ≤ M_good :=
    (mul_le_mul_of_nonneg_right hGsep_le1 hMgood_nn).trans_eq (one_mul _)
  have hterm2 : (gaussianMatrixMeasure N).real S_gap * M_weyl ≤
      L_O * (m : ℝ) * (N : ℝ) ^ (-c_out) * |β - α| := by
    dsimp only [M_weyl]
    calc (gaussianMatrixMeasure N).real S_gap * ((2 * B_v * L_O * (m : ℝ) * (N : ℝ)) * |β - α|)
        = ((gaussianMatrixMeasure N).real S_gap * (2 * B_v * (N : ℝ))) *
            (L_O * (m : ℝ) * |β - α|) := by ring
      _ ≤ (N : ℝ) ^ (-D_tail) * (L_O * (m : ℝ) * |β - α|) :=
          mul_le_mul_of_nonneg_right hSgap_prob (by positivity)
      _ ≤ (N : ℝ) ^ (-c_out) * (L_O * (m : ℝ) * |β - α|) :=
          mul_le_mul_of_nonneg_right hN_D0 (by positivity)
      _ = L_O * (m : ℝ) * (N : ℝ) ^ (-c_out) * |β - α| := by ring
  have hterm3 : (gaussianMatrixMeasure N).real Bad_m * M_weyl ≤
      (2 * B_v * ((m : ℝ) + 2) * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_out) * |β - α| := by
    dsimp only [M_weyl]
    calc (gaussianMatrixMeasure N).real Bad_m * ((2 * B_v * L_O * (m : ℝ) * (N : ℝ)) * |β - α|)
        ≤ (((m : ℝ) + 2) * (N : ℝ) ^ (-D_tail)) *
            ((2 * B_v * L_O * (m : ℝ) * (N : ℝ)) * |β - α|) :=
          mul_le_mul_of_nonneg_right hBadm_prob (by positivity)
      _ = (2 * B_v * ((m : ℝ) + 2) * L_O * (m : ℝ)) *
            ((N : ℝ) ^ (-D_tail) * (N : ℝ)) * |β - α| := by ring
      _ = (2 * B_v * ((m : ℝ) + 2) * L_O * (m : ℝ)) *
            (N : ℝ) ^ (1 - D_tail) * |β - α| := by rw [hNpow_D]
      _ ≤ (2 * B_v * ((m : ℝ) + 2) * L_O * (m : ℝ)) *
            (N : ℝ) ^ (-c_out) * |β - α| := by gcongr
  have hMgood_le : M_good ≤
      (L_O * (m : ℝ) * (4 * (1 + 2 * θ) * C_W / c_gap ^ 2 + 2)) *
        (N : ℝ) ^ (-c_out) * |β - α| := by
    dsimp only [M_good]
    have h1 : (2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (2 * ε_a - ε_w) +
          (N : ℝ) ^ (1 - D_tail) ≤
        (2 * (1 + 2 * θ) * C_W / c_gap ^ 2 + 1) * (N : ℝ) ^ (-c_out) := by
      have hterm_a : (2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (2 * ε_a - ε_w) ≤
          (2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (-c_out) :=
        mul_le_mul_of_nonneg_left hN_w (by positivity)
      linarith only [hterm_a, hN_D1]
    calc (2 * L_O * (m : ℝ) *
            ((2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (2 * ε_a - ε_w) +
              (N : ℝ) ^ (1 - D_tail))) * |β - α|
        ≤ (2 * L_O * (m : ℝ) *
            ((2 * (1 + 2 * θ) * C_W / c_gap ^ 2 + 1) * (N : ℝ) ^ (-c_out))) * |β - α| := by
            gcongr
      _ = (L_O * (m : ℝ) * (4 * (1 + 2 * θ) * C_W / c_gap ^ 2 + 2)) *
            (N : ℝ) ^ (-c_out) * |β - α| := by ring
  calc |(∫ g, Fβ g ∂gaussianMatrixMeasure N) - (∫ g, Fα g ∂gaussianMatrixMeasure N)|
      = |∫ g, (Fβ g - Fα g) ∂gaussianMatrixMeasure N| := by rw [← integral_sub hFβ hFα]
    _ ≤ ∫ g, |Fβ g - Fα g| ∂gaussianMatrixMeasure N := abs_integral_le_integral_abs
    _ ≤ ∫ g, boundFn g ∂gaussianMatrixMeasure N := integral_mono hint_diff hint_bd hpt_bd
    _ = (gaussianMatrixMeasure N).real G_sep * M_good +
        (gaussianMatrixMeasure N).real S_gap * M_weyl +
        (gaussianMatrixMeasure N).real Bad_m * M_weyl := hint_boundFn
    _ ≤ (L_O * (m : ℝ) * (4 * (1 + 2 * θ) * C_W / c_gap ^ 2 + 2)) *
          (N : ℝ) ^ (-c_out) * |β - α| +
        L_O * (m : ℝ) * (N : ℝ) ^ (-c_out) * |β - α| +
        (2 * B_v * ((m : ℝ) + 2) * L_O * (m : ℝ)) * (N : ℝ) ^ (-c_out) * |β - α| := by
        linarith only [hterm1, hMgood_le, hterm2, hterm3]
    _ = (L_O * (m : ℝ) *
          (4 * (1 + 2 * θ) * C_W / c_gap ^ 2 + 2 * B_v * ((m : ℝ) + 2) + 3)) *
          (N : ℝ) ^ (-c_out) * |β - α| := by ring
    _ ≤ C_A * (N : ℝ) ^ (-c_out) * |β - α| := by
        have hpow_nn : 0 ≤ (N : ℝ) ^ (-c_out) := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCA hpow_nn) (abs_nonneg _)

private lemma outerTail_interp_properties {N m : ℕ} (hN_ge1 : 1 ≤ N)
    {κ' u B_d ε_rig c_gap α : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hκN : 16 ≤ κ' * (N : ℝ)) (hu0 : 0 ≤ u)
    (h1_sub_sqrt_u : 1 - Real.sqrt (1 - u) ≤ u)
    (hcgap_eq : c_gap =
      (semicircleQuantile (3 * κ' / 4) - semicircleQuantile (3 * κ' / 8)) / 2)
    (hcgap_pos : 0 < c_gap)
    (hδrig_gap : (N : ℝ) ^ (-(1 : ℝ) + ε_rig) + B_d * u ≤ c_gap)
    {d₀ d₁ : Fin N → ℝ} (hd₀_m : Monotone d₀) (hd₁_m : Monotone d₁)
    (hd₀_b : ∀ b, |d₀ b| ≤ B_d) (hd₁_b : ∀ b, |d₁ b| ≤ B_d)
    (hd₀_r : ∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
      (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |d₀ b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + ε_rig))
    (hagree : ∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
      (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) → d₀ b = d₁ b)
    {i : Fin N}
    (hγ_a_bd : ∀ (a : Fin N), i.val ≤ a.val → a.val ≤ i.val + m →
      semicircleQuantile (3 * κ' / 4) ≤ semicircleClassicalLocation N a.rev ∧
      semicircleClassicalLocation N a.rev ≤ -semicircleQuantile (3 * κ' / 4))
    (hα : α ∈ Icc (0 : ℝ) 1) :
    let dα : Fin N → ℝ := fun b ↦ d₀ b + α * (d₁ b - d₀ b)
    Monotone dα ∧ (∀ b : Fin N, |dα b| ≤ B_d) ∧
    (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
      (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |dα b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) ∧
    (∀ b : Fin N, d₁ b - d₀ b ≠ 0 → ∀ a : Fin N, i.val ≤ a.val → a.val ≤ i.val + m →
      c_gap ≤ |Real.sqrt (1 - u) * dα b - semicircleClassicalLocation N a.rev|) := by
  intro dα
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ'_half : κ' < 1 / 2 := hκ'.2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hu₁ : 3 * κ' / 8 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set q₁ := semicircleQuantile (3 * κ' / 8)
  have hconv : ∀ b : Fin N, dα b = (1 - α) * d₀ b + α * d₁ b := fun b ↦ by dsimp only [dα]; ring
  have hmono : Monotone dα := fun p q hpq ↦ by
    rw [hconv p, hconv q]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd₀_m hpq) (by linarith [hα.2]))
      (mul_le_mul_of_nonneg_left (hd₁_m hpq) hα.1)
  have hbd : ∀ b : Fin N, |dα b| ≤ B_d := fun b ↦ by
    rw [hconv b]
    calc |(1 - α) * d₀ b + α * d₁ b| ≤ |(1 - α) * d₀ b| + |α * d₁ b| := abs_add_le _ _
      _ = (1 - α) * |d₀ b| + α * |d₁ b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hα.2]), abs_of_nonneg hα.1]
      _ ≤ (1 - α) * B_d + α * B_d := add_le_add
          (mul_le_mul_of_nonneg_left (hd₀_b b) (by linarith [hα.2]))
          (mul_le_mul_of_nonneg_left (hd₁_b b) hα.1)
      _ = B_d := by ring
  have hrig : ∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
      (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |dα b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + ε_rig) := by
    intro b hb1 hb2
    dsimp only [dα]; rw [← hagree b hb1 hb2, sub_self, mul_zero, add_zero]; exact hd₀_r b hb1 hb2
  refine ⟨hmono, hbd, hrig, fun b hvb a ha1 ha2 ↦ ?_⟩
  have hγa := hγ_a_bd a ha1 ha2
  have hsqrt_diff : |Real.sqrt (1 - u) * dα b - dα b| ≤ B_d * u := by
    have heq : Real.sqrt (1 - u) * dα b - dα b = -(1 - Real.sqrt (1 - u)) * dα b := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (by linarith only [sqrt_one_sub_le_one hu0])]
    calc (1 - Real.sqrt (1 - u)) * |dα b| ≤ u * B_d :=
          mul_le_mul h1_sub_sqrt_u (hbd b) (abs_nonneg _) hu0
      _ = B_d * u := by ring
  have hout : (b.val : ℝ) + 1 < (κ' / 4) * (N : ℝ) ∨
      (1 - κ' / 4) * (N : ℝ) < (b.val : ℝ) + 1 := by
    by_contra hnot; push Not at hnot
    exact hvb (by rw [hagree b hnot.1 hnot.2, sub_self])
  rcases hout with hlo | hhi
  · let k₀ : ℕ := Nat.floor ((κ' / 4) * (N : ℝ))
    have hk₀_le : (k₀ : ℝ) ≤ (κ' / 4) * (N : ℝ) := Nat.floor_le (by positivity)
    have hk₀_lt : (κ' / 4) * (N : ℝ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk₀_ltN : k₀ < N := by
      have : (k₀ : ℝ) < (N : ℝ) := by nlinarith only [hk₀_le, hκ'_half, hN_pos]
      exact_mod_cast this
    let b₀ : Fin N := ⟨k₀, hk₀_ltN⟩
    have hb_le : b ≤ b₀ := by
      change b.val ≤ k₀
      have : (b.val : ℝ) < (k₀ : ℝ) := by linarith only [hlo, hk₀_lt]
      exact_mod_cast this.le
    have hb₀_hi : (b₀.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) := by
      change (k₀ : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ)
      nlinarith only [hk₀_le, hκ'_half, hκN, hN_pos]
    have hrb₀ := hrig b₀ hk₀_lt.le hb₀_hi
    have hu_b₀_hi : ((b₀.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 3 * κ' / 8 := by
      rw [div_le_iff₀ hN_pos]
      change (k₀ : ℝ) + 1 / 2 ≤ 3 * κ' / 8 * (N : ℝ)
      linarith only [hk₀_le, hκN]
    have hu_b₀_mem : ((b₀.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by positivity) hN_pos, by linarith only [hu_b₀_hi, hκ'_half]⟩
    have hγb₀_le : semicircleClassicalLocation N b₀.rev ≤ q₁ := by
      rw [semicircleClassicalLocation_rev_eq hN_pos b₀]
      exact strictMonoOn_semicircleQuantile.monotoneOn hu_b₀_mem hu₁ hu_b₀_hi
    have hdb_le : dα b ≤ q₁ + (N : ℝ) ^ (-(1 : ℝ) + ε_rig) := by
      have hm := hmono hb_le
      have hrb := (abs_le.mp hrb₀).2
      linarith only [hm, hrb, hγb₀_le]
    have hdu_le : Real.sqrt (1 - u) * dα b ≤ q₁ + (N : ℝ) ^ (-(1 : ℝ) + ε_rig) + B_d * u := by
      have hsd := (abs_le.mp hsqrt_diff).2
      linarith only [hdb_le, hsd]
    have hgap : c_gap ≤ semicircleClassicalLocation N a.rev - Real.sqrt (1 - u) * dα b := by
      linarith only [hdu_le, hγa.1, hδrig_gap, hcgap_eq]
    rw [abs_of_neg (by linarith only [hgap, hcgap_pos]), neg_sub]; exact hgap
  · let k₁ : ℕ := Nat.floor ((1 - κ' / 4) * (N : ℝ))
    have hk₁_le : (k₁ : ℝ) ≤ (1 - κ' / 4) * (N : ℝ) := Nat.floor_le (by
      have : 0 < 1 - κ' / 4 := by linarith only [hκ'_half]
      positivity)
    have hk₁_lt : (1 - κ' / 4) * (N : ℝ) < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk₁_ge2 : 2 ≤ k₁ := by
      have : (2 : ℝ) ≤ (k₁ : ℝ) := by nlinarith only [hk₁_lt, hκ'_half, hκN]
      exact_mod_cast this
    have hk₁_ltN : k₁ - 1 < N := by
      have : ((k₁ - 1 : ℕ) : ℝ) < (N : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k₁)]; push_cast
        nlinarith only [hk₁_le, hκ'_pos, hN_pos]
      exact_mod_cast this
    let b₁ : Fin N := ⟨k₁ - 1, hk₁_ltN⟩
    have hb₁_le : b₁ ≤ b := by
      change k₁ - 1 ≤ b.val
      have hlt_r : (k₁ : ℝ) < (b.val : ℝ) + 1 := lt_of_le_of_lt hk₁_le hhi
      have hlt_n : k₁ < b.val + 1 := by exact_mod_cast hlt_r
      omega
    have hb₁_val : (b₁.val : ℝ) + 1 = (k₁ : ℝ) := by
      change ((k₁ - 1 : ℕ) : ℝ) + 1 = (k₁ : ℝ)
      rw [Nat.cast_sub (by omega : 1 ≤ k₁)]; push_cast; ring
    have hb₁_lo : (κ' / 4) * (N : ℝ) ≤ (b₁.val : ℝ) + 1 := by
      rw [hb₁_val]; nlinarith only [hk₁_lt, hκ'_half, hκN]
    have hb₁_hi : (b₁.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) := by
      rw [hb₁_val]; exact hk₁_le
    have hrb₁ := hrig b₁ hb₁_lo hb₁_hi
    have hu_b₁_lo : 1 - 3 * κ' / 8 ≤ ((b₁.val : ℝ) + 1 / 2) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      have : (b₁.val : ℝ) + 1 / 2 = (k₁ : ℝ) - 1 / 2 := by linarith only [hb₁_val]
      rw [this]; linarith only [hk₁_lt, hκN]
    have hu_b₁_mem : ((b₁.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨by linarith only [hu_b₁_lo, hκ'_half], ?_⟩
      rw [div_lt_one hN_pos]
      have : (b₁.val : ℝ) + 1 / 2 < (k₁ : ℝ) := by linarith only [hb₁_val]
      nlinarith only [this, hk₁_le, hκ'_pos, hN_pos]
    have hγb₁_ge : -q₁ ≤ semicircleClassicalLocation N b₁.rev := by
      rw [semicircleClassicalLocation_rev_eq hN_pos b₁, ← semicircleQuantile_one_sub hu₁]
      exact strictMonoOn_semicircleQuantile.monotoneOn
        ⟨by linarith only [hκ'_pos, hκ'_half], by linarith only [hκ'_pos]⟩ hu_b₁_mem hu_b₁_lo
    have hdb_ge : -q₁ - (N : ℝ) ^ (-(1 : ℝ) + ε_rig) ≤ dα b := by
      have hm := hmono hb₁_le
      have hrb := (abs_le.mp hrb₁).1
      linarith only [hm, hrb, hγb₁_ge]
    have hdu_ge : -q₁ - (N : ℝ) ^ (-(1 : ℝ) + ε_rig) - B_d * u ≤ Real.sqrt (1 - u) * dα b := by
      have hsd := (abs_le.mp hsqrt_diff).1
      linarith only [hdb_ge, hsd]
    have hgap : c_gap ≤ Real.sqrt (1 - u) * dα b - semicircleClassicalLocation N a.rev := by
      linarith only [hdu_ge, hγa.2, hδrig_gap, hcgap_eq]
    rw [abs_of_pos (by linarith only [hgap, hcgap_pos])]; exact hgap

/-- **Outer-tail comparison for deformed GUE bulk gap expectations**: assuming a deformed-GUE
local law and coarse bulk rigidity bound, modifying outer-tail eigenvalues outside
`[κ'/4 · N, (1 - κ'/4) · N]` with normalized `ℓ¹` discrepancy `≤ C_W * N ^ (-ε_w)` perturbs
short-time (`0 < u ≤ N ^ (-1 + ε_u)`) bulk gap expectations by at most
`C_A * N ^ (-min (ε_w - 2 * ε_a) (D_tail - 1))`. -/
public theorem outer_tail_comparison {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    {m : ℕ} (hm : 1 ≤ m)
    {O : (Fin m → ℝ) → ℝ} {L_O B_O : ℝ} (hLO : 0 ≤ L_O)
    (hO_meas : Measurable O)
    (hO_bd : ∀ w : Fin m → ℝ, |O w| ≤ B_O)
    (hO_lip : ∀ u v : Fin m → ℝ, |O u - O v| ≤ L_O * ∑ r : Fin m, |u r - v r|)
    {B_d C_W ε_rig ε_u ε_a ε_ld ε_w D_tail θ : ℝ}
    (hBd : 0 ≤ B_d) (hCW : 0 ≤ C_W)
    (hε_rig : ε_rig < 1) (hε_u1 : ε_u < 1) (hε_ua : ε_u < ε_a)
    (hε_ld0 : 0 < ε_ld) (hε_lda : 2 * ε_ld < ε_a)
    (hε_ulda : ε_u / 2 + ε_ld < ε_a)
    (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hloc : ∃ N₁ : ℕ, ∃ C_b : ℝ, 1 ≤ N₁ ∧ 0 ≤ C_b ∧ ∀ (N : ℕ), N₁ ≤ N →
      ∀ (d : Fin N → ℝ), Monotone d → (∀ b : Fin N, |d b| ≤ B_d) →
        (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
          (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
          |d b - semicircleClassicalLocation N b.rev| ≤
            (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) →
        ∀ (u : ℝ), 0 ≤ u → u ≤ (N : ℝ) ^ (-(1 : ℝ) + ε_u) →
          (gaussianMatrixMeasure N).real {g | ¬ (
            (∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
              (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
              |eigAsc (matrixOUMix u (diagReal d) g)
                  (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) a -
                semicircleClassicalLocation N a.rev| ≤
                (N : ℝ) ^ (-(1 : ℝ) + ε_a)) ∧
            (∀ z : ℂ, |z.re| ≤ -semicircleQuantile (5 * κ' / 16) →
              z.im = (N : ℝ) ^ (-(1 : ℝ) + ε_a) →
              ‖((N : ℂ)⁻¹) * ∑ a : Fin N,
                (matrixOUMix u (diagReal d) g - z • 1)⁻¹ a a‖ ≤ C_b))} ≤
            (N : ℝ) ^ (-D_tail)) :
    ∃ N₀ : ℕ, ∃ C_A : ℝ, 1 ≤ N₀ ∧ 0 < C_A ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (d₀ d₁ : Fin N → ℝ),
        Monotone d₀ → Monotone d₁ →
        (∀ b : Fin N, |d₀ b| ≤ B_d) → (∀ b : Fin N, |d₁ b| ≤ B_d) →
        (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
          (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
          |d₀ b - semicircleClassicalLocation N b.rev| ≤
            (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) →
        (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
          (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
          d₀ b = d₁ b) →
        (N : ℝ)⁻¹ * ∑ b : Fin N, |d₀ b - d₁ b| ≤ C_W * (N : ℝ) ^ (-ε_w) →
        ∀ (u : ℝ), 0 < u → u ≤ (N : ℝ) ^ (-(1 : ℝ) + ε_u) →
          ∀ (i : Fin N),
            κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 →
            (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
            i.val + 1 + m ≤ N →
            |(∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₁) g)
                  (isHermitian_matrixOUMix u (isHermitian_diagReal d₁) g) i m)
                ∂gaussianMatrixMeasure N) -
             (∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₀) g)
                  (isHermitian_matrixOUMix u (isHermitian_diagReal d₀) g) i m)
                ∂gaussianMatrixMeasure N)| ≤
              C_A * (N : ℝ) ^ (-min (ε_w - 2 * ε_a) (D_tail - 1)) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ'_half : κ' < 1 / 2 := hκ'.2
  set q₀ : ℝ := semicircleQuantile (5 * κ' / 16)
  set q₁ : ℝ := semicircleQuantile (3 * κ' / 8)
  set q₂ : ℝ := semicircleQuantile (3 * κ' / 4)
  have hu₀ : 5 * κ' / 16 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu₁ : 3 * κ' / 8 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu₂ : 3 * κ' / 4 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq₀_lt_q₁ : q₀ < q₁ := strictMonoOn_semicircleQuantile hu₀ hu₁ (by linarith)
  have hq₁_lt_q₂ : q₁ < q₂ := strictMonoOn_semicircleQuantile hu₁ hu₂ (by linarith)
  set c_gap : ℝ := (q₂ - q₁) / 2
  have hcgap_pos : 0 < c_gap := by dsimp only [c_gap]; linarith
  obtain ⟨N1, C_b, hN1_ge1, hCb_nn, hN1⟩ := hloc
  have hε_a_pos : 0 < ε_a := by linarith only [hε_ld0, hε_lda]
  let q : ℕ := max 1 (Nat.ceil ((D_tail + 2) / (2 * ε_ld)))
  have hq_ge1 : 1 ≤ q := le_max_left _ _
  have h2qε : D_tail + 2 ≤ 2 * (q : ℝ) * ε_ld := by
    have hq_ge : (D_tail + 2) / (2 * ε_ld) ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith only [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε_ld)).mp hq_ge]
  set M_mom : ℝ := max 1 (4 * Real.exp (1 / 2) * Real.Gamma (((4 * q : ℕ) : ℝ) + 1))
  have hM_ge1 : 1 ≤ M_mom := le_max_left _ _
  set K_ld : ℝ := 3 * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M_mom + 1)) * ((4 * q : ℝ) ^ (4 * q))
  obtain ⟨N2, hN2_ge1, hN2⟩ := exists_nat_rpow_le_ot
    (C := max (16 / κ') (max (4 * (m : ℝ) / κ') K_ld)) (δ := 1) (by positivity) zero_lt_one
  obtain ⟨N3, hN3_ge1, hN3⟩ := exists_nat_rpow_le_ot
    (C := 2 / c_gap) (δ := 1 - ε_rig) (by positivity) (by linarith only [hε_rig])
  obtain ⟨N4, hN4_ge1, hN4⟩ := exists_nat_rpow_le_ot
    (C := 2 * B_d / c_gap) (δ := 1 - ε_u) (by positivity) (by linarith only [hε_u1])
  obtain ⟨N5, hN5_ge1, hN5⟩ := exists_nat_rpow_le_ot
    (C := Real.sqrt (C_b + 1)) (δ := ε_a / 2 - ε_ld) (by positivity) (by linarith only [hε_lda])
  obtain ⟨N6, hN6_ge1, hN6⟩ := exists_nat_rpow_le_ot
    (C := 2 * (C_b + 3) / θ) (δ := ε_a - ε_u) (by positivity) (by linarith only [hε_ua])
  obtain ⟨N7, hN7_ge1, hN7⟩ := exists_nat_rpow_le_ot
    (C := 2 / θ) (δ := ε_a - (ε_u / 2 + ε_ld)) (by positivity) (by linarith only [hε_ulda])
  set B_v : ℝ := 2 * B_d + 1
  have hBv_pos : 0 < B_v := by dsimp only [B_v]; linarith only [hBd]
  set C_A : ℝ :=
    L_O * (m : ℝ) * (4 * (1 + 2 * θ) * C_W / c_gap ^ 2 + 2 * B_v * ((m : ℝ) + 2) + 3) + 1
  have hCA_pos : 0 < C_A := by dsimp only [C_A]; positivity
  refine ⟨max 16 (max N1 (max N2 (max N3 (max N4 (max N5 (max N6 N7)))))), C_A,
    (by norm_num : 1 ≤ 16).trans (le_max_left _ _), hCA_pos,
    fun N hN d₀ d₁ hd₀_m hd₁_m hd₀_b hd₁_b hd₀_r hagree hL1 u hu0 hu1 i hi1 hi2 him ↦ ?_⟩
  have hN_ge16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hge1 : N1 ≤ N := by omega
  have hge2 : N2 ≤ N := by omega
  have hge3 : N3 ≤ N := by omega
  have hge4 : N4 ≤ N := by omega
  have hge5 : N5 ≤ N := by omega
  have hge6 : N6 ≤ N := by omega
  have hge7 : N7 ≤ N := by omega
  have h2_val := hN2 N hge2
  rw [Real.rpow_one] at h2_val
  have h3_val := hN3 N hge3
  have h4_val := hN4 N hge4
  have h5_val := hN5 N hge5
  have h6_val := hN6 N hge6
  have h7_val := hN7 N hge7
  have hκN : 16 ≤ κ' * (N : ℝ) := by
    have h1 : 16 / κ' ≤ (N : ℝ) := (le_max_left _ _).trans h2_val
    exact ((div_le_iff₀ hκ'_pos).mp h1).trans_eq (mul_comm _ _)
  have h4mN : 4 * (m : ℝ) ≤ κ' * (N : ℝ) := by
    have h1 : 4 * (m : ℝ) / κ' ≤ (N : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans h2_val
    exact ((div_le_iff₀ hκ'_pos).mp h1).trans_eq (mul_comm _ _)
  have hKld_le_N : K_ld ≤ (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans h2_val
  set t₁ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε_u)
  set η_a : ℝ := (N : ℝ) ^ (-(1 : ℝ) + ε_a)
  have ht₁_pos : 0 < t₁ := Real.rpow_pos_of_pos hN_pos _
  have hηa_pos : 0 < η_a := Real.rpow_pos_of_pos hN_pos _
  have hNη_eq : (N : ℝ) * η_a = (N : ℝ) ^ ε_a := by
    dsimp only [η_a]
    rw [show (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + ε_a) =
          (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + ε_a) by rw [Real.rpow_one],
      ← Real.rpow_add hN_pos]
    congr 1; ring
  have hNη_ge1 : 1 ≤ (N : ℝ) * η_a := by
    rw [hNη_eq]; exact Real.one_le_rpow hN1_real hε_a_pos.le
  have hfactor : (N : ℝ) ^ ε_ld * Real.sqrt (C_b + 1) ≤ Real.sqrt ((N : ℝ) * η_a) := by
    have hsqrt_Nη : Real.sqrt ((N : ℝ) * η_a) = (N : ℝ) ^ (ε_a / 2) := by
      rw [hNη_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    calc (N : ℝ) ^ ε_ld * Real.sqrt (C_b + 1)
        ≤ (N : ℝ) ^ ε_ld * (N : ℝ) ^ (ε_a / 2 - ε_ld) :=
          mul_le_mul_of_nonneg_left h5_val (by positivity)
      _ = (N : ℝ) ^ (ε_a / 2) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ = Real.sqrt ((N : ℝ) * η_a) := hsqrt_Nη.symm
  have hsmall : (C_b + 3) * u + Real.sqrt u * ((N : ℝ) ^ ε_ld / Real.sqrt N) ≤ θ * η_a := by
    have hCb3 : C_b + 3 ≤ (θ / 2) * (N : ℝ) ^ (ε_a - ε_u) := by
      have hmul := mul_le_mul_of_nonneg_left h6_val (by positivity : 0 ≤ θ / 2)
      rwa [show (θ / 2) * (2 * (C_b + 3) / θ) = C_b + 3 by field_simp [hθ0.ne']] at hmul
    have hsmall_1 : (C_b + 3) * u ≤ (θ / 2) * η_a := by
      calc (C_b + 3) * u
          ≤ (C_b + 3) * t₁ := mul_le_mul_of_nonneg_left hu1 (by linarith only [hCb_nn])
        _ ≤ ((θ / 2) * (N : ℝ) ^ (ε_a - ε_u)) * (N : ℝ) ^ (-(1 : ℝ) + ε_u) :=
            mul_le_mul_of_nonneg_right hCb3 ht₁_pos.le
        _ = (θ / 2) * ((N : ℝ) ^ (ε_a - ε_u) * (N : ℝ) ^ (-(1 : ℝ) + ε_u)) := by ring
        _ = (θ / 2) * η_a := by rw [← Real.rpow_add hN_pos]; dsimp only [η_a]; congr 2; ring
    have hsq_t1 : Real.sqrt t₁ * ((N : ℝ) ^ ε_ld / Real.sqrt N) =
        (N : ℝ) ^ (-(1 : ℝ) + ε_u / 2 + ε_ld) := by
      dsimp only [t₁]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le,
        mul_div_assoc', ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
      congr 1; ring
    have h1_le : 1 ≤ (θ / 2) * (N : ℝ) ^ (ε_a - (ε_u / 2 + ε_ld)) := by
      have hmul := mul_le_mul_of_nonneg_left h7_val (by positivity : 0 ≤ θ / 2)
      rwa [show (θ / 2) * (2 / θ) = 1 by field_simp [hθ0.ne']] at hmul
    have hsmall_2 : Real.sqrt u * ((N : ℝ) ^ ε_ld / Real.sqrt N) ≤ (θ / 2) * η_a := by
      calc Real.sqrt u * ((N : ℝ) ^ ε_ld / Real.sqrt N)
          ≤ Real.sqrt t₁ * ((N : ℝ) ^ ε_ld / Real.sqrt N) :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hu1) (by positivity)
        _ = 1 * (N : ℝ) ^ (-(1 : ℝ) + ε_u / 2 + ε_ld) := by rw [hsq_t1, one_mul]
        _ ≤ ((θ / 2) * (N : ℝ) ^ (ε_a - (ε_u / 2 + ε_ld))) *
              (N : ℝ) ^ (-(1 : ℝ) + ε_u / 2 + ε_ld) :=
            mul_le_mul_of_nonneg_right h1_le (by positivity)
        _ = (θ / 2) * ((N : ℝ) ^ (ε_a - (ε_u / 2 + ε_ld)) *
              (N : ℝ) ^ (-(1 : ℝ) + ε_u / 2 + ε_ld)) := by ring
        _ = (θ / 2) * η_a := by rw [← Real.rpow_add hN_pos]; dsimp only [η_a]; congr 2; ring
    linarith only [hsmall_1, hsmall_2]
  have hδrig_gap : (N : ℝ) ^ (-(1 : ℝ) + ε_rig) + B_d * u ≤ c_gap := by
    have hrig_le : (N : ℝ) ^ (-(1 : ℝ) + ε_rig) ≤ c_gap / 2 := by
      rw [show -(1 : ℝ) + ε_rig = -(1 - ε_rig) by ring, Real.rpow_neg hN_pos.le]
      have hinv := inv_anti₀ (div_pos (by norm_num) hcgap_pos) h3_val
      linarith only [hinv, inv_div (2 : ℝ) c_gap]
    have hBu_le : B_d * u ≤ c_gap / 2 := by
      have h1 : B_d * t₁ ≤ c_gap / 2 := by
        dsimp only [t₁]
        rw [show -(1 : ℝ) + ε_u = -(1 - ε_u) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
          div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
        have hmul := mul_le_mul_of_nonneg_left h4_val (by positivity : 0 ≤ c_gap / 2)
        have hdiv : (c_gap / 2) * (2 * B_d / c_gap) = B_d := by field_simp [hcgap_pos.ne']
        linarith only [hmul, hdiv]
      exact (mul_le_mul_of_nonneg_left hu1 hBd).trans h1
    linarith only [hrig_le, hBu_le]
  have hu_le_1 : u ≤ 1 := hu1.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN1_real (by linarith only [hε_u1]))
  have h1_sub_sqrt_u : 1 - Real.sqrt (1 - u) ≤ u := by
    have hle : 1 - u ≤ Real.sqrt (1 - u) := by
      have hsq : (1 - u) ^ 2 ≤ 1 - u := by nlinarith only [hu0, hu_le_1]
      calc 1 - u = Real.sqrt ((1 - u) ^ 2) := (Real.sqrt_sq (by linarith only [hu_le_1])).symm
        _ ≤ Real.sqrt (1 - u) := Real.sqrt_le_sqrt hsq
    linarith only [hle]
  -- Define interpolation `d_α = d₀ + α • v`.
  let v : Fin N → ℝ := fun b ↦ d₁ b - d₀ b
  let d_α : ℝ → Fin N → ℝ := fun α b ↦ d₀ b + α * v b
  have hv_bd : ∀ b : Fin N, |v b| ≤ B_v := fun b ↦ by
    dsimp only [v, B_v]; linarith only [abs_sub (d₁ b) (d₀ b), hd₀_b b, hd₁_b b]
  have hv_sum : ∑ b : Fin N, |v b| ≤ C_W * (N : ℝ) ^ ((1 : ℝ) - ε_w) := by
    have heq : ∑ b : Fin N, |v b| = ∑ b : Fin N, |d₀ b - d₁ b| :=
      Finset.sum_congr rfl fun b _ ↦ by dsimp only [v]; exact abs_sub_comm _ _
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left hL1 hN_pos.le
    rw [mul_inv_cancel_left₀ hN_pos.ne'] at h1
    calc ∑ b : Fin N, |d₀ b - d₁ b| ≤ (N : ℝ) * (C_W * (N : ℝ) ^ (-ε_w)) := h1
      _ = C_W * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-ε_w)) := by rw [Real.rpow_one]; ring
      _ = C_W * (N : ℝ) ^ ((1 : ℝ) - ε_w) := by rw [← Real.rpow_add hN_pos]; rfl
  -- Classical locations of `a ∈ {i, ..., i + m}` lie inside `[q₂, -q₂] ⊂ [q₀, -q₀]`.
  have hγ_a_bd : ∀ (a : Fin N), i.val ≤ a.val → a.val ≤ i.val + m →
      q₂ ≤ semicircleClassicalLocation N a.rev ∧
      semicircleClassicalLocation N a.rev ≤ -q₂ := fun a ha1 ha2 ↦ by
    have hua_lo : 3 * κ' / 4 ≤ ((a.val : ℝ) + 1 / 2) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      linarith only [hi1, (by exact_mod_cast ha1 : (i.val : ℝ) ≤ a.val), hκN]
    have hua_hi : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 - 3 * κ' / 4 := by
      rw [div_le_iff₀ hN_pos]
      linarith only [hi2, (by exact_mod_cast ha2 : (a.val : ℝ) ≤ i.val + m), h4mN, hκN]
    have hua_mem : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith only [hua_lo, hκ'_pos], by linarith only [hua_hi, hκ'_pos]⟩
    rw [semicircleClassicalLocation_rev_eq hN_pos a]
    refine ⟨strictMonoOn_semicircleQuantile.monotoneOn hu₂ hua_mem hua_lo, ?_⟩
    have hhi := strictMonoOn_semicircleQuantile.monotoneOn hua_mem
      ⟨by linarith only [hκ'_pos, hκ'_half], by linarith only [hκ'_pos]⟩ hua_hi
    rwa [semicircleQuantile_one_sub hu₂] at hhi
  have hdα_props : ∀ α ∈ Icc (0 : ℝ) 1,
      Monotone (d_α α) ∧ (∀ b : Fin N, |d_α α b| ≤ B_d) ∧
      (∀ b : Fin N, (κ' / 4) * (N : ℝ) ≤ (b.val : ℝ) + 1 →
        (b.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |d_α α b - semicircleClassicalLocation N b.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + ε_rig)) ∧
      (∀ b : Fin N, v b ≠ 0 → ∀ a : Fin N, i.val ≤ a.val → a.val ≤ i.val + m →
        c_gap ≤ |Real.sqrt (1 - u) * d_α α b - semicircleClassicalLocation N a.rev|) :=
    fun α hα ↦ outerTail_interp_properties hN_ge1 hκ' hκN hu0.le h1_sub_sqrt_u rfl
      hcgap_pos hδrig_gap hd₀_m hd₁_m hd₀_b hd₁_b hd₀_r hagree hγ_a_bd hα
  -- Push-forward setup for `deformedLDEvent` probability under `gaussianMatrixMeasure N`.
  have hW_gue := (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN_ge1).isAsymptoticWignerMatrix
  set μ := upperMarginals (TauCeti.Probability.gaussianEnsemble 2 N) (gaussianMatrixMeasure N)
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  have hmp : MeasurePreserving (upperMap (TauCeti.Probability.gaussianEnsemble 2 N))
      (gaussianMatrixMeasure N) ν :=
    measurePreserving_upperMap hW_gue
  have hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0 := integral_upperMarginals_eq_zero hW_gue
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW_gue with
    ⟨_, _, _, _, hmeas_gue, _, _, _, _, hlo_gue, hhi_gue⟩
  have hS_hi : ∀ a b : Fin N, S a b ≤ 1 / (N : ℝ) := fun a b ↦ by
    dsimp only [S, ν, μ]; rw [wignerVarianceMatrix_pi_upperMarginals hW_gue]; exact hhi_gue a b
  have hS_eq : ∀ a b : Fin N, a ≠ b → S a b = (N : ℝ)⁻¹ := fun a b hab ↦ by
    have h1 := hS_hi a b
    have h2 : 1 / (N : ℝ) ≤ S a b := by
      dsimp only [S, ν, μ]; rw [wignerVarianceMatrix_pi_upperMarginals hW_gue]
      exact hlo_gue a b hab
    rw [one_div] at h1 h2; linarith only [h1, h2]
  have hM_gue := (hasUniformMoments_def _ _ _).mp hasUniformMoments_gaussianEnsemble_two
  have hMom_ld : ∀ e : BUpIdx N,
      MemLp (fun w : ℂ ↦ w) ((4 * q : ℕ) : ℝ≥0∞) (μ e) ∧
      ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ (4 * q) ∂(μ e) ≤ M_mom := fun e ↦
    upperMarginals_memLp_and_moment hN_ge1 hmeas_gue (p := 4 * q) (M := M_mom)
      (fun a b ↦ ⟨((hM_gue (4 * q) (by omega)).2 N hN_ge1 a b).1,
        ((hM_gue (4 * q) (by omega)).2 N hN_ge1 a b).2.trans (le_max_right _ _)⟩) e
  -- Measurability & integrability of the observable along `d_α`.
  let F : ℝ → (Fin N × Fin N → ℝ) → ℝ := fun α g ↦
    O (bulkGapTuple (matrixOUMix u (diagReal (d_α α)) g)
      (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) i m)
  have hF_meas : ∀ α : ℝ, Measurable (F α) := fun α ↦ by
    have hm_eig := measurable_eigAsc_matrixOUMix hmeas_gue u (d_α α)
    have hm_tup : Measurable (fun g ↦ bulkGapTuple (matrixOUMix u (diagReal (d_α α)) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) i m) := by
      refine measurable_pi_iff.mpr fun r ↦ ?_
      have hbg : (fun g ↦ bulkGapTuple (matrixOUMix u (diagReal (d_α α)) g)
          (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) i m r) =
        fun g ↦ (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          (if h : i.val + (r.val + 1) < N then
            eigAsc (matrixOUMix u (diagReal (d_α α)) g)
                (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g)
                ⟨i.val + (r.val + 1), h⟩ -
              eigAsc (matrixOUMix u (diagReal (d_α α)) g)
                (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) i
          else 0) := rfl
      rw [hbg]; refine measurable_const.mul ?_
      by_cases hlt : i.val + (r.val + 1) < N
      · simp only [hlt, ↓reduceDIte]
        exact ((measurable_pi_apply ⟨i.val + (r.val + 1), hlt⟩).comp hm_eig).sub
          ((measurable_pi_apply i).comp hm_eig)
      · simp only [hlt, ↓reduceDIte]; exact measurable_const
    exact hO_meas.comp hm_tup
  have hF_int : ∀ α : ℝ, Integrable (F α) (gaussianMatrixMeasure N) := fun α ↦
    Integrable.of_bound (hF_meas α).aestronglyMeasurable B_O
      (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs]; exact hO_bd _)
  have hweyl_pt : ∀ α β : ℝ, ∀ g : Fin N × Fin N → ℝ,
      |F β g - F α g| ≤ (2 * B_v * L_O * (m : ℝ) * (N : ℝ)) * |β - α| := fun α β g ↦
    bulkGapTuple_lipschitz_of_diagPerturb hN_ge1 hLO hBv_pos.le hu0.le hO_lip hv_bd him g
  -- Apply local Lipschitz principle to `Φ(α) = ∫ g, F α g`.
  let Φ : ℝ → ℝ := fun α ↦ ∫ g, F α g ∂gaussianMatrixMeasure N
  have hΦ0 : Φ 0 = ∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₀) g)
      (isHermitian_matrixOUMix u (isHermitian_diagReal d₀) g) i m) ∂gaussianMatrixMeasure N :=
    integral_congr_ae (ae_of_all _ fun g ↦ congrArg O
      (bulkGapTuple_matrixOUMix_congr (by ext b; simp [d_α]) g i))
  have hΦ1 : Φ 1 = ∫ g, O (bulkGapTuple (matrixOUMix u (diagReal d₁) g)
      (isHermitian_matrixOUMix u (isHermitian_diagReal d₁) g) i m) ∂gaussianMatrixMeasure N :=
    integral_congr_ae (ae_of_all _ fun g ↦ congrArg O
      (bulkGapTuple_matrixOUMix_congr (by ext b; simp [d_α, v]) g i))
  rw [← hΦ0, ← hΦ1]
  refine abs_sub_le_of_local_lipschitz fun α hα ↦ ?_
  obtain ⟨hdα_m, hdα_b, hdα_r, hdα_gap⟩ := hdα_props α hα
  -- Construct measurable good event `G_α` at parameter `α`.
  let Bad_rig : Set (Fin N × Fin N → ℝ) := {g | ¬ (
    (∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |eigAsc (matrixOUMix u (diagReal (d_α α)) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) a -
        semicircleClassicalLocation N a.rev| ≤ η_a) ∧
    (∀ z : ℂ, |z.re| ≤ -q₀ → z.im = η_a →
      ‖((N : ℂ)⁻¹) * ∑ a : Fin N, (matrixOUMix u (diagReal (d_α α)) g - z • 1)⁻¹ a a‖ ≤ C_b))}
  have hBad_rig : (gaussianMatrixMeasure N).real Bad_rig ≤ (N : ℝ) ^ (-D_tail) :=
    hN1 N hge1 (d_α α) hdα_m hdα_b hdα_r u hu0.le hu1
  let idxFin : Fin (m + 1) → Fin N := fun k ↦ ⟨i.val + k.val, by omega⟩
  let z_pt : Fin (m + 1) → ℂ := fun k ↦ ⟨semicircleClassicalLocation N (idxFin k).rev, η_a⟩
  let Bad_ld : Fin (m + 1) → Set (Fin N × Fin N → ℝ) := fun k ↦
    upperMap (TauCeti.Probability.gaussianEnsemble 2 N) ⁻¹'
      (deformedLDEvent (d_α α) u (z_pt k) ε_ld S)ᶜ
  have hBad_ld : ∀ k : Fin (m + 1),
      (gaussianMatrixMeasure N).real (Bad_ld k) ≤ (N : ℝ) ^ (-D_tail) := fun k ↦ by
    have hmeas_ld : MeasurableSet (deformedLDEvent (d_α α) u (z_pt k) ε_ld S)ᶜ :=
      (measurableSet_deformedLDEvent (d_α α) u hηa_pos ε_ld S).compl
    have hpre : (gaussianMatrixMeasure N).real (Bad_ld k) =
        ν.real (deformedLDEvent (d_α α) u (z_pt k) ε_ld S)ᶜ := by
      dsimp only [Bad_ld]
      rw [Measure.real, Measure.real, hmp.measure_preimage hmeas_ld.nullMeasurableSet]
    rw [hpre]
    have hbd := @measureReal_deformedLDEvent_compl_le N q hN_ge1 hq_ge1 μ
      (fun e ↦ isProbabilityMeasure_upperMarginals hmeas_gue e) (d_α α) u (z_pt k) hηa_pos
      hmean (fun e ↦ (hMom_ld e).1) M_mom hM_ge1 (fun e ↦ (hMom_ld e).2) hS_hi ε_ld
      hε_ld0.le
    have hexp : (N : ℝ) * K_ld * (N : ℝ) ^ (-(2 * (q : ℝ) * ε_ld)) ≤ (N : ℝ) ^ (-D_tail) := by
      calc (N : ℝ) * K_ld * (N : ℝ) ^ (-(2 * (q : ℝ) * ε_ld))
          ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(2 * (q : ℝ) * ε_ld)) := by gcongr
        _ = (N : ℝ) ^ ((1 : ℝ) + 1 + -(2 * (q : ℝ) * ε_ld)) := by
            rw [Real.rpow_add hN_pos, Real.rpow_add hN_pos, Real.rpow_one]
        _ ≤ (N : ℝ) ^ (-D_tail) :=
            Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith only [h2qε])
    exact hbd.trans hexp
  let Bad_simp : Set (Fin N × Fin N → ℝ) := {g | ¬ StrictMono
    (eigAsc (matrixOUMix u (diagReal (d_α α)) g)
      (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g))}
  have hBad_simp_zero : (gaussianMatrixMeasure N) Bad_simp = 0 := ae_iff.mp <| by
    filter_upwards [ae_strictMono_eigAsc_smul_add_smul_gaussianEnsemble hN_ge1
      (α := Real.sqrt (1 - u)) (Real.sqrt_pos.mpr hu0) (isHermitian_diagReal (d_α α))] with g hg
    rwa [(fun {_ _} h hX hY ↦ by subst h; rfl : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ},
      X = Y → ∀ hX hY, eigAsc X hX = eigAsc Y hY) (matrixOUMix_def u (diagReal (d_α α)) g) _ _]
  let Bad_all : Set (Fin N × Fin N → ℝ) := Bad_rig ∪ Bad_simp ∪ ⋃ k : Fin (m + 1), Bad_ld k
  have hBad_all_prob : (gaussianMatrixMeasure N).real Bad_all ≤
      ((m : ℝ) + 2) * (N : ℝ) ^ (-D_tail) := by
    have h1 := measureReal_union_le (μ := gaussianMatrixMeasure N) (Bad_rig ∪ Bad_simp)
      (⋃ k : Fin (m + 1), Bad_ld k)
    have h2 := measureReal_union_le (μ := gaussianMatrixMeasure N) Bad_rig Bad_simp
    have h3 : (gaussianMatrixMeasure N).real Bad_simp = 0 := by simp [Measure.real, hBad_simp_zero]
    have h4 : (gaussianMatrixMeasure N).real (⋃ k : Fin (m + 1), Bad_ld k) ≤
        ∑ k : Fin (m + 1), (gaussianMatrixMeasure N).real (Bad_ld k) :=
      measureReal_iUnion_fintype_le _
    have h5 : ∑ k : Fin (m + 1), (gaussianMatrixMeasure N).real (Bad_ld k) ≤
        ∑ _k : Fin (m + 1), (N : ℝ) ^ (-D_tail) := Finset.sum_le_sum fun k _ ↦ hBad_ld k
    have h6 : ∑ _k : Fin (m + 1), (N : ℝ) ^ (-D_tail) = ((m : ℝ) + 1) * (N : ℝ) ^ (-D_tail) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
    linarith only [h1, h2, h3, h4, h5, h6, hBad_rig]
  let Bad_m : Set (Fin N × Fin N → ℝ) := toMeasurable (gaussianMatrixMeasure N) Bad_all
  have hBadm_meas : MeasurableSet Bad_m := measurableSet_toMeasurable _ _
  have hBadm_prob : (gaussianMatrixMeasure N).real Bad_m ≤
      ((m : ℝ) + 2) * (N : ℝ) ^ (-D_tail) := by
    have heq : (gaussianMatrixMeasure N) Bad_m = (gaussianMatrixMeasure N) Bad_all :=
      measure_toMeasurable Bad_all
    rw [Measure.real, heq]; exact hBad_all_prob
  let G_α : Set (Fin N × Fin N → ℝ) := Bad_mᶜ
  have hG_meas : MeasurableSet G_α := hBadm_meas.compl
  have hG_good : ∀ g ∈ G_α, g ∉ Bad_all := fun g hg hba ↦
    hg (subset_toMeasurable (gaussianMatrixMeasure N) Bad_all hba)
  -- Pick `r₀ > 0` by continuity of measure from above so `S_gap(r₀)` has tiny probability.
  let S_gap : ℝ → Set (Fin N × Fin N → ℝ) := fun r ↦
    G_α ∩ {g | ∃ p q : Fin N, p < q ∧
      eigAsc (matrixOUMix u (diagReal (d_α α)) g)
          (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) q -
        eigAsc (matrixOUMix u (diagReal (d_α α)) g)
          (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) p < r}
  have hSgap_meas : ∀ r : ℝ, MeasurableSet (S_gap r) := fun r ↦ by
    have hm_eig := measurable_eigAsc_matrixOUMix hmeas_gue u (d_α α)
    have heq : {g : Fin N × Fin N → ℝ | ∃ p q : Fin N, p < q ∧
        eigAsc (matrixOUMix u (diagReal (d_α α)) g)
            (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) q -
          eigAsc (matrixOUMix u (diagReal (d_α α)) g)
            (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) p < r} =
        ⋃ p : Fin N, ⋃ q : Fin N, ⋃ (_ : p < q),
          {g | eigAsc (matrixOUMix u (diagReal (d_α α)) g)
              (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) q -
            eigAsc (matrixOUMix u (diagReal (d_α α)) g)
              (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) p < r} := by
      ext g; simp
    refine hG_meas.inter ?_; rw [heq]
    refine MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_lt
        (((measurable_pi_apply q).comp hm_eig).sub ((measurable_pi_apply p).comp hm_eig))
        measurable_const
  have hSgap_inter_empty : ⋂ n : ℕ, S_gap (((n : ℝ) + 1)⁻¹) = ∅ := by
    ext g; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have hgG : g ∈ G_α := (hall 0).1
    have hsimp : StrictMono (eigAsc (matrixOUMix u (diagReal (d_α α)) g)
        (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g)) := by
      have hnb : g ∉ Bad_simp := fun hs ↦ hG_good g hgG (Or.inl (Or.inr hs))
      simpa only [Bad_simp, Set.mem_ofPred_eq, not_not] using hnb
    let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun pq ↦ pq.1 < pq.2
    by_cases hpe : pairs.Nonempty
    · let gapFn : Fin N × Fin N → ℝ := fun pq ↦
        eigAsc (matrixOUMix u (diagReal (d_α α)) g)
            (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) pq.2 -
          eigAsc (matrixOUMix u (diagReal (d_α α)) g)
            (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) pq.1
      obtain ⟨pq₀, hpq₀_mem, hpq₀_min⟩ := pairs.exists_min_image gapFn hpe
      have hmin_pos : 0 < gapFn pq₀ :=
        sub_pos.mpr (hsimp (Finset.mem_filter.mp hpq₀_mem).2)
      obtain ⟨n, hn⟩ := exists_nat_gt (gapFn pq₀)⁻¹
      have hinv_lt : ((n : ℝ) + 1)⁻¹ < gapFn pq₀ := by
        rw [inv_lt_comm₀ (by positivity) hmin_pos]; linarith only [hn]
      obtain ⟨p, q, hpq, hlt⟩ := (hall n).2
      have hge := hpq₀_min (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)
      linarith only [hlt, hinv_lt, hge]
    · obtain ⟨p, q, hpq, _⟩ := (hall 0).2
      exact hpe ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩
  have hSgap_tendsto :
      Tendsto (fun n : ℕ ↦ (gaussianMatrixMeasure N).real (S_gap (((n : ℝ) + 1)⁻¹)))
        atTop (𝓝 0) := by
    have hanti : Antitone (fun n : ℕ ↦ S_gap (((n : ℝ) + 1)⁻¹)) :=
      fun a b hab g ⟨hg, p, q, hpq, hlt⟩ ↦
        ⟨hg, p, q, hpq, lt_of_lt_of_le hlt (inv_anti₀ (by positivity) (by gcongr))⟩
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n : ℕ ↦ (hSgap_meas (((n : ℝ) + 1)⁻¹)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top (gaussianMatrixMeasure N) _⟩
    rw [hSgap_inter_empty, measure_empty] at ht
    have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using hreal
  set eps_gap : ℝ := (N : ℝ) ^ (-D_tail) / (2 * B_v * (N : ℝ) + 1)
  have heps_pos : 0 < eps_gap := by dsimp only [eps_gap]; positivity
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hSgap_tendsto) eps_gap heps_pos
  set r₀ : ℝ := ((n₀ : ℝ) + 1)⁻¹
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hSgap_prob : (gaussianMatrixMeasure N).real (S_gap r₀) * (2 * B_v * (N : ℝ)) ≤
      (N : ℝ) ^ (-D_tail) := by
    have h1 := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
    have h2 : (gaussianMatrixMeasure N).real (S_gap r₀) * (2 * B_v * (N : ℝ) + 1) ≤
        (N : ℝ) ^ (-D_tail) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * B_v * (N : ℝ) + 1)).mp h1.le
    nlinarith only [h2, measureReal_nonneg (μ := gaussianMatrixMeasure N) (s := S_gap r₀)]
  -- Choose local step size `η > 0` small enough for first-order perturbation on `G_α \ S_gap r₀`.
  set η : ℝ := min (r₀ / (4 * B_v)) (r₀ * (N : ℝ) ^ (-D_tail) / (16 * B_v ^ 2))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, hη_pos, fun β hβ hdist ↦ ?_⟩
  -- Pointwise derivative bound on the good well-separated set `G_sep = G_α \ S_gap r₀`.
  let G_sep : Set (Fin N × Fin N → ℝ) := G_α \ S_gap r₀
  have hgood_pt : ∀ g ∈ G_sep,
      |F β g - F α g| ≤
        (2 * L_O * (m : ℝ) *
          ((2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (2 * ε_a - ε_w) +
            (N : ℝ) ^ (1 - D_tail))) * |β - α| := by
    intro g ⟨hgG, hg_not_gap⟩
    have hnot_rig : g ∉ Bad_rig := fun hr ↦ hG_good g hgG (Or.inl (Or.inl hr))
    simp only [Bad_rig, Set.mem_ofPred_eq, not_not] at hnot_rig
    obtain ⟨hrig_g, hm_g⟩ := hnot_rig
    have hgap_g : ∀ p q : Fin N, p < q →
        r₀ ≤ eigAsc (matrixOUMix u (diagReal (d_α α)) g)
            (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) q -
          eigAsc (matrixOUMix u (diagReal (d_α α)) g)
            (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) p := by
      intro p q hpq; by_contra hlt; push Not at hlt; exact hg_not_gap ⟨hgG, p, q, hpq, hlt⟩
    have hd_eq : (fun b ↦ d_α α b + (β - α) * v b) = d_α β := by
      ext b; dsimp only [d_α]; ring
    have hlam_k : ∀ k : Fin (m + 1),
        |eigAsc (matrixOUMix u (diagReal (d_α β)) g)
            (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α β)) g) (idxFin k) -
         eigAsc (matrixOUMix u (diagReal (d_α α)) g)
            (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) (idxFin k)| ≤
          ((2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w) +
            (N : ℝ) ^ (-D_tail)) * |β - α| := by
      intro k
      set a := idxFin k
      have ha1 : i.val ≤ a.val := Nat.le_add_right _ _
      have ha2 : a.val ≤ i.val + m := by dsimp only [a, idxFin]; omega
      have hdist1 : B_v * |β - α| ≤ r₀ / 4 := by
        have h3 := mul_le_mul_of_nonneg_left (hdist.trans (min_le_left _ _)) hBv_pos.le
        rwa [show B_v * (r₀ / (4 * B_v)) = r₀ / 4 by field_simp [hBv_pos.ne']] at h3
      have hdist2 : 16 * B_v ^ 2 * |β - α| ≤ r₀ * (N : ℝ) ^ (-D_tail) := by
        have h3 := mul_le_mul_of_nonneg_left (hdist.trans (min_le_right _ _))
          (by positivity : 0 ≤ 16 * B_v ^ 2)
        rwa [show 16 * B_v ^ 2 * (r₀ * (N : ℝ) ^ (-D_tail) / (16 * B_v ^ 2)) =
            r₀ * (N : ℝ) ^ (-D_tail) by field_simp [hBv_pos.ne']] at h3
      have hLD_k : upperMap (TauCeti.Probability.gaussianEnsemble 2 N) g ∈
          deformedLDEvent (d_α α) u (z_pt k) ε_ld S := by
        have hnb : g ∉ Bad_ld k := fun hbk ↦
          hG_good g hgG (Or.inr (Set.mem_iUnion.mpr ⟨k, hbk⟩))
        simpa only [Bad_ld, Set.mem_preimage, Set.mem_compl_iff, not_not] using hnb
      have ha_lo : (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 := by
        linarith only [hi1, (by exact_mod_cast ha1 : (i.val : ℝ) ≤ a.val), hκN]
      have ha_hi : (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
        linarith only [hi2, (by exact_mod_cast ha2 : (a.val : ℝ) ≤ i.val + m), h4mN, hκN]
      have hzk_re : |(z_pt k).re| ≤ -q₀ := by
        have hγa := hγ_a_bd a ha1 ha2
        dsimp only [z_pt, a]
        exact abs_le.mpr ⟨by linarith only [hγa.1, hq₀_lt_q₁, hq₁_lt_q₂],
          by linarith only [hγa.2, hq₀_lt_q₁, hq₁_lt_q₂]⟩
      have hm_zk : ‖((N : ℂ)⁻¹) * ∑ c : Fin N,
          (deformedMat (d_α α) u
            (upperMap (TauCeti.Probability.gaussianEnsemble 2 N) g) - z_pt k • 1)⁻¹ c c‖ ≤
            C_b := by
        rw [deformedMat_upperMap_eq]; exact hm_g (z_pt k) hzk_re rfl
      have hres := abs_eigAsc_sub_le_of_outer_tail hN_ge1 hu0.le hr₀_pos hηa_pos hNη_ge1
        hθ0.le hθ4 hcgap_pos hBv_pos.le hfactor hsmall hS_eq hv_bd hdist1 hdist2 hgap_g
        (hrig_g a ha_lo ha_hi) (fun b hvb ↦ hdα_gap b hvb a ha1 ha2) hLD_k hm_zk
      rw [eigAsc_matrixOUMix_congr hd_eq g a] at hres
      have hpow_eq : η_a ^ 2 * (N : ℝ) ^ ((1 : ℝ) - ε_w) =
          (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w) := by
        dsimp only [η_a]
        rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le,
          ← Real.rpow_add hN_pos]
        congr 1; push_cast; ring
      have hlin_bd :
          2 * (1 + 2 * θ) * η_a ^ 2 * (∑ b : Fin N, |v b|) / c_gap ^ 2 ≤
            (2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w) := by
        calc 2 * (1 + 2 * θ) * η_a ^ 2 * (∑ b : Fin N, |v b|) / c_gap ^ 2
            ≤ 2 * (1 + 2 * θ) * η_a ^ 2 * (C_W * (N : ℝ) ^ ((1 : ℝ) - ε_w)) / c_gap ^ 2 := by
              gcongr
          _ = (2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w) := by
              rw [← hpow_eq]; ring
      exact hres.trans (mul_le_mul_of_nonneg_right (add_le_add hlin_bd le_rfl) (abs_nonneg _))
    have hbd := abs_sub_bulkGapTuple_le_of_eig_diff hN_ge1 hLO hO_lip
      (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α β)) g)
      (isHermitian_matrixOUMix u (isHermitian_diagReal (d_α α)) g) him hlam_k
    have hNpow1 : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w) = (N : ℝ) ^ (2 * ε_a - ε_w) := by
      rw [show (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w) =
            (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w) by rw [Real.rpow_one],
        ← Real.rpow_add hN_pos]
      congr 1; ring
    have hNpow2 : (N : ℝ) * (N : ℝ) ^ (-D_tail) = (N : ℝ) ^ (1 - D_tail) := by
      rw [show (N : ℝ) * (N : ℝ) ^ (-D_tail) =
            (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-D_tail) by rw [Real.rpow_one],
        ← Real.rpow_add hN_pos]
      rfl
    calc |F β g - F α g|
        ≤ 2 * L_O * (m : ℝ) * ((N : ℝ) * (((2 * (1 + 2 * θ) * C_W / c_gap ^ 2) *
            (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w) + (N : ℝ) ^ (-D_tail)) * |β - α|)) := hbd
      _ = (2 * L_O * (m : ℝ) *
            ((2 * (1 + 2 * θ) * C_W / c_gap ^ 2) *
              ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 2 * ε_a - ε_w)) +
              (N : ℝ) * (N : ℝ) ^ (-D_tail))) * |β - α| := by ring
      _ = (2 * L_O * (m : ℝ) *
            ((2 * (1 + 2 * θ) * C_W / c_gap ^ 2) * (N : ℝ) ^ (2 * ε_a - ε_w) +
              (N : ℝ) ^ (1 - D_tail))) * |β - α| := by rw [hNpow1, hNpow2]
  exact abs_integral_sub_le_of_event_split hN_ge1 (hF_int β) (hF_int α) hBadm_meas (hSgap_meas r₀)
    (fun g hg ↦ hg.1) hLO hCW hcgap_pos hBv_pos.le hθ0.le
    (by dsimp only [C_A]; linarith) hSgap_prob hBadm_prob hgood_pt (hweyl_pt α β)

end OuterTailComparison

end PaperLib.Probability.RandomMatrixUniversality

end
