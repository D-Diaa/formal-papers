module

public import PaperLib.Probability.RandomMatrixUniversality.DeformedGueSchur

import PaperLib.Probability.RandomMatrixUniversality.BeyEdgeBound

/-!
# Linear-Grid Schur Bootstrap and Spectral Bound for Deformed GUE

This module proves the uniform short-time Stieltjes transform comparison and spectral radius
bound for deformed GUE matrices `M = √(1 - u) D + √u G` (`0 ≤ u ≤ N ^ (-1 + 1 / 80)`):

1. **Diagonal Schur perturbation** (`norm_inv_sub_diag_le`, `deformed_stieltjes_step`).
2. **Loewner-sandwich spectral radius bound** (`abs_eigAsc_matrixOUMix_le_of_gue_bd`).
3. **Uniform linear-grid Schur bootstrap** (`deformed_gue_stieltjes_uniform`): simultaneously gives
   `|eigAsc M i| ≤ 7 / 2` and `‖m_M(z) - diagStieltjes d_u z‖ ≤ C_st * t₁ / z.im` (with
   `‖m_M(z)‖ ≤ 2 C_κ`) across all three Helffer--Sjöstrand regions down to
   `r₀ = N ^ (-1 + 1 / 50)` outside probability `≤ N ^ (-D)`.
-/

open Complex Filter Function MeasureTheory Matrix PaperLib.Probability ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix NNReal Topology

public section

noncomputable section

namespace ProbabilityTheory

private lemma exists_nat_rpow_le_db {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

/-! ### Section 1: Diagonal Schur perturbation and single-point step -/

section DeformedSchurBootstrap

/-- **One-line diagonal Schur perturbation**: if `r⁻¹ = a - z + Δ` with real `a`, `0 < z.im`, and
`‖Δ‖ ≤ z.im / 4`, then `‖r - (a - z)⁻¹‖ ≤ (2 * ‖Δ‖ / z.im) * ((a - z)⁻¹).im`. -/
theorem norm_inv_sub_diag_le {a : ℝ} {z r Δ : ℂ} (hz : 0 < z.im)
    (hinv : r⁻¹ = (a : ℂ) - z + Δ) (hΔ : ‖Δ‖ ≤ z.im / 4) :
    ‖r - ((a : ℂ) - z)⁻¹‖ ≤ (2 * ‖Δ‖ / z.im) * (((a : ℂ) - z)⁻¹).im := by
  have haz_im : z.im ≤ ‖(a : ℂ) - z‖ := by
    have h := Complex.abs_im_le_norm ((a : ℂ) - z)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at h
    exact h
  have haz_ne : (a : ℂ) - z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at haz_im; linarith
  have hden_ge : (3 / 4 : ℝ) * ‖(a : ℂ) - z‖ ≤ ‖(a : ℂ) - z + Δ‖ := by
    have htri : ‖(a : ℂ) - z‖ ≤ ‖(a : ℂ) - z + Δ‖ + ‖Δ‖ := by
      have heq : (a : ℂ) - z = ((a : ℂ) - z + Δ) + (-Δ) := by ring
      calc ‖(a : ℂ) - z‖ = ‖((a : ℂ) - z + Δ) + (-Δ)‖ := congrArg norm heq
        _ ≤ ‖(a : ℂ) - z + Δ‖ + ‖-Δ‖ := norm_add_le _ _
        _ = ‖(a : ℂ) - z + Δ‖ + ‖Δ‖ := by rw [norm_neg]
    linarith
  have hden_ne : (a : ℂ) - z + Δ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_ge
    have : 0 < ‖(a : ℂ) - z‖ := norm_pos_iff.mpr haz_ne
    linarith
  have hr_eq : r = ((a : ℂ) - z + Δ)⁻¹ := by rw [← inv_inv r, hinv]
  have hsub : r - ((a : ℂ) - z)⁻¹ = -Δ / (((a : ℂ) - z + Δ) * ((a : ℂ) - z)) := by
    rw [hr_eq]; field_simp [hden_ne, haz_ne]; ring
  rw [hsub, norm_div, norm_neg, norm_mul]
  have hden_pos : 0 < (3 / 4 : ℝ) * ‖(a : ℂ) - z‖ * ‖(a : ℂ) - z‖ := by
    have : 0 < ‖(a : ℂ) - z‖ := norm_pos_iff.mpr haz_ne
    positivity
  have hnorm_ne : ‖(a : ℂ) - z‖ ≠ 0 := norm_ne_zero_iff.mpr haz_ne
  calc ‖Δ‖ / (‖(a : ℂ) - z + Δ‖ * ‖(a : ℂ) - z‖)
      ≤ ‖Δ‖ / ((3 / 4 : ℝ) * ‖(a : ℂ) - z‖ * ‖(a : ℂ) - z‖) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hden_pos
          (mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _))
    _ = ((4 / 3 : ℝ) * ‖Δ‖ / z.im) * (z.im / ((a - z.re) ^ 2 + z.im ^ 2)) := by
        rw [← norm_real_sub_sq]; field_simp [hz.ne', hnorm_ne]
    _ = ((4 / 3 : ℝ) * ‖Δ‖ / z.im) * (((a : ℂ) - z)⁻¹).im := by rw [im_inv_real_sub a z]
    _ ≤ (2 * ‖Δ‖ / z.im) * (((a : ℂ) - z)⁻¹).im := by
        have him_nn : 0 ≤ (((a : ℂ) - z)⁻¹).im := by rw [im_inv_real_sub a z]; positivity
        refine mul_le_mul_of_nonneg_right ?_ him_nn
        exact div_le_div_of_nonneg_right (by linarith [norm_nonneg Δ]) hz.le

/-- Single-point Schur deduction for `deformedMat`: if `x ∈ deformedLDEvent`, `‖m_M(z)‖ ≤ 3 C_κ`,
and `t₁` is sufficiently small relative to `z.im`, then
`‖m_M(z) - diagStieltjes d_u z‖ ≤ 2 * (3 * C_κ + 4) * C_κ * t₁ / z.im`. -/
theorem deformed_stieltjes_step {N : ℕ} (hN : 1 ≤ N)
    {d : Fin N → ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80))
    {z : ℂ} (hz_lo : (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) ≤ z.im)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS_eq : ∀ i a : Fin N, i ≠ a → S i a = (N : ℝ)⁻¹)
    {C_κ : ℝ} (hC_ge2 : 2 ≤ C_κ)
    (hdu_im : (diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z).im ≤ C_κ)
    (hN_sqrt : Real.sqrt (3 * C_κ + 1) ≤ (N : ℝ) ^ ((3 : ℝ) / 400))
    (hN_small : (3 * C_κ + 4) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) ≤ z.im / 4)
    {x : BUpIdx N → ℂ} (hLD : x ∈ deformedLDEvent d u z (1 / 400) S)
    (hm_bd : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (deformedMat d u x - z • 1)⁻¹ i i‖ ≤ 3 * C_κ) :
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (deformedMat d u x - z • 1)⁻¹ i i -
        diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z‖ ≤
      2 * (3 * C_κ + 4) * C_κ * (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) / z.im := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set t₁ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 80)
  set r₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 50)
  have ht₁_pos : 0 < t₁ := Real.rpow_pos_of_pos hN_pos _
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hN_pos _
  have hz_pos : 0 < z.im := lt_of_lt_of_le hr₀_pos hz_lo
  set M := deformedMat d u x
  have hM : M.IsHermitian := isHermitian_deformedMat d u x
  set G := hermMatrixOfUpper x
  set d_u : Fin N → ℝ := fun i ↦ Real.sqrt (1 - u) * d i
  set mM : ℂ := ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i
  have hNr₀_ge1 : (1 : ℝ) ≤ (N : ℝ) * r₀ := by
    dsimp only [r₀]
    have hmul : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) = (N : ℝ) ^ ((1 : ℝ) / 50) := by
      rw [show (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) =
            (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) by rw [Real.rpow_one],
        ← Real.rpow_add hN_pos]
      congr 1; norm_num
    rw [hmul]; exact Real.one_le_rpow hN1_real (by norm_num)
  have hNz_ge1 : (1 : ℝ) ≤ (N : ℝ) * z.im :=
    hNr₀_ge1.trans (mul_le_mul_of_nonneg_left hz_lo hN_pos.le)
  have hR0_all (a : Fin N) : bMinRes M ∅ z a a = (M - z • 1)⁻¹ a a := by
    rw [bMinRes_empty]
  have hentry_diag (i : Fin N) :
      ‖(M - z • 1)⁻¹ i i - ((d_u i : ℂ) - z)⁻¹‖ ≤
        (2 * ((3 * C_κ + 4) * t₁) / z.im) * (((d_u i : ℂ) - z)⁻¹).im := by
    have hschur := inv_minorRes_self_eq hM ∅ hz_pos (Finset.notMem_empty i)
    rw [hR0_all i] at hschur
    have hfilt : Finset.univ.filter (fun k : Fin N ↦ k ∉ insert i (∅ : Finset (Fin N))) =
        Finset.univ.erase i := by ext k; simp
    have hins : insert i (∅ : Finset (Fin N)) = {i} := rfl
    rw [hfilt, hins] at hschur
    have hM_ii : M i i = (d_u i : ℂ) + ((Real.sqrt u : ℝ) : ℂ) * G i i := by
      simp [M, d_u, G, deformedMat_def, diagReal_apply]
    have hM_off {a b : Fin N} (hab : a ≠ b) : M a b = ((Real.sqrt u : ℝ) : ℂ) * G a b := by
      simp [M, G, deformedMat_def, diagReal_apply, hab]
    have hprod_off {a b : Fin N} (ha : a ∈ Finset.univ.erase i) (hb : b ∈ Finset.univ.erase i) :
        M i a * bMinRes M {i} z a b * M b i =
          (u : ℂ) * (G i a * bMinRes M {i} z a b * G b i) := by
      rw [hM_off (Finset.ne_of_mem_erase ha).symm, hM_off (Finset.ne_of_mem_erase hb)]
      have hsq : ((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ) = (u : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu0]
      calc ((Real.sqrt u : ℝ) : ℂ) * G i a * bMinRes M {i} z a b *
              (((Real.sqrt u : ℝ) : ℂ) * G b i)
          = (((Real.sqrt u : ℝ) : ℂ) * ((Real.sqrt u : ℝ) : ℂ)) *
              (G i a * bMinRes M {i} z a b * G b i) := by ring
        _ = (u : ℂ) * (G i a * bMinRes M {i} z a b * G b i) := by rw [hsq]
    have hsplit_sum :
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          M i a * bMinRes M {i} z a b * M b i =
        (u : ℂ) * (∑ a ∈ Finset.univ.erase i,
            ((‖G i a‖ ^ 2 : ℝ) : ℂ) * bMinRes M {i} z a a +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            G i a * bMinRes M {i} z a b * G b i) := by
      have h1 : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            M i a * bMinRes M {i} z a b * M b i =
          (u : ℂ) * ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            G i a * bMinRes M {i} z a b * G b i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb ↦ hprod_off ha hb
      rw [h1]; congr 1; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.add_sum_erase _ _ ha]; congr 1
      have hstar : G a i = (starRingEnd ℂ) (G i a) :=
        ((isHermitian_hermMatrixOfUpper x).apply a i).symm
      rw [hstar]
      calc G i a * bMinRes M {i} z a a * (starRingEnd ℂ) (G i a)
          = (G i a * (starRingEnd ℂ) (G i a)) * bMinRes M {i} z a a := by ring
        _ = ((‖G i a‖ ^ 2 : ℝ) : ℂ) * bMinRes M {i} z a a := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hdiag_split :
        ∑ a ∈ Finset.univ.erase i, ((‖G i a‖ ^ 2 : ℝ) : ℂ) * bMinRes M {i} z a a =
        ((N : ℂ)⁻¹) * (∑ a : Fin N, bMinRes M {i} z a a) +
        ∑ a ∈ Finset.univ.erase i, ((‖G i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes M {i} z a a := by
      have htr : ∑ a : Fin N, bMinRes M {i} z a a =
          ∑ a ∈ Finset.univ.erase i, bMinRes M {i} z a a := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          minorRes_apply_of_mem_left M {i} z (Finset.mem_singleton_self i), zero_add]
      rw [htr, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hS_eq i a (Finset.ne_of_mem_erase ha).symm, Complex.ofReal_sub, Complex.ofReal_inv,
        Complex.ofReal_natCast]; ring
    set T1 : ℂ := -(u : ℂ) * mM
    set T2 : ℂ := (u : ℂ) * (mM - ((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a)
    set T3 : ℂ := ((Real.sqrt u : ℝ) : ℂ) * G i i
    set T4 : ℂ := -(u : ℂ) * ∑ a ∈ Finset.univ.erase i,
        ((‖G i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes M {i} z a a
    set T5 : ℂ := -(u : ℂ) * ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        G i a * bMinRes M {i} z a b * G b i
    set Δ : ℂ := T1 + T2 + T3 + T4 + T5
    have hinv_eq : ((M - z • 1)⁻¹ i i)⁻¹ = (d_u i : ℂ) - z + Δ := by
      rw [hschur, hM_ii, hsplit_sum, hdiag_split]; dsimp only [Δ, T1, T2, T3, T4, T5]; ring
    have hT1 : ‖T1‖ ≤ 3 * C_κ * t₁ := by
      dsimp only [T1]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      linarith [mul_le_mul hu1 hm_bd (norm_nonneg _) ht₁_pos.le]
    have htr_diff : ‖mM - ((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a‖ ≤
        ((N : ℝ) * z.im)⁻¹ := by
      have hm_eq : ((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M ∅ z a a = mM := by
        dsimp only [mM]; congr 1; exact Finset.sum_congr rfl fun a _ ↦ hR0_all a
      have hmul : ‖mM - ((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a‖ =
          (N : ℝ)⁻¹ * ‖∑ a : Fin N, bMinRes M ∅ z a a - ∑ a : Fin N, bMinRes M {i} z a a‖ := by
        rw [← hm_eq, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
      rw [hmul, mul_inv]
      have h1' :
          ‖∑ a : Fin N, bMinRes M ∅ z a a - ∑ a : Fin N, bMinRes M {i} z a a‖ ≤ z.im⁻¹ := by
        have := norm_minorRes_trace_sub_insert_le hM ∅ hz_pos (Finset.notMem_empty i)
        simpa only [hins, ← Finset.sum_sub_distrib] using this
      exact mul_le_mul_of_nonneg_left h1' (by positivity)
    have hT2 : ‖T2‖ ≤ t₁ := by
      dsimp only [T2]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      calc u * ‖mM - ((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a‖
          ≤ t₁ * 1 := mul_le_mul hu1 (htr_diff.trans (inv_le_one_of_one_le₀ hNz_ge1))
            (norm_nonneg _) ht₁_pos.le
        _ = t₁ := mul_one _
    have hT3 : ‖T3‖ ≤ t₁ := by
      dsimp only [T3]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt u * ‖G i i‖
          ≤ Real.sqrt t₁ * ((N : ℝ) ^ ((1 : ℝ) / 400) / Real.sqrt N) :=
            mul_le_mul (Real.sqrt_le_sqrt hu1) (hLD i).1 (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = (N : ℝ) ^ (-(1 : ℝ) + 7 / 800) := by
            dsimp only [t₁]
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_sub hN_pos, ← Real.rpow_add hN_pos]
            congr 1; norm_num
        _ ≤ t₁ := Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
    have hfrob_le :
        (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          ‖bMinRes M {i} z a b‖ ^ 2) ≤
        Real.sqrt (3 * C_κ + 1) / Real.sqrt ((N : ℝ) * z.im) := by
      have hsq_id : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            ‖bMinRes M {i} z a b‖ ^ 2 ≤
          z.im⁻¹ * ∑ a : Fin N, (bMinRes M {i} z a a).im := by
        have h1 : ∀ a ∈ Finset.univ.erase i,
            ∑ b ∈ Finset.univ.erase i, ‖bMinRes M {i} z a b‖ ^ 2 ≤
              (bMinRes M {i} z a a).im / z.im := fun a _ ↦ by
          have hs := sum_norm_minorRes_sq hM {i} hz_pos a
          have hsub : ∑ b ∈ Finset.univ.erase i, ‖bMinRes M {i} z a b‖ ^ 2 ≤
              ∑ b : Fin N, ‖bMinRes M {i} z a b‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          linarith only [hs, hsub]
        calc ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, ‖bMinRes M {i} z a b‖ ^ 2
            ≤ ∑ a ∈ Finset.univ.erase i, ((bMinRes M {i} z a a).im / z.im) := Finset.sum_le_sum h1
          _ = z.im⁻¹ * ∑ a ∈ Finset.univ.erase i, (bMinRes M {i} z a a).im := by
              simp_rw [div_eq_inv_mul, ← Finset.mul_sum]
          _ = z.im⁻¹ * ∑ a : Fin N, (bMinRes M {i} z a a).im := by
              congr 1
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
                minorRes_apply_of_mem_left M {i} z (Finset.mem_singleton_self i),
                Complex.zero_im, zero_add]
      have him_avg_le : (N : ℝ)⁻¹ * ∑ a : Fin N, (bMinRes M {i} z a a).im ≤ 3 * C_κ + 1 := by
        have heq : (N : ℝ)⁻¹ * ∑ a : Fin N, (bMinRes M {i} z a a).im =
            (((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a).im := by
          rw [Complex.mul_im, Complex.im_sum]
          have hre : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
          have him0 : ((N : ℂ)⁻¹).im = 0 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
          rw [hre, him0, zero_mul, add_zero]
        rw [heq]
        have htri : ‖((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a‖ ≤ 3 * C_κ + 1 := by
          have h1 : ‖((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a‖ ≤
              ‖mM‖ + ‖mM - ((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a‖ := by
            have hsub : ((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a =
                mM - (mM - ((N : ℂ)⁻¹) * ∑ a : Fin N, bMinRes M {i} z a a) := by ring
            conv_lhs => rw [hsub]
            exact norm_sub_le _ _
          linarith [inv_le_one_of_one_le₀ hNz_ge1]
        exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans htri
      have htot_sq : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            ‖bMinRes M {i} z a b‖ ^ 2 ≤ (N : ℝ) * (3 * C_κ + 1) / z.im := by
        have hsum_le : ∑ a : Fin N, (bMinRes M {i} z a a).im ≤ (N : ℝ) * (3 * C_κ + 1) := by
          have := mul_le_mul_of_nonneg_left him_avg_le hN_pos.le
          rwa [mul_inv_cancel_left₀ hN_pos.ne'] at this
        calc _ ≤ z.im⁻¹ * ∑ a : Fin N, (bMinRes M {i} z a a).im := hsq_id
          _ ≤ z.im⁻¹ * ((N : ℝ) * (3 * C_κ + 1)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (N : ℝ) * (3 * C_κ + 1) / z.im := by ring
      calc (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
              ‖bMinRes M {i} z a b‖ ^ 2)
          ≤ (N : ℝ)⁻¹ * Real.sqrt ((N : ℝ) * (3 * C_κ + 1) / z.im) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot_sq) (by positivity)
        _ = Real.sqrt (3 * C_κ + 1) / Real.sqrt ((N : ℝ) * z.im) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul hN_pos.le, Real.sqrt_mul hN_pos.le]
            have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
            have hsqz_ne : Real.sqrt z.im ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
            field_simp [hN_pos.ne', hsqN_ne, hsqz_ne]
            rw [Real.sq_sqrt hN_pos.le]
    have hfactor_le1 : (N : ℝ) ^ ((1 : ℝ) / 400) *
        (Real.sqrt (3 * C_κ + 1) / Real.sqrt ((N : ℝ) * z.im)) ≤ 1 := by
      have hden_ge : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ Real.sqrt ((N : ℝ) * z.im) := by
        have h1 : (N : ℝ) ^ ((1 : ℝ) / 50) ≤ (N : ℝ) * z.im := by
          have hmul : (N : ℝ) * r₀ = (N : ℝ) ^ ((1 : ℝ) / 50) := by
            dsimp only [r₀]
            rw [show (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) =
                  (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) by rw [Real.rpow_one],
              ← Real.rpow_add hN_pos]
            congr 1; norm_num
          rw [← hmul]; exact mul_le_mul_of_nonneg_left hz_lo hN_pos.le
        calc (N : ℝ) ^ ((1 : ℝ) / 100) = Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 50)) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
          _ ≤ Real.sqrt ((N : ℝ) * z.im) := Real.sqrt_le_sqrt h1
      have hnum_le : (N : ℝ) ^ ((1 : ℝ) / 400) * Real.sqrt (3 * C_κ + 1) ≤
          (N : ℝ) ^ ((1 : ℝ) / 100) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 400) * Real.sqrt (3 * C_κ + 1)
            ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ ((3 : ℝ) / 400) :=
              mul_le_mul_of_nonneg_left hN_sqrt (by positivity)
          _ = (N : ℝ) ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [mul_div_assoc', div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact hnum_le.trans hden_ge
    have hT4 : ‖T4‖ ≤ t₁ := by
      dsimp only [T4]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      have hsum_le : ∑ a ∈ Finset.univ.erase i, ‖bMinRes M {i} z a a‖ ^ 2 ≤
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, ‖bMinRes M {i} z a b‖ ^ 2 :=
        Finset.sum_le_sum fun a ha ↦
          Finset.single_le_sum (f := fun b ↦ ‖bMinRes M {i} z a b‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) ha
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ)⁻¹ *
            Real.sqrt (∑ a ∈ Finset.univ.erase i, ‖bMinRes M {i} z a a‖ ^ 2) ≤ 1 := by
        calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * ((N : ℝ)⁻¹ *
                Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
                  ‖bMinRes M {i} z a b‖ ^ 2)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity))
                (by positivity)
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) *
                (Real.sqrt (3 * C_κ + 1) / Real.sqrt ((N : ℝ) * z.im)) :=
              mul_le_mul_of_nonneg_left hfrob_le (by positivity)
          _ ≤ 1 := hfactor_le1
      calc u * ‖∑ a ∈ Finset.univ.erase i,
              ((‖G i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes M {i} z a a‖
          ≤ t₁ * 1 := mul_le_mul hu1 ((hLD i).2.1.trans h2) (norm_nonneg _) ht₁_pos.le
        _ = t₁ := mul_one _
    have hT5 : ‖T5‖ ≤ t₁ := by
      dsimp only [T5]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      have hsum_le : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            ‖bMinRes M {i} z a b‖ ^ 2 ≤
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, ‖bMinRes M {i} z a b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
      have h2 : (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ)⁻¹ *
            Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
              ‖bMinRes M {i} z a b‖ ^ 2) ≤ 1 := by
        calc _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * ((N : ℝ)⁻¹ *
                Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
                  ‖bMinRes M {i} z a b‖ ^ 2)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_le) (by positivity))
                (by positivity)
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) *
                (Real.sqrt (3 * C_κ + 1) / Real.sqrt ((N : ℝ) * z.im)) :=
              mul_le_mul_of_nonneg_left hfrob_le (by positivity)
          _ ≤ 1 := hfactor_le1
      calc u * ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
              G i a * bMinRes M {i} z a b * G b i‖
          ≤ t₁ * 1 := mul_le_mul hu1 ((hLD i).2.2.trans h2) (norm_nonneg _) ht₁_pos.le
        _ = t₁ := mul_one _
    have hΔ_le : ‖Δ‖ ≤ (3 * C_κ + 4) * t₁ := by
      dsimp only [Δ]
      have h1 := norm_add_le (T1 + T2 + T3 + T4) T5
      have h2 := norm_add_le (T1 + T2 + T3) T4
      have h3 := norm_add_le (T1 + T2) T3
      have h4 := norm_add_le T1 T2
      linarith
    have hstep := norm_inv_sub_diag_le hz_pos hinv_eq (hΔ_le.trans hN_small)
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact div_le_div_of_nonneg_right (by linarith) hz_pos.le
    · rw [im_inv_real_sub (d_u i) z]; positivity
  have him_sum : (N : ℝ)⁻¹ * ∑ i : Fin N, (((d_u i : ℂ) - z)⁻¹).im = (diagStieltjes d_u z).im := by
    rw [diagStieltjes_def, Complex.mul_im, Complex.im_sum]
    have hre : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have him0 : ((N : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    rw [hre, him0, zero_mul, add_zero]
  rw [show mM - diagStieltjes d_u z =
      ((N : ℂ)⁻¹) * ∑ i : Fin N, ((M - z • 1)⁻¹ i i - ((d_u i : ℂ) - z)⁻¹) by
        dsimp only [mM]; rw [diagStieltjes_def, ← mul_sub, Finset.sum_sub_distrib],
    norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((M - z • 1)⁻¹ i i - ((d_u i : ℂ) - z)⁻¹)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(M - z • 1)⁻¹ i i - ((d_u i : ℂ) - z)⁻¹‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
          ((2 * ((3 * C_κ + 4) * t₁) / z.im) * (((d_u i : ℂ) - z)⁻¹).im) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hentry_diag i) (by positivity)
    _ = (2 * ((3 * C_κ + 4) * t₁) / z.im) * (diagStieltjes d_u z).im := by
        rw [← Finset.mul_sum, ← him_sum]; ring
    _ ≤ (2 * ((3 * C_κ + 4) * t₁) / z.im) * C_κ :=
        mul_le_mul_of_nonneg_left hdu_im (by positivity)
    _ = 2 * (3 * C_κ + 4) * C_κ * t₁ / z.im := by ring

end DeformedSchurBootstrap

/-! ### Section 2: Loewner-sandwich spectral radius bound and uniform grid bootstrap -/

section DeformedBootstrapMain

/-- **Loewner-sandwich spectral radius bound** for `matrixOUMix u (diagReal d) g`:
if `|d i| ≤ 3` and every eigenvalue of `gaussianEnsemble 2 N g` has magnitude `≤ 3`,
then every eigenvalue of `matrixOUMix u (diagReal d) g` has magnitude `≤ 3 + 3 * √u`. -/
theorem abs_eigAsc_matrixOUMix_le_of_gue_bd {N : ℕ} {d : Fin N → ℝ}
    (hd_bd : ∀ i : Fin N, |d i| ≤ 3) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {g : Fin N × Fin N → ℝ}
    (hG_bd : ∀ j : Fin (Fintype.card (Fin N)),
      |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ j| ≤ 3) (k : Fin N) :
    |eigAsc (matrixOUMix u (diagReal d) g)
      (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) k| ≤ 3 + 3 * Real.sqrt u := by
  have _ := hu1
  set G := gaussianEnsemble 2 N g
  have hG : G.IsHermitian := isHermitian_gaussianEnsemble 2 N g
  set M := matrixOUMix u (diagReal d) g
  have hM : M.IsHermitian := isHermitian_matrixOUMix u (isHermitian_diagReal d) g
  set U : Matrix (Fin N) (Fin N) ℂ := (hG.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.2
  have hG_spec : G = U * Matrix.diagonal (fun j : Fin N ↦ (hG.eigenvalues j : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hG.spectral_theorem
  have heig_bd : ∀ j : Fin N, |hG.eigenvalues j| ≤ 3 := fun j ↦ by
    have heq : hG.eigenvalues j =
        hG.eigenvalues₀
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm j) := rfl
    rw [heq]; exact hG_bd _
  have hpsd_hi : (((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      ((Real.sqrt u : ℝ) : ℂ) • G).PosSemidef := by
    have heq : ((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
          ((Real.sqrt u : ℝ) : ℂ) • G =
        U * Matrix.diagonal (fun j : Fin N ↦ ((Real.sqrt u * (3 - hG.eigenvalues j) : ℝ) : ℂ)) *
          Uᴴ := by
      conv_lhs => rw [hG_spec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      calc ((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
              U * (((Real.sqrt u : ℝ) : ℂ) •
                Matrix.diagonal (fun j : Fin N ↦ (hG.eigenvalues j : ℂ))) * Uᴴ
          = U * (Matrix.diagonal (fun _ : Fin N ↦ ((3 * Real.sqrt u : ℝ) : ℂ)) -
              ((Real.sqrt u : ℝ) : ℂ) •
                Matrix.diagonal (fun j : Fin N ↦ (hG.eigenvalues j : ℂ))) * Uᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]; congr 1
              have h1 : Matrix.diagonal (fun _ : Fin N ↦ ((3 * Real.sqrt u : ℝ) : ℂ)) =
                  ((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
                ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
              rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
        _ = U * Matrix.diagonal
              (fun j : Fin N ↦ ((Real.sqrt u * (3 - hG.eigenvalues j) : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext a b
              simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
              split_ifs <;> [push_cast; skip] <;> ring
    rw [heq]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun j ↦ ?_).mul_mul_conjTranspose_same U
    have hnn : 0 ≤ Real.sqrt u * (3 - hG.eigenvalues j) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith [(abs_le.mp (heig_bd j)).2])
    exact_mod_cast hnn
  have hpsd_lo : (((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      ((Real.sqrt u : ℝ) : ℂ) • G).PosSemidef := by
    have heq : ((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          ((Real.sqrt u : ℝ) : ℂ) • G =
        U * Matrix.diagonal (fun j : Fin N ↦ ((Real.sqrt u * (3 + hG.eigenvalues j) : ℝ) : ℂ)) *
          Uᴴ := by
      conv_lhs => rw [hG_spec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      calc ((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
              U * (((Real.sqrt u : ℝ) : ℂ) •
                Matrix.diagonal (fun j : Fin N ↦ (hG.eigenvalues j : ℂ))) * Uᴴ
          = U * (Matrix.diagonal (fun _ : Fin N ↦ ((3 * Real.sqrt u : ℝ) : ℂ)) +
              ((Real.sqrt u : ℝ) : ℂ) •
                Matrix.diagonal (fun j : Fin N ↦ (hG.eigenvalues j : ℂ))) * Uᴴ := by
              rw [Matrix.mul_add, Matrix.add_mul]; congr 1
              have h1 : Matrix.diagonal (fun _ : Fin N ↦ ((3 * Real.sqrt u : ℝ) : ℂ)) =
                  ((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
                ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
              rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
        _ = U * Matrix.diagonal
              (fun j : Fin N ↦ ((Real.sqrt u * (3 + hG.eigenvalues j) : ℝ) : ℂ)) * Uᴴ := by
              congr 2; ext a b
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
              split_ifs <;> [push_cast; skip] <;> ring
    rw [heq]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun j ↦ ?_).mul_mul_conjTranspose_same U
    have hnn : 0 ≤ Real.sqrt u * (3 + hG.eigenvalues j) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith [(abs_le.mp (heig_bd j)).1])
    exact_mod_cast hnn
  have hsqrt_le1 : Real.sqrt (1 - u) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  have hdu_bd : ∀ i : Fin N, |Real.sqrt (1 - u) * d i| ≤ 3 := fun i ↦ by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hsqrt_le1).trans (hd_bd i)
  have hM_eq : M = diagReal (fun i ↦ Real.sqrt (1 - u) * d i) + ((Real.sqrt u : ℝ) : ℂ) • G := by
    dsimp only [M, G]; rw [matrixOUMix_def]; congr 1
    ext i j; simp only [diagReal_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  have hhi : eigAsc M hM k ≤ 3 + 3 * Real.sqrt u := by
    have hB : (diagReal (fun i ↦ 3 - Real.sqrt (1 - u) * d i) +
        (((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
          ((Real.sqrt u : ℝ) : ℂ) • G)).PosSemidef := by
      refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).add hpsd_hi
      have hnn : 0 ≤ 3 - Real.sqrt (1 - u) * d i := by linarith [(abs_le.mp (hdu_bd i)).2]
      exact_mod_cast hnn
    have hsum_eq : M + (diagReal (fun i ↦ 3 - Real.sqrt (1 - u) * d i) +
        (((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
          ((Real.sqrt u : ℝ) : ℂ) • G)) =
        diagReal (fun _ : Fin N ↦ 3 + 3 * Real.sqrt u) := by
      rw [hM_eq]; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        diagReal_apply, smul_eq_mul]
      split_ifs <;> [push_cast; skip] <;> ring
    have hstep := eigAsc_le_eigAsc_add_of_posSemidef hM hB k
    have hconst : eigAsc (diagReal (fun _ : Fin N ↦ 3 + 3 * Real.sqrt u))
        (isHermitian_diagReal _) k = 3 + 3 * Real.sqrt u := by
      rw [eigAsc_diagReal_of_monotone (fun _ _ _ ↦ le_rfl)]
    have hsub : ∀ {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB' : B.IsHermitian),
        A = B → eigAsc A hA k = eigAsc B hB' k := by rintro A _ hA hB' rfl; rfl
    linarith [hsub (hM.add hB.isHermitian) (isHermitian_diagReal _) hsum_eq]
  have hlo : -(3 + 3 * Real.sqrt u) ≤ eigAsc M hM k := by
    have hB : (diagReal (fun i ↦ Real.sqrt (1 - u) * d i + 3) +
        (((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          ((Real.sqrt u : ℝ) : ℂ) • G)).PosSemidef := by
      refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).add hpsd_lo
      have hnn : 0 ≤ Real.sqrt (1 - u) * d i + 3 := by linarith [(abs_le.mp (hdu_bd i)).1]
      exact_mod_cast hnn
    have hsum_eq : diagReal (fun _ : Fin N ↦ -(3 + 3 * Real.sqrt u)) +
        (diagReal (fun i ↦ Real.sqrt (1 - u) * d i + 3) +
        (((3 * Real.sqrt u : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          ((Real.sqrt u : ℝ) : ℂ) • G)) = M := by
      rw [hM_eq]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, diagReal_apply, smul_eq_mul]
      split_ifs <;> [push_cast; skip] <;> ring
    have hstep := eigAsc_le_eigAsc_add_of_posSemidef
      (isHermitian_diagReal (fun _ : Fin N ↦ -(3 + 3 * Real.sqrt u))) hB k
    have hconst : eigAsc (diagReal (fun _ : Fin N ↦ -(3 + 3 * Real.sqrt u)))
        (isHermitian_diagReal _) k = -(3 + 3 * Real.sqrt u) := by
      rw [eigAsc_diagReal_of_monotone (fun _ _ _ ↦ le_rfl)]
    have hsub : ∀ {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB' : B.IsHermitian),
        A = B → eigAsc A hA k = eigAsc B hB' k := by rintro A _ hA hB' rfl; rfl
    linarith [hsub ((isHermitian_diagReal _).add hB.isHermitian) hM hsum_eq]
  exact abs_le.mpr ⟨hlo, hhi⟩

private def dbXGrid (N : ℕ) (a : Fin (8 * N ^ 2 + 1 + 1)) : ℝ :=
  -4 + ((a.val : ℝ) / ((8 * N ^ 2 + 1 : ℕ) : ℝ)) * 8

private def dbYGrid (N : ℕ) (r₀ : ℝ) (b : Fin (N ^ 2 + 1 + 1)) : ℝ :=
  r₀ + ((b.val : ℝ) / ((N ^ 2 + 1 : ℕ) : ℝ)) * (1 - r₀)

private def dbGoodPt (q_mid x y : ℝ) : Prop :=
  (x ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ y) ∨ |x| ≤ -q_mid

/-- Vertical induction along a fixed grid column `a` of the deformed GUE Stieltjes bootstrap. -/
private lemma deformed_grid_vertical_induction {N : ℕ} [Nonempty (Fin N)] (hN_ge1 : 1 ≤ N)
    {q_mid C_κ C_Δ C_st t₁ r₀ u : ℝ} (hC_ge2 : 2 ≤ C_κ) (hCΔ_def : C_Δ = 3 * C_κ + 4)
    (hCst_def : C_st = 4 * C_Δ * C_κ + 4) (ht₁_eq : t₁ = (N : ℝ) ^ (-(1 : ℝ) + 1 / 80))
    (hr₀_eq : r₀ = (N : ℝ) ^ (-(1 : ℝ) + 1 / 50)) (hr₀_le_quarter : r₀ ≤ 1 / 4)
    (hCst_t₁_r₀ : C_st * t₁ / r₀ ≤ 1 / 8) (hCΔ_t₁_r₀ : C_Δ * t₁ ≤ r₀ / 4)
    (hN3400_geSq : Real.sqrt (3 * C_κ + 1) ≤ (N : ℝ) ^ ((3 : ℝ) / 400))
    (hu0 : 0 ≤ u) (hu1 : u ≤ t₁) {d : Fin N → ℝ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS_eq : ∀ a b : Fin N, a ≠ b → S a b = (N : ℝ)⁻¹)
    (hdu_st : ∀ z : ℂ, r₀ ≤ z.im → z.im ≤ 1 → dbGoodPt q_mid z.re z.im →
      ‖diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z‖ ≤ C_κ)
    {g : Fin N × Fin N → ℝ}
    (hLD_all : ∀ (a : Fin (8 * N ^ 2 + 1 + 1)) (b : Fin (N ^ 2 + 1 + 1)),
      dbGoodPt q_mid (dbXGrid N a) (dbYGrid N r₀ b) →
      upperMap (gaussianEnsemble 2 N) g ∈
        deformedLDEvent d u ⟨dbXGrid N a, dbYGrid N r₀ b⟩ (1 / 400) S)
    (a : Fin (8 * N ^ 2 + 1 + 1)) (k : ℕ) (hk : k ≤ N ^ 2 + 1)
    (hgood : dbGoodPt q_mid (dbXGrid N a) (dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩)) :
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        (matrixOUMix u (diagReal d) g -
          (⟨dbXGrid N a, dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩⟩ : ℂ) • 1)⁻¹ i i -
        diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i)
          ⟨dbXGrid N a, dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩⟩‖ ≤
      2 * C_Δ * C_κ * t₁ / dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩ ∧
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
        (matrixOUMix u (diagReal d) g -
          (⟨dbXGrid N a, dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩⟩ : ℂ) • 1)⁻¹ i i‖ ≤ 2 * C_κ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have ht₁_pos : 0 < t₁ := by rw [ht₁_eq]; exact Real.rpow_pos_of_pos hN_pos _
  have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact Real.rpow_pos_of_pos hN_pos _
  let Ly : ℕ := N ^ 2 + 1
  have hLy_pos : (0 : ℝ) < Ly := Nat.cast_pos.mpr (Nat.succ_pos _)
  let M := matrixOUMix u (diagReal d) g
  have hM : M.IsHermitian := isHermitian_matrixOUMix u (isHermitian_diagReal d) g
  have hM_eq_def : deformedMat d u (upperMap (gaussianEnsemble 2 N) g) = M :=
    deformedMat_upperMap_eq d u g
  let d_u : Fin N → ℝ := fun i ↦ Real.sqrt (1 - u) * d i
  have hdy_le : (1 - r₀) / (Ly : ℝ) ≤ (N : ℝ)⁻¹ ^ 2 := by
    rw [inv_pow, div_le_iff₀ hLy_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 : (N : ℝ) ^ 2 ≤ (Ly : ℝ) := by dsimp only [Ly]; push_cast; linarith
    have h2 : (1 - r₀) * (N : ℝ) ^ 2 ≤ 1 * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [h1, h2]
  induction k with
  | zero =>
    let b : Fin (Ly + 1) := ⟨Ly, by omega⟩
    let z : ℂ := ⟨dbXGrid N a, dbYGrid N r₀ b⟩
    have hy1 : z.im = 1 := by
      change dbYGrid N r₀ b = 1; dsimp only [dbYGrid, b, Ly]; field_simp [hLy_pos.ne']; ring
    have hdu_bd : ‖diagStieltjes d_u z‖ ≤ C_κ :=
      hdu_st z (by rw [hy1]; linarith only [hr₀_le_quarter]) (by rw [hy1]) hgood
    have hdu_im : (diagStieltjes d_u z).im ≤ C_κ :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hdu_bd
    have hm1 : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i‖ ≤ 3 * C_κ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ i : Fin N, (M - z • 1)⁻¹ i i‖ ≤ (N : ℝ) := by
        calc ‖∑ i : Fin N, (M - z • 1)⁻¹ i i‖
            ≤ ∑ i : Fin N, ‖(M - z • 1)⁻¹ i i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have h := norm_minorRes_apply_le hM ∅ (by rw [hy1]; norm_num) i i
              simpa only [bMinRes_empty, hy1, inv_one] using h
          _ = (N : ℝ) := by simp
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (M - z • 1)⁻¹ i i‖
          ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := inv_mul_cancel₀ hN_pos.ne'
        _ ≤ 3 * C_κ := by linarith only [hC_ge2]
    have hLD_p := hLD_all a b hgood
    have hstep := deformed_stieltjes_step hN_ge1 hu0 (by rwa [← ht₁_eq])
      (by rw [← hr₀_eq, hy1]; linarith only [hr₀_le_quarter]) hS_eq hC_ge2 hdu_im hN3400_geSq
      (by
        rw [← hCΔ_def, ← ht₁_eq]
        exact hCΔ_t₁_r₀.trans (by rw [hy1]; linarith only [hr₀_le_quarter]))
      hLD_p (by rwa [hM_eq_def])
    rw [hM_eq_def, ← hCΔ_def, ← ht₁_eq] at hstep
    refine ⟨hstep, ?_⟩
    have herr_le : 2 * C_Δ * C_κ * t₁ / z.im ≤ C_κ := by
      have h1 : 2 * C_Δ * C_κ ≤ C_st := by rw [hCst_def, hCΔ_def]; nlinarith only [hC_ge2]
      have hCst_nn : 0 ≤ C_st := by rw [hCst_def, hCΔ_def]; nlinarith only [hC_ge2]
      have h2 : 2 * C_Δ * C_κ * t₁ / z.im ≤ C_st * t₁ / r₀ := by
        rw [hy1, div_one]
        calc 2 * C_Δ * C_κ * t₁ ≤ C_st * t₁ := mul_le_mul_of_nonneg_right h1 ht₁_pos.le
          _ ≤ C_st * t₁ / r₀ :=
            le_div_self (by positivity) hr₀_pos (by linarith only [hr₀_le_quarter])
      linarith only [h2, hCst_t₁_r₀, hC_ge2]
    have htri := norm_add_le
      (((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i - diagStieltjes d_u z) (diagStieltjes d_u z)
    rw [sub_add_cancel] at htri
    have hnorm : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i‖ ≤ 2 * C_κ := by
      linarith only [htri, hstep, herr_le, hdu_bd]
    exact hnorm
  | succ k ih =>
    let b : Fin (Ly + 1) := ⟨Ly - (k + 1), by omega⟩
    let b' : Fin (Ly + 1) := ⟨Ly - k, by omega⟩
    let z : ℂ := ⟨dbXGrid N a, dbYGrid N r₀ b⟩
    let z' : ℂ := ⟨dbXGrid N a, dbYGrid N r₀ b'⟩
    have hb_le_b' : dbYGrid N r₀ b ≤ dbYGrid N r₀ b' := by
      dsimp only [dbYGrid, b, b', Ly]
      have h1 : ((N ^ 2 + 1 - (k + 1) : ℕ) : ℝ) ≤ ((N ^ 2 + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N ^ 2 + 1 - (k + 1) ≤ N ^ 2 + 1 - k)
      have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hLy_pos.le)
        (show (0 : ℝ) ≤ 1 - r₀ by linarith only [hr₀_le_quarter])
      linarith only [h2]
    have hgood' : dbGoodPt q_mid (dbXGrid N a) (dbYGrid N r₀ b') := by
      rcases hgood with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (h2.trans hb_le_b'))
      · exact Or.inr (Or.inr h3)
    have hih := ih (by omega) hgood'
    have hyb_lo : r₀ ≤ z.im := by
      change r₀ ≤ dbYGrid N r₀ b; dsimp only [dbYGrid]
      have : 0 ≤ ((b.val : ℝ) / ((N ^ 2 + 1 : ℕ) : ℝ)) * (1 - r₀) :=
        mul_nonneg (by positivity) (by linarith only [hr₀_le_quarter])
      linarith only [this]
    have hyb_hi : z.im ≤ 1 := by
      change dbYGrid N r₀ b ≤ 1; dsimp only [dbYGrid]
      have h1 : (b.val : ℝ) / ((N ^ 2 + 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hLy_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ b.isLt))
      have h2 : ((b.val : ℝ) / ((N ^ 2 + 1 : ℕ) : ℝ)) * (1 - r₀) ≤ 1 - r₀ :=
        mul_le_of_le_one_left (by linarith only [hr₀_le_quarter]) h1
      linarith only [h2]
    have hyb'_lo : r₀ ≤ z'.im := hyb_lo.trans hb_le_b'
    have hstep_lip :
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i -
          ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i‖ ≤ C_κ := by
      have hsp1 : z ∉ spectrum ℂ M :=
        hM.notMem_spectrum_of_im_ne_zero (by simpa using (lt_of_lt_of_le hr₀_pos hyb_lo).ne')
      have hsp2 : z' ∉ spectrum ℂ M :=
        hM.notMem_spectrum_of_im_ne_zero (by simpa using (lt_of_lt_of_le hr₀_pos hyb'_lo).ne')
      have hμ1 : ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i =
          resolventTransform (M.spectralMeasure hM : Measure ℝ) z := by
        rw [Matrix.resolventTransform_spectralMeasure M hM hsp1, Fintype.card_fin, Matrix.trace]
        rfl
      have hμ2 : ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i =
          resolventTransform (M.spectralMeasure hM : Measure ℝ) z' := by
        rw [Matrix.resolventTransform_spectralMeasure M hM hsp2, Fintype.card_fin, Matrix.trace]
        rfl
      rw [hμ1, hμ2]
      have hlip := norm_resolventTransform_sub_le (μ := (M.spectralMeasure hM : Measure ℝ))
        (z := z) (w := z')
        (lt_of_lt_of_le hr₀_pos hyb_lo).ne' (lt_of_lt_of_le hr₀_pos hyb'_lo).ne'
      have hprob : (M.spectralMeasure hM : Measure ℝ).real Set.univ = 1 := by
        rw [Measure.real, measure_univ, ENNReal.toReal_one]
      rw [hprob, mul_one] at hlip
      have hdz : ‖z - z'‖ ≤ (N : ℝ)⁻¹ ^ 2 := by
        have heq : z - z' = ((dbYGrid N r₀ b - dbYGrid N r₀ b' : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [z, z']
        rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hb_le_b'), neg_sub]
        have hdiff : dbYGrid N r₀ b' - dbYGrid N r₀ b = (1 - r₀) / (Ly : ℝ) := by
          dsimp only [dbYGrid, b, b', Ly]
          have hval : ((N ^ 2 + 1 - k : ℕ) : ℝ) - ((N ^ 2 + 1 - (k + 1) : ℕ) : ℝ) = 1 := by
            have h1 : N ^ 2 + 1 - (k + 1) + 1 = N ^ 2 + 1 - k := by omega
            have h2 : ((N ^ 2 + 1 - (k + 1) : ℕ) : ℝ) + 1 = ((N ^ 2 + 1 - k : ℕ) : ℝ) := by
              exact_mod_cast h1
            linarith only [h2]
          calc r₀ + ((N ^ 2 + 1 - k : ℕ) : ℝ) / ((N ^ 2 + 1 : ℕ) : ℝ) * (1 - r₀) -
                (r₀ + ((N ^ 2 + 1 - (k + 1) : ℕ) : ℝ) / ((N ^ 2 + 1 : ℕ) : ℝ) * (1 - r₀))
              = (((N ^ 2 + 1 - k : ℕ) : ℝ) - ((N ^ 2 + 1 - (k + 1) : ℕ) : ℝ)) /
                  ((N ^ 2 + 1 : ℕ) : ℝ) * (1 - r₀) := by ring
            _ = (1 - r₀) / ((N ^ 2 + 1 : ℕ) : ℝ) := by rw [hval]; ring
        rw [hdiff]; exact hdy_le
      have hden : r₀ ^ 2 ≤ |z.im| * |z'.im| := by
        rw [abs_of_pos (lt_of_lt_of_le hr₀_pos hyb_lo),
          abs_of_pos (lt_of_lt_of_le hr₀_pos hyb'_lo), sq]
        exact mul_le_mul hyb_lo hyb'_lo hr₀_pos.le (lt_of_lt_of_le hr₀_pos hyb_lo).le
      have hN2r0 : (N : ℝ)⁻¹ ^ 2 / r₀ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity), inv_pow]
        have h1 : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-(2 : ℝ)) := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
            Real.rpow_natCast]
        have h2 : r₀ ^ 2 = (N : ℝ) ^ (-(2 : ℝ) + 1 / 25) := by
          rw [hr₀_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
          congr 1; push_cast; norm_num
        rw [h1, h2]; exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
      exact hlip.trans ((div_le_div₀ (by positivity) hdz (by positivity) hden).trans
        (hN2r0.trans (by linarith only [hC_ge2])))
    have hm_3C : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i‖ ≤ 3 * C_κ := by
      have htri := norm_add_le
        (((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i -
          ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i)
        (((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i)
      rw [sub_add_cancel] at htri
      linarith only [htri, hstep_lip, hih.2]
    have hdu_bd : ‖diagStieltjes d_u z‖ ≤ C_κ := hdu_st z hyb_lo hyb_hi hgood
    have hdu_im : (diagStieltjes d_u z).im ≤ C_κ :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hdu_bd
    have hLD_p := hLD_all a b hgood
    have hstep := deformed_stieltjes_step hN_ge1 hu0 (by rwa [← ht₁_eq]) (by rwa [← hr₀_eq])
      hS_eq hC_ge2 hdu_im hN3400_geSq
      (by rw [← hCΔ_def, ← ht₁_eq]; exact hCΔ_t₁_r₀.trans (by linarith only [hyb_lo]))
      hLD_p (by rwa [hM_eq_def])
    rw [hM_eq_def, ← hCΔ_def, ← ht₁_eq] at hstep
    refine ⟨hstep, ?_⟩
    have herr_le : 2 * C_Δ * C_κ * t₁ / z.im ≤ C_κ := by
      have h1 : 2 * C_Δ * C_κ ≤ C_st := by rw [hCst_def, hCΔ_def]; nlinarith only [hC_ge2]
      have hCst_nn : 0 ≤ C_st := by rw [hCst_def, hCΔ_def]; nlinarith only [hC_ge2]
      have h2 : 2 * C_Δ * C_κ * t₁ / z.im ≤ C_st * t₁ / r₀ :=
        div_le_div₀ (mul_nonneg hCst_nn ht₁_pos.le)
          (mul_le_mul_of_nonneg_right h1 ht₁_pos.le) hr₀_pos hyb_lo
      linarith only [h2, hCst_t₁_r₀, hC_ge2]
    have htri := norm_add_le
      (((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i - diagStieltjes d_u z) (diagStieltjes d_u z)
    rw [sub_add_cancel] at htri
    have hnorm : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i‖ ≤ 2 * C_κ := by
      linarith only [htri, hstep, herr_le, hdu_bd]
    exact hnorm

/-- Grid-to-continuum Lipschitz transfer for the deformed GUE Stieltjes bound. -/
private lemma deformed_grid_transfer {N : ℕ} [Nonempty (Fin N)] (hN_ge1 : 1 ≤ N)
    {q_mid C_κ C_Δ C_st t₁ r₀ u : ℝ} (hq_mid_mem : q_mid ∈ Ioo (-2 : ℝ) 2)
    (hC_ge2 : 2 ≤ C_κ) (hCΔ_def : C_Δ = 3 * C_κ + 4) (hCst_def : C_st = 4 * C_Δ * C_κ + 4)
    (ht₁_eq : t₁ = (N : ℝ) ^ (-(1 : ℝ) + 1 / 80)) (hr₀_eq : r₀ = (N : ℝ) ^ (-(1 : ℝ) + 1 / 50))
    (hr₀_le_quarter : r₀ ≤ 1 / 4) (hr₀_le_qmid : r₀ ≤ (-q_mid) / 4)
    (hCst_t₁_r₀ : C_st * t₁ / r₀ ≤ 1 / 8) {d : Fin N → ℝ}
    (hdu_st : ∀ z : ℂ, r₀ ≤ z.im → z.im ≤ 1 → dbGoodPt q_mid z.re z.im →
      ‖diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z‖ ≤ C_κ)
    {g : Fin N × Fin N → ℝ}
    (hgrid_bd : ∀ (a : Fin (8 * N ^ 2 + 1 + 1)) (k : ℕ) (hk : k ≤ N ^ 2 + 1),
      dbGoodPt q_mid (dbXGrid N a) (dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩) →
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
          (matrixOUMix u (diagReal d) g -
            (⟨dbXGrid N a, dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩⟩ : ℂ) • 1)⁻¹ i i -
          diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i)
            ⟨dbXGrid N a, dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩⟩‖ ≤
        2 * C_Δ * C_κ * t₁ / dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩ ∧
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
          (matrixOUMix u (diagReal d) g -
            (⟨dbXGrid N a, dbYGrid N r₀ ⟨N ^ 2 + 1 - k, by omega⟩⟩ : ℂ) • 1)⁻¹ i i‖ ≤ 2 * C_κ)
    (z : ℂ) (hre : |z.re| ≤ 4) (hy1 : r₀ ≤ z.im) (hy2 : z.im ≤ 1)
    (hgood : dbGoodPt q_mid z.re z.im) :
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (matrixOUMix u (diagReal d) g - z • 1)⁻¹ i i -
        diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z‖ ≤ C_st * t₁ / z.im ∧
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (matrixOUMix u (diagReal d) g - z • 1)⁻¹ i i‖ ≤ 2 * C_κ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have ht₁_pos : 0 < t₁ := by rw [ht₁_eq]; exact Real.rpow_pos_of_pos hN_pos _
  have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact Real.rpow_pos_of_pos hN_pos _
  have hz_pos : 0 < z.im := lt_of_lt_of_le hr₀_pos hy1
  let Lx : ℕ := 8 * N ^ 2 + 1
  let Ly : ℕ := N ^ 2 + 1
  have hLx_pos : (0 : ℝ) < Lx := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hLy_pos : (0 : ℝ) < Ly := Nat.cast_pos.mpr (Nat.succ_pos _)
  let M := matrixOUMix u (diagReal d) g
  have hM : M.IsHermitian := isHermitian_matrixOUMix u (isHermitian_diagReal d) g
  let d_u : Fin N → ℝ := fun i ↦ Real.sqrt (1 - u) * d i
  have hdy_le : (1 - r₀) / (Ly : ℝ) ≤ (N : ℝ)⁻¹ ^ 2 := by
    rw [inv_pow, div_le_iff₀ hLy_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 : (N : ℝ) ^ 2 ≤ (Ly : ℝ) := by dsimp only [Ly]; push_cast; linarith
    have h2 : (1 - r₀) * (N : ℝ) ^ 2 ≤ 1 * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hr₀_pos]) (by positivity)
    linarith only [h1, h2]
  have hdx_le : (8 : ℝ) / (Lx : ℝ) ≤ (N : ℝ)⁻¹ ^ 2 := by
    rw [inv_pow, div_le_iff₀ hLx_pos, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 : 8 * (N : ℝ) ^ 2 ≤ (Lx : ℝ) := by dsimp only [Lx]; push_cast; linarith
    linarith only [h1]
  have hΔx_pos : 0 < (8 : ℝ) / (Lx : ℝ) := by positivity
  have hΔy_pos : 0 < (1 - r₀) / (Ly : ℝ) := by
    have : 0 < 1 - r₀ := by linarith only [hr₀_le_quarter]
    positivity
  let a_fl : ℕ := min Lx (Nat.floor ((z.re + 4) / ((8 : ℝ) / (Lx : ℝ))))
  let a : Fin (Lx + 1) :=
    if z.re ∈ Icc (-4 : ℝ) (-7 / 2) then ⟨a_fl, Nat.lt_succ_of_le (min_le_left _ _)⟩
    else if z.re < 0 then ⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩
    else ⟨a_fl, Nat.lt_succ_of_le (min_le_left _ _)⟩
  let b_cl : ℕ := min Ly (Nat.ceil ((z.im - r₀) / ((1 - r₀) / (Ly : ℝ))))
  let b : Fin (Ly + 1) := ⟨b_cl, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have ha_fl_bounds : dbXGrid N ⟨a_fl, Nat.lt_succ_of_le (min_le_left _ _)⟩ ≤ z.re ∧
      z.re - dbXGrid N ⟨a_fl, Nat.lt_succ_of_le (min_le_left _ _)⟩ ≤ (8 : ℝ) / (Lx : ℝ) := by
    have hnn : 0 ≤ (z.re + 4) / ((8 : ℝ) / (Lx : ℝ)) :=
      div_nonneg (by linarith only [(abs_le.mp hre).1]) hΔx_pos.le
    have hup : (z.re + 4) / ((8 : ℝ) / (Lx : ℝ)) ≤ (Lx : ℝ) := by
      rw [div_le_iff₀ hΔx_pos]
      have : (Lx : ℝ) * ((8 : ℝ) / (Lx : ℝ)) = 8 := mul_div_cancel₀ _ hLx_pos.ne'
      linarith only [this, (abs_le.mp hre).2]
    have heq : a_fl = Nat.floor ((z.re + 4) / ((8 : ℝ) / (Lx : ℝ))) :=
      min_eq_right (Nat.floor_le_of_le hup)
    have h1 : (a_fl : ℝ) * ((8 : ℝ) / (Lx : ℝ)) ≤ z.re + 4 :=
      (le_div_iff₀ hΔx_pos).mp (by rw [heq]; exact Nat.floor_le hnn)
    have h2 : z.re + 4 < ((a_fl : ℝ) + 1) * ((8 : ℝ) / (Lx : ℝ)) :=
      (div_lt_iff₀ hΔx_pos).mp (by rw [heq]; exact Nat.lt_floor_add_one _)
    dsimp only [dbXGrid]
    have hrew : (a_fl : ℝ) / (Lx : ℝ) * 8 = (a_fl : ℝ) * ((8 : ℝ) / (Lx : ℝ)) := by ring
    have hrew2 : ((a_fl : ℝ) + 1) * ((8 : ℝ) / (Lx : ℝ)) =
        (a_fl : ℝ) * ((8 : ℝ) / (Lx : ℝ)) + (8 : ℝ) / (Lx : ℝ) := by ring
    change -4 + (a_fl : ℝ) / (Lx : ℝ) * 8 ≤ z.re ∧
      z.re - (-4 + (a_fl : ℝ) / (Lx : ℝ) * 8) ≤ (8 : ℝ) / (Lx : ℝ)
    rw [hrew]; constructor <;> linarith only [h1, h2, hrew2]
  have hx_diff : |z.re - dbXGrid N a| ≤ (N : ℝ)⁻¹ ^ 2 := by
    dsimp only [a]
    split_ifs with h1 h2
    · rw [abs_of_nonneg (sub_nonneg.mpr ha_fl_bounds.1)]
      exact ha_fl_bounds.2.trans hdx_le
    · by_cases hcap : a_fl + 1 ≤ Lx
      · have hfin : (⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (Lx + 1)) =
            ⟨a_fl + 1, Nat.lt_succ_of_le hcap⟩ := Fin.ext (min_eq_right hcap)
        have heq : dbXGrid N ⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ =
            dbXGrid N ⟨a_fl, Nat.lt_succ_of_le (min_le_left _ _)⟩ + (8 : ℝ) / (Lx : ℝ) := by
          rw [hfin]; dsimp only [dbXGrid, Lx]; push_cast; ring
        rw [heq, abs_le]
        constructor <;> linarith only [ha_fl_bounds.1, ha_fl_bounds.2, hdx_le, hΔx_pos]
      · have hfin : (⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (Lx + 1)) =
            ⟨a_fl, Nat.lt_succ_of_le (min_le_left _ _)⟩ :=
          Fin.ext (by
            dsimp only
            have hfl_le : a_fl ≤ Lx := min_le_left _ _
            have hmin : min Lx (a_fl + 1) = Lx := min_eq_left (by omega)
            omega)
        rw [hfin, abs_of_nonneg (sub_nonneg.mpr ha_fl_bounds.1)]
        exact ha_fl_bounds.2.trans hdx_le
    · rw [abs_of_nonneg (sub_nonneg.mpr ha_fl_bounds.1)]
      exact ha_fl_bounds.2.trans hdx_le
  have hy_bounds : z.im ≤ dbYGrid N r₀ b ∧ dbYGrid N r₀ b - z.im ≤ (N : ℝ)⁻¹ ^ 2 := by
    have hnn : 0 ≤ (z.im - r₀) / ((1 - r₀) / (Ly : ℝ)) :=
      div_nonneg (by linarith only [hy1]) hΔy_pos.le
    have hup : (z.im - r₀) / ((1 - r₀) / (Ly : ℝ)) ≤ (Ly : ℝ) := by
      rw [div_le_iff₀ hΔy_pos]
      have : (Ly : ℝ) * ((1 - r₀) / (Ly : ℝ)) = 1 - r₀ := mul_div_cancel₀ _ hLy_pos.ne'
      linarith only [this, hy2]
    have heq : b_cl = Nat.ceil ((z.im - r₀) / ((1 - r₀) / (Ly : ℝ))) :=
      min_eq_right (Nat.ceil_le.mpr hup)
    have h1 : z.im - r₀ ≤ (b_cl : ℝ) * ((1 - r₀) / (Ly : ℝ)) :=
      (div_le_iff₀ hΔy_pos).mp (by rw [heq]; exact Nat.le_ceil _)
    have h2 : (b_cl : ℝ) * ((1 - r₀) / (Ly : ℝ)) ≤ (z.im - r₀) + (1 - r₀) / (Ly : ℝ) := by
      have hlt := Nat.ceil_lt_add_one hnn
      rw [← heq] at hlt
      have h3 := mul_le_mul_of_nonneg_right hlt.le hΔy_pos.le
      have h4 : (z.im - r₀) / ((1 - r₀) / (Ly : ℝ)) * ((1 - r₀) / (Ly : ℝ)) = z.im - r₀ :=
        div_mul_cancel₀ _ hΔy_pos.ne'
      have h5 : ((z.im - r₀) / ((1 - r₀) / (Ly : ℝ)) + 1) * ((1 - r₀) / (Ly : ℝ)) =
          (z.im - r₀) + (1 - r₀) / (Ly : ℝ) := by rw [add_mul, one_mul, h4]
      linarith only [h3, h5]
    dsimp only [dbYGrid, b]
    have hrew : (b_cl : ℝ) / (Ly : ℝ) * (1 - r₀) = (b_cl : ℝ) * ((1 - r₀) / (Ly : ℝ)) := by ring
    change z.im ≤ r₀ + (b_cl : ℝ) / (Ly : ℝ) * (1 - r₀) ∧
      r₀ + (b_cl : ℝ) / (Ly : ℝ) * (1 - r₀) - z.im ≤ (N : ℝ)⁻¹ ^ 2
    rw [hrew]; constructor <;> linarith only [h1, h2, hdy_le]
  have hNinv_le_qmid : (N : ℝ)⁻¹ ^ 2 ≤ -q_mid := by
    have h1 : (N : ℝ)⁻¹ ^ 2 ≤ r₀ := by
      rw [hr₀_eq, inv_pow, show ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-(2 : ℝ)) by
        rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
          Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
    linarith only [h1, hr₀_le_qmid, hr₀_pos]
  have hgood_ab : dbGoodPt q_mid (dbXGrid N a) (dbYGrid N r₀ b) := by
    rcases hgood with h1 | h2 | h3
    · refine Or.inl ⟨?_, ?_⟩
      · dsimp only [a]; simp only [h1, ↓reduceIte]; dsimp only [dbXGrid]
        have : 0 ≤ (a_fl : ℝ) / ((8 * N ^ 2 + 1 : ℕ) : ℝ) * 8 := by positivity
        linarith only [this]
      · dsimp only [a]; simp only [h1, ↓reduceIte]; linarith only [ha_fl_bounds.1, h1.2]
    · exact Or.inr (Or.inl (h2.trans hy_bounds.1))
    · refine Or.inr (Or.inr ?_)
      dsimp only [a]
      split_ifs with h1' h2'
      · exfalso; linarith only [h1'.2, hq_mid_mem.1, (abs_le.mp h3).1]
      · have hge : z.re ≤ dbXGrid N ⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ := by
          by_cases hcap : a_fl + 1 ≤ Lx
          · have hfin :
                (⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (Lx + 1)) =
                  ⟨a_fl + 1, Nat.lt_succ_of_le hcap⟩ := Fin.ext (min_eq_right hcap)
            rw [hfin]; dsimp only [dbXGrid, Lx]
            have hrew : ((a_fl + 1 : ℕ) : ℝ) / ((8 * N ^ 2 + 1 : ℕ) : ℝ) * 8 =
                (a_fl : ℝ) / ((8 * N ^ 2 + 1 : ℕ) : ℝ) * 8 +
                  (8 : ℝ) / ((8 * N ^ 2 + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_add, Nat.cast_one]; ring
            have ha1 : z.re - (-4 + (a_fl : ℝ) / ((8 * N ^ 2 + 1 : ℕ) : ℝ) * 8) ≤
                (8 : ℝ) / ((8 * N ^ 2 + 1 : ℕ) : ℝ) := ha_fl_bounds.2
            linarith only [hrew, ha1]
          · have hfin :
                (⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (Lx + 1)) =
                  ⟨Lx, Nat.lt_succ_self Lx⟩ := Fin.ext (min_eq_left (by omega))
            rw [hfin]; dsimp only [dbXGrid]
            change z.re ≤ -4 + (Lx : ℝ) / (Lx : ℝ) * 8
            rw [div_self hLx_pos.ne', one_mul]; linarith only [(abs_le.mp hre).2]
        have hle : dbXGrid N ⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ ≤ -q_mid := by
          have hle_step :
              dbXGrid N ⟨min Lx (a_fl + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩ ≤
                dbXGrid N ⟨a_fl, Nat.lt_succ_of_le (min_le_left _ _)⟩ + 8 / (Lx : ℝ) := by
            dsimp only [dbXGrid]
            have h1 : ((min Lx (a_fl + 1) : ℕ) : ℝ) ≤ (a_fl : ℝ) + 1 := by
              exact_mod_cast min_le_right Lx (a_fl + 1)
            have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hLx_pos.le)
              (by norm_num : (0 : ℝ) ≤ 8)
            have hrew : ((a_fl : ℝ) + 1) / (Lx : ℝ) * 8 =
                (a_fl : ℝ) / (Lx : ℝ) * 8 + 8 / (Lx : ℝ) := by ring
            change -4 + ((min Lx (a_fl + 1) : ℕ) : ℝ) / (Lx : ℝ) * 8 ≤
              -4 + (a_fl : ℝ) / (Lx : ℝ) * 8 + 8 / (Lx : ℝ)
            linarith only [h2, hrew]
          linarith only [hle_step, ha_fl_bounds.1, h2', hdx_le, hNinv_le_qmid]
        exact abs_le.mpr ⟨by linarith only [hge, (abs_le.mp h3).1], hle⟩
      · push Not at h2'
        exact abs_le.mpr ⟨by linarith only [ha_fl_bounds.2, h2', hdx_le, hNinv_le_qmid],
          by linarith only [ha_fl_bounds.1, (abs_le.mp h3).2]⟩
  have hb_eq : b = ⟨Ly - (Ly - b_cl), by omega⟩ := Fin.ext (by dsimp only [b]; omega)
  have hgb := hgrid_bd a (Ly - b_cl) (Nat.sub_le _ _) (by rwa [← hb_eq])
  rw [← hb_eq] at hgb
  let z' : ℂ := ⟨dbXGrid N a, dbYGrid N r₀ b⟩
  have hz'_pos : 0 < z'.im := lt_of_lt_of_le hz_pos hy_bounds.1
  have hdist_z : ‖z - z'‖ ≤ 2 * (N : ℝ)⁻¹ ^ 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre_sq : (z - z').re * (z - z').re ≤ ((N : ℝ)⁻¹ ^ 2) ^ 2 := by
      rw [Complex.sub_re, ← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx_diff 2
    have him_sq : (z - z').im * (z - z').im ≤ ((N : ℝ)⁻¹ ^ 2) ^ 2 := by
      rw [Complex.sub_im, ← sq, ← sq_abs]
      have h1 : |z.im - dbYGrid N r₀ b| ≤ (N : ℝ)⁻¹ ^ 2 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hy_bounds.1), neg_sub]; exact hy_bounds.2
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsum_sq : (z - z').re * (z - z').re + (z - z').im * (z - z').im ≤
        4 * ((N : ℝ)⁻¹ ^ 2) ^ 2 := by
      have hnn : 0 ≤ ((N : ℝ)⁻¹ ^ 2) ^ 2 := sq_nonneg _
      linarith only [hre_sq, him_sq, hnn]
    calc Real.sqrt ((z - z').re * (z - z').re + (z - z').im * (z - z').im)
        ≤ Real.sqrt (4 * ((N : ℝ)⁻¹ ^ 2) ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = 2 * (N : ℝ)⁻¹ ^ 2 := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_sq (by positivity)]
  have hlip_both : ‖z - z'‖ / (z.im * z'.im) ≤ 2 * t₁ / z.im := by
    have h1 : (N : ℝ)⁻¹ ^ 2 / z'.im ≤ t₁ := by
      rw [div_le_iff₀ hz'_pos]
      have h2 : (N : ℝ)⁻¹ ^ 2 ≤ t₁ * r₀ := by
        rw [inv_pow, show ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-(2 : ℝ)) by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
            Real.rpow_natCast]]
        have hmul : t₁ * r₀ = (N : ℝ) ^ (-(2 : ℝ) + 13 / 400) := by
          rw [ht₁_eq, hr₀_eq, ← Real.rpow_add hN_pos]; congr 1; norm_num
        rw [hmul]; exact Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
      exact h2.trans (mul_le_mul_of_nonneg_left (hy1.trans hy_bounds.1) ht₁_pos.le)
    calc ‖z - z'‖ / (z.im * z'.im) ≤ (2 * (N : ℝ)⁻¹ ^ 2) / (z.im * z'.im) :=
          div_le_div_of_nonneg_right hdist_z (by positivity)
      _ = 2 * ((N : ℝ)⁻¹ ^ 2 / z'.im) / z.im := by ring
      _ ≤ 2 * t₁ / z.im :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hz_pos.le
  have hM_lip : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i -
      ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i‖ ≤ 2 * t₁ / z.im := by
    have hsp1 : z ∉ spectrum ℂ M := hM.notMem_spectrum_of_im_ne_zero (by simpa using hz_pos.ne')
    have hsp2 : z' ∉ spectrum ℂ M := hM.notMem_spectrum_of_im_ne_zero (by simpa using hz'_pos.ne')
    have hμ1 : ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i =
        resolventTransform (M.spectralMeasure hM : Measure ℝ) z := by
      rw [Matrix.resolventTransform_spectralMeasure M hM hsp1, Fintype.card_fin, Matrix.trace]
      rfl
    have hμ2 : ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i =
        resolventTransform (M.spectralMeasure hM : Measure ℝ) z' := by
      rw [Matrix.resolventTransform_spectralMeasure M hM hsp2, Fintype.card_fin, Matrix.trace]
      rfl
    rw [hμ1, hμ2]
    have h1 := norm_resolventTransform_sub_le (μ := (M.spectralMeasure hM : Measure ℝ))
      hz_pos.ne' hz'_pos.ne'
    have hprob : (M.spectralMeasure hM : Measure ℝ).real Set.univ = 1 := by
      rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [hprob, mul_one, abs_of_pos hz_pos, abs_of_pos hz'_pos] at h1
    exact h1.trans hlip_both
  have hdu_lip : ‖diagStieltjes d_u z - diagStieltjes d_u z'‖ ≤ 2 * t₁ / z.im :=
    (norm_diagStieltjes_sub_le hN_ge1 d_u hz_pos hz'_pos).trans hlip_both
  have hmain_diff :
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i - diagStieltjes d_u z‖ ≤
        C_st * t₁ / z.im := by
    have htri :
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i - diagStieltjes d_u z‖ ≤
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i -
          ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i‖ +
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i - diagStieltjes d_u z'‖ +
        ‖diagStieltjes d_u z' - diagStieltjes d_u z‖ := by
      have heq : ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i - diagStieltjes d_u z =
          (((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i -
            ((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i) +
          (((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z' • 1)⁻¹ i i - diagStieltjes d_u z') +
          (diagStieltjes d_u z' - diagStieltjes d_u z) := by ring
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev (diagStieltjes d_u z') (diagStieltjes d_u z)] at htri
    have hgb_z : 2 * C_Δ * C_κ * t₁ / z'.im ≤ 2 * C_Δ * C_κ * t₁ / z.im :=
      div_le_div_of_nonneg_left
        (mul_nonneg (by rw [hCΔ_def]; nlinarith only [hC_ge2]) ht₁_pos.le) hz_pos hy_bounds.1
    have h4C : (2 * C_Δ * C_κ + 4) * t₁ / z.im ≤ C_st * t₁ / z.im := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht₁_pos.le) hz_pos.le
      rw [hCst_def, hCΔ_def]; nlinarith only [hC_ge2]
    have hadd : 2 * t₁ / z.im + 2 * C_Δ * C_κ * t₁ / z.im + 2 * t₁ / z.im =
        (2 * C_Δ * C_κ + 4) * t₁ / z.im := by ring
    linarith only [htri, hM_lip, hgb.1, hgb_z, hdu_lip, hadd, h4C]
  refine ⟨hmain_diff, ?_⟩
  have hdu_bd := hdu_st z hy1 hy2 hgood
  have herr_le : C_st * t₁ / z.im ≤ C_κ := by
    have hCst_nn : 0 ≤ C_st := by rw [hCst_def, hCΔ_def]; nlinarith only [hC_ge2]
    have h1 : C_st * t₁ / z.im ≤ C_st * t₁ / r₀ :=
      div_le_div_of_nonneg_left (mul_nonneg hCst_nn ht₁_pos.le) hr₀_pos hy1
    linarith only [h1, hCst_t₁_r₀, hC_ge2]
  have htri := norm_add_le
    (((N : ℂ)⁻¹) * ∑ i : Fin N, (M - z • 1)⁻¹ i i - diagStieltjes d_u z) (diagStieltjes d_u z)
  rw [sub_add_cancel] at htri
  linarith only [htri, hmain_diff, herr_le, hdu_bd]

/-- **Uniform Stieltjes bound and spectral radius bound for deformed GUE**:
for every `κ' ∈ (0, 1/2)` and `D > 0`, there exist `N₀ ≥ 1`, `C_κ ≥ 2`, and `C_st > 0` such that
for all `N ≥ N₀`, every monotone bounded bulk-rigid vector `d : Fin N → ℝ`, and every
`u ∈ [0, N ^ (-1 + 1 / 80)]`, the deformed GUE matrix `M(g) = matrixOUMix u (diagReal d) g`
simultaneously satisfies `∀ i, |eigAsc M i| ≤ 7 / 2` and the uniform Stieltjes comparison
`‖m_M(z) - diagStieltjes d_u z‖ ≤ C_st * N ^ (-1 + 1 / 80) / z.im` and `‖m_M(z)‖ ≤ 2 * C_κ` on
all three Helffer--Sjöstrand regions down to `r₀ = N ^ (-1 + 1 / 50)` outside probability
`≤ N ^ (-D)`. -/
theorem deformed_gue_stieltjes_uniform {κ' D : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∃ C_κ C_st : ℝ, 1 ≤ N₀ ∧ 2 ≤ C_κ ∧ 0 < C_st ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (d : Fin N → ℝ), Monotone d → (∀ i : Fin N, |d i| ≤ 3) →
        (∀ i : Fin N, (κ' / 4) * (N : ℝ) ≤ (i.val : ℝ) + 1 →
          (i.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
          |d i - semicircleClassicalLocation N i.rev| ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) →
        ∀ (u : ℝ), 0 ≤ u → u ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) →
          (gaussianMatrixMeasure N).real {g | ¬ (
            (∀ i : Fin N,
              |eigAsc (matrixOUMix u (diagReal d) g)
                (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) i| ≤ 7 / 2) ∧
            (∀ z : ℂ, |z.re| ≤ 4 → (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) ≤ z.im → z.im ≤ 1 →
              ((z.re ∈ Icc (-4 : ℝ) (-7 / 2)) ∨ (1 / 2 ≤ z.im) ∨
                |z.re| ≤ -semicircleQuantile (5 * κ' / 16)) →
              ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (matrixOUMix u (diagReal d) g - z • 1)⁻¹ i i -
                  diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z‖ ≤
                C_st * (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) / z.im ∧
              ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (matrixOUMix u (diagReal d) g - z • 1)⁻¹ i i‖ ≤
                2 * C_κ))} ≤ (N : ℝ) ^ (-D) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ'_half : κ' < 1 / 2 := hκ'.2
  set q_in' : ℝ := semicircleQuantile (9 * κ' / 32)
  set q_mid : ℝ := semicircleQuantile (5 * κ' / 16)
  have hu_in' : 9 * κ' / 32 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_mid : 5 * κ' / 16 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_half : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq_half : semicircleQuantile (1 / 2) = 0 := by
    have h := semicircleQuantile_one_sub hu_half; norm_num at h; linarith
  have hq_in'_lt_mid : q_in' < q_mid :=
    strictMonoOn_semicircleQuantile hu_in' hu_mid (by linarith)
  have hq_mid_neg : q_mid < 0 := by
    rw [← hq_half]; exact strictMonoOn_semicircleQuantile hu_mid hu_half (by linarith)
  have hq_mid_mem : q_mid ∈ Ioo (-2 : ℝ) 2 := semicircleQuantile_mem_Ioo hu_mid
  set δ_q : ℝ := q_mid - q_in'
  have hδq_pos : 0 < δ_q := sub_pos.mpr hq_in'_lt_mid
  set C_κ : ℝ := 6 + 3 / δ_q
  have hC_ge2 : 2 ≤ C_κ := by
    dsimp only [C_κ]
    have hpos : 0 < 3 / δ_q := by positivity
    linarith only [hpos]
  set C_Δ : ℝ := 3 * C_κ + 4
  set C_st : ℝ := 4 * C_Δ * C_κ + 4
  have hCst_pos : 0 < C_st := by positivity
  set q : ℕ := max 1 (Nat.ceil (200 * (D + 7)))
  have hq_ge1 : 1 ≤ q := le_max_left _ _
  have hq_exp : D + 7 ≤ 2 * (q : ℝ) * (1 / 400 : ℝ) := by
    have h1 : 200 * (D + 7) ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith only [h1]
  set M_mom : ℝ := max 1 (4 * Real.exp (1 / 2) * Real.Gamma (((4 * q : ℕ) : ℝ) + 1))
  have hM_ge1 : 1 ≤ M_mom := le_max_left _ _
  set K_ld : ℝ := 3 * (4 * q : ℝ) * ((2 : ℝ) ^ (2 * q) * (M_mom + 1)) * ((4 * q : ℝ) ^ (4 * q))
  have hKld_pos : 0 < K_ld := by positivity
  obtain ⟨N1, hN1_ge1, hN1⟩ := exists_nat_rpow_le_db (C := 64 / κ') (δ := 1)
    (by positivity) zero_lt_one
  obtain ⟨N1b, hN1b_ge1, hN1b⟩ := exists_nat_rpow_le_db (C := 8 / δ_q) (δ := 79 / 80)
    (by positivity) (by norm_num)
  obtain ⟨N2, hN2_ge1, hN2⟩ := prob_exists_eigenvalue_gt_three_le_gue (D := D + 1) (by linarith)
  obtain ⟨N3, hN3_ge1, hN3⟩ := exists_nat_rpow_le_db
    (C := max (60 * K_ld) (max (36 : ℝ) (max (8 * C_st) (Real.sqrt (3 * C_κ + 1)))))
    (δ := 3 / 400) (by positivity) (by norm_num)
  obtain ⟨N4, hN4_ge1, hN4⟩ := exists_nat_rpow_le_db
    (C := max (4 / (-q_mid)) 16) (δ := 49 / 50) (by positivity) (by norm_num)
  refine ⟨max 32 (max N1 (max N1b (max N2 (max N3 N4)))), C_κ, C_st,
    (by norm_num : 1 ≤ 32).trans (le_max_left _ _), hC_ge2, hCst_pos,
    fun N hN d hd_mono hd_bd hd_rig u hu0 hu1 ↦ ?_⟩
  have hN_ge32 : 32 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hge1 : N1 ≤ N := by omega
  have hge1b : N1b ≤ N := by omega
  have hge2 : N2 ≤ N := by omega
  have hge3 : N3 ≤ N := by omega
  have hge4 : N4 ≤ N := by omega
  have _ : Nonempty (Fin N) := ⟨⟨0, hN_ge1⟩⟩
  set t₁ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 80)
  set r₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 1 / 50)
  have ht₁_pos : 0 < t₁ := Real.rpow_pos_of_pos hN_pos _
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hN_pos _
  have h3_val := hN3 N hge3
  have h4_val := hN4 N hge4
  have hN3400_ge36 : (36 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 400) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans h3_val
  have hN3400_ge8C : 8 * C_st ≤ (N : ℝ) ^ ((3 : ℝ) / 400) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h3_val
  have hN3400_geSq : Real.sqrt (3 * C_κ + 1) ≤ (N : ℝ) ^ ((3 : ℝ) / 400) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h3_val
  have hN3400_geK : 60 * K_ld ≤ (N : ℝ) ^ ((3 : ℝ) / 400) := (le_max_left _ _).trans h3_val
  have ht₁_div_r₀ : t₁ / r₀ = ((N : ℝ) ^ ((3 : ℝ) / 400))⁻¹ := by
    dsimp only [t₁, r₀]
    rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, ← Real.rpow_neg hN_pos.le,
      ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hCst_t₁_r₀ : C_st * t₁ / r₀ ≤ 1 / 8 := by
    rw [mul_div_assoc, ht₁_div_r₀, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [hN3400_ge8C]
  have hCΔ_t₁_r₀ : C_Δ * t₁ ≤ r₀ / 4 := by
    have h1 : C_Δ ≤ C_st := by dsimp only [C_st, C_Δ]; nlinarith only [hC_ge2]
    have h2 : C_Δ * t₁ / r₀ ≤ C_st * t₁ / r₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ht₁_pos.le) hr₀_pos.le
    rw [div_le_iff₀ hr₀_pos] at h2
    have h3 := mul_le_mul_of_nonneg_right hCst_t₁_r₀ hr₀_pos.le
    have h4 : C_st * t₁ / r₀ * r₀ = C_st * t₁ := div_mul_cancel₀ _ hr₀_pos.ne'
    linarith only [h2, h3, h4, hr₀_pos]
  have hr₀_inv : r₀ = ((N : ℝ) ^ ((49 : ℝ) / 50))⁻¹ := by
    dsimp only [r₀]; rw [show (-(1 : ℝ) + 1 / 50 : ℝ) = -((49 : ℝ) / 50) by norm_num,
      Real.rpow_neg hN_pos.le]
  have hr₀_le_quarter : r₀ ≤ 1 / 4 := by
    have h16 : (16 : ℝ) ≤ (N : ℝ) ^ ((49 : ℝ) / 50) := (le_max_right _ _).trans h4_val
    rw [hr₀_inv]
    calc ((N : ℝ) ^ ((49 : ℝ) / 50))⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h16
      _ ≤ 1 / 4 := by norm_num
  have hr₀_le_qmid : r₀ ≤ (-q_mid) / 4 := by
    have h4 : 4 / (-q_mid) ≤ (N : ℝ) ^ ((49 : ℝ) / 50) := (le_max_left _ _).trans h4_val
    rw [hr₀_inv]
    calc ((N : ℝ) ^ ((49 : ℝ) / 50))⁻¹ ≤ (4 / (-q_mid))⁻¹ :=
          inv_anti₀ (div_pos (by norm_num) (neg_pos.mpr hq_mid_neg)) h4
      _ = (-q_mid) / 4 := by rw [inv_div]
  have hu_le_136 : u ≤ 1 / 36 := by
    have h1 : t₁ ≤ 1 / 36 := by
      have hr1 : r₀ ≤ 1 := hr₀_le_quarter.trans (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hN3400_ge36 ht₁_pos.le
      have heq : t₁ * (N : ℝ) ^ ((3 : ℝ) / 400) = r₀ := by
        dsimp only [t₁, r₀]; rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      linarith only [hr1, hmul, heq]
    exact hu1.trans h1
  -- Push forward to `ν = Measure.pi μ` for `gaussianEnsemble 2 N`.
  have hW_gue := (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN_ge1).isAsymptoticWignerMatrix
  set μ := upperMarginals (gaussianEnsemble 2 N) (gaussianMatrixMeasure N)
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  have hmp : MeasurePreserving (upperMap (gaussianEnsemble 2 N)) (gaussianMatrixMeasure N) ν :=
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
      (fun i j ↦ ⟨((hM_gue (4 * q) (by omega)).2 N hN_ge1 i j).1,
        ((hM_gue (4 * q) (by omega)).2 N hN_ge1 i j).2.trans (le_max_right _ _)⟩) e
  -- Build the linear `N⁻²`-grid on `[-4, 4] × [r₀, 1]` filtered to the good region.
  let Lx : ℕ := 8 * N ^ 2 + 1
  let Ly : ℕ := N ^ 2 + 1
  let zGrid : Fin (Lx + 1) × Fin (Ly + 1) → ℂ := fun p ↦ ⟨dbXGrid N p.1, dbYGrid N r₀ p.2⟩
  classical
  let grid : Finset (Fin (Lx + 1) × Fin (Ly + 1)) :=
    Finset.univ.filter fun p ↦ dbGoodPt q_mid (dbXGrid N p.1) (dbYGrid N r₀ p.2)
  have hgrid_card : (grid.card : ℝ) ≤ 30 * (N : ℝ) ^ 4 := by
    have h1 : grid.card ≤ (Lx + 1) * (Ly + 1) :=
      (Finset.card_le_univ _).trans_eq (by simp)
    have hLx_le : (Lx + 1 : ℝ) ≤ 10 * (N : ℝ) ^ 2 := by
      dsimp only [Lx]; push_cast; nlinarith only [hN1_real]
    have hLy_le : (Ly + 1 : ℝ) ≤ 3 * (N : ℝ) ^ 2 := by
      dsimp only [Ly]; push_cast; nlinarith only [hN1_real]
    calc (grid.card : ℝ) ≤ ((Lx + 1 : ℕ) : ℝ) * ((Ly + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (10 * (N : ℝ) ^ 2) * (3 * (N : ℝ) ^ 2) := by
          push_cast; exact mul_le_mul hLx_le hLy_le (by positivity) (by positivity)
      _ = 30 * (N : ℝ) ^ 4 := by ring
  let E_ld : Set (BUpIdx N → ℂ) := ⋂ p ∈ grid, deformedLDEvent d u (zGrid p) (1 / 400) S
  have hEld_meas : MeasurableSet E_ld := by
    refine MeasurableSet.biInter grid.countable_toSet fun p _ ↦
      measurableSet_deformedLDEvent d u ?_ (1 / 400) S
    change 0 < dbYGrid N r₀ p.2; dsimp only [dbYGrid]
    have : 0 ≤ ((p.2.val : ℝ) / ((N ^ 2 + 1 : ℕ) : ℝ)) * (1 - r₀) :=
      mul_nonneg (by positivity) (by linarith only [hr₀_le_quarter])
    linarith only [hr₀_pos, this]
  have hEld_prob : ν.real E_ldᶜ ≤ (N : ℝ) ^ (-D) / 2 := by
    have hcompl : E_ldᶜ = ⋃ p ∈ grid, (deformedLDEvent d u (zGrid p) (1 / 400) S)ᶜ := by
      simp [E_ld, Set.compl_iInter]
    rw [hcompl]
    have hpt (p : Fin (Lx + 1) × Fin (Ly + 1)) :
        ν.real (deformedLDEvent d u (zGrid p) (1 / 400) S)ᶜ ≤
          (N : ℝ) * K_ld * (N : ℝ) ^ (-(D + 7)) := by
      have hy_pos : 0 < (zGrid p).im := by
        change 0 < dbYGrid N r₀ p.2; dsimp only [dbYGrid]
        have : 0 ≤ ((p.2.val : ℝ) / ((N ^ 2 + 1 : ℕ) : ℝ)) * (1 - r₀) :=
          mul_nonneg (by positivity) (by linarith only [hr₀_le_quarter])
        linarith only [hr₀_pos, this]
      have h1 := @measureReal_deformedLDEvent_compl_le N q hN_ge1 hq_ge1 μ
        (fun e ↦ isProbabilityMeasure_upperMarginals hmeas_gue e) d u (zGrid p) hy_pos hmean
        (fun e ↦ (hMom_ld e).1) M_mom hM_ge1 (fun e ↦ (hMom_ld e).2) hS_hi (1 / 400)
        (by norm_num : (0 : ℝ) ≤ 1 / 400)
      have hpow_le : (N : ℝ) ^ (-(2 * (q : ℝ) * (1 / 400 : ℝ))) ≤ (N : ℝ) ^ (-(D + 7)) :=
        Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith only [hq_exp])
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    calc ν.real (⋃ p ∈ grid, (deformedLDEvent d u (zGrid p) (1 / 400) S)ᶜ)
        ≤ ∑ p ∈ grid, ν.real (deformedLDEvent d u (zGrid p) (1 / 400) S)ᶜ :=
          measureReal_biUnion_finset_le grid _
      _ ≤ ∑ _p ∈ grid, ((N : ℝ) * K_ld * (N : ℝ) ^ (-(D + 7))) :=
          Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (grid.card : ℝ) * ((N : ℝ) * K_ld * (N : ℝ) ^ (-(D + 7))) := by simp
      _ ≤ (30 * (N : ℝ) ^ 4) * ((N : ℝ) * K_ld * (N : ℝ) ^ (-(D + 7))) :=
          mul_le_mul_of_nonneg_right hgrid_card (by positivity)
      _ = (60 * K_ld * (N : ℝ) ^ (-(2 : ℝ))) * ((N : ℝ) ^ (-D) / 2) := by
          have h5 : (N : ℝ) ^ 4 * (N : ℝ) = (N : ℝ) ^ (5 : ℝ) := by
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          have hpow : (N : ℝ) ^ (5 : ℝ) * (N : ℝ) ^ (-(D + 7)) =
              (N : ℝ) ^ (-(2 : ℝ)) * (N : ℝ) ^ (-D) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
          calc (30 * (N : ℝ) ^ 4) * ((N : ℝ) * K_ld * (N : ℝ) ^ (-(D + 7)))
              = (60 * K_ld / 2) * ((N : ℝ) ^ 4 * (N : ℝ) * (N : ℝ) ^ (-(D + 7))) := by ring
            _ = (60 * K_ld / 2) * ((N : ℝ) ^ (-(2 : ℝ)) * (N : ℝ) ^ (-D)) := by rw [h5, hpow]
            _ = (60 * K_ld * (N : ℝ) ^ (-(2 : ℝ))) * ((N : ℝ) ^ (-D) / 2) := by ring
      _ ≤ 1 * ((N : ℝ) ^ (-D) / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 60 * K_ld ≤ (N : ℝ) ^ (2 : ℝ) :=
            hN3400_geK.trans (Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num))
          rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (by positivity)]
          exact h1
      _ = (N : ℝ) ^ (-D) / 2 := one_mul _
  let E_out : Set (Fin N × Fin N → ℝ) := {g | ∃ j : Fin (Fintype.card (Fin N)),
    (3 : ℝ) < |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ j|}
  have hEout_prob : (gaussianMatrixMeasure N).real E_out ≤ (N : ℝ) ^ (-D) / 2 := by
    have h1 := hN2 N hge2
    have hsplit : (N : ℝ) ^ (-(D + 1)) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-D) := by
      rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]; congr 1; ring
    rw [hsplit] at h1
    have hinv_le : (N : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
    calc (gaussianMatrixMeasure N).real E_out ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ (-D) := h1
      _ ≤ (1 / 2) * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right hinv_le (by positivity)
      _ = (N : ℝ) ^ (-D) / 2 := by ring
  -- Main deterministic bootstrap on `g ∉ E_out` and `upperMap g ∈ E_ld`.
  have hsub : {g | ¬ (
      (∀ i : Fin N, |eigAsc (matrixOUMix u (diagReal d) g)
          (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) i| ≤ 7 / 2) ∧
      (∀ z : ℂ, |z.re| ≤ 4 → r₀ ≤ z.im → z.im ≤ 1 → dbGoodPt q_mid z.re z.im →
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (matrixOUMix u (diagReal d) g - z • 1)⁻¹ i i -
            diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z‖ ≤ C_st * t₁ / z.im ∧
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (matrixOUMix u (diagReal d) g - z • 1)⁻¹ i i‖ ≤
          2 * C_κ))} ⊆ E_out ∪ (upperMap (gaussianEnsemble 2 N)) ⁻¹' E_ldᶜ := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
    rcases hnot with ⟨hno_out, hLD_all⟩
    apply hg
    have hG_bd : ∀ j : Fin (Fintype.card (Fin N)),
        |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ j| ≤ 3 := by
      intro j; by_contra hgt; push Not at hgt; exact hno_out ⟨j, hgt⟩
    have hrad : ∀ i : Fin N,
        |eigAsc (matrixOUMix u (diagReal d) g)
          (isHermitian_matrixOUMix u (isHermitian_diagReal d) g) i| ≤ 7 / 2 := fun i ↦ by
      have h1 := abs_eigAsc_matrixOUMix_le_of_gue_bd hd_bd hu0 (hu_le_136.trans (by norm_num))
        hG_bd i
      have hsq : Real.sqrt u ≤ 1 / 6 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith only [hu_le_136]
      linarith only [h1, hsq]
    have hdu_st : ∀ z : ℂ, r₀ ≤ z.im → z.im ≤ 1 → dbGoodPt q_mid z.re z.im →
        ‖diagStieltjes (fun i ↦ Real.sqrt (1 - u) * d i) z‖ ≤ C_κ := by
      intro z hy1 _hy2 hreg
      have h64κ : (64 : ℝ) ≤ κ' * (N : ℝ) := by
        have h1 : 64 / κ' ≤ (N : ℝ) := by simpa only [Real.rpow_one] using hN1 N hge1
        linarith [(div_le_iff₀ hκ'_pos).mp h1]
      have hN_α : 1 ≤ (κ' / 4) * (N : ℝ) := by linarith
      have hN_bulk : 1 ≤ (1 - 2 * (κ' / 4)) * (N : ℝ) := by
        have hN32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge32
        nlinarith only [hκ'_half, hN32]
      have hN_in : 3 / (2 * (N : ℝ)) ≤ 9 * κ' / 32 - κ' / 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [h64κ]
      have hNr₀ : 1 ≤ (N : ℝ) * r₀ := by
        dsimp only [r₀]
        have hmul : (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) = (N : ℝ) ^ ((1 : ℝ) / 50) := by
          rw [show (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) =
                (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 50) by rw [Real.rpow_one],
            ← Real.rpow_add hN_pos]
          congr 1; norm_num
        rw [hmul]; exact Real.one_le_rpow hN1_real (by norm_num)
      have hδrig_le : (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) ≤ t₁ :=
        Real.rpow_le_rpow_of_exponent_le hN1_real (by norm_num)
      have hδu_r₀ : 8 * (3 * u + (N : ℝ) ^ (-(1 : ℝ) + 1 / 200)) ≤ r₀ := by
        have hmul := mul_le_mul_of_nonneg_left hN3400_ge36 ht₁_pos.le
        have heq : t₁ * (N : ℝ) ^ ((3 : ℝ) / 400) = r₀ := by
          dsimp only [t₁, r₀]; rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        linarith only [hu1, hδrig_le, hmul, heq, ht₁_pos]
      have hδu_δq : 3 * u + (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) ≤ δ_q / 2 := by
        have hinv : t₁ = ((N : ℝ) ^ ((79 : ℝ) / 80))⁻¹ := by
          dsimp only [t₁]
          rw [show (-(1 : ℝ) + 1 / 80 : ℝ) = -((79 : ℝ) / 80) by norm_num, Real.rpow_neg hN_pos.le]
        have h4t : 4 * t₁ ≤ δ_q / 2 := by
          rw [hinv]
          have hle := inv_anti₀ (by positivity : 0 < 8 / δ_q) (hN1b N hge1b)
          calc 4 * ((N : ℝ) ^ ((79 : ℝ) / 80))⁻¹ ≤ 4 * (8 / δ_q)⁻¹ :=
                mul_le_mul_of_nonneg_left hle (by norm_num)
            _ = δ_q / 2 := by field_simp [hδq_pos.ne']; ring
        linarith only [hu1, hδrig_le, h4t]
      have hreg' : (3 + 1 / 2 ≤ |z.re|) ∨ (1 / 2 ≤ z.im) ∨
          (|z.re| ≤ -semicircleQuantile (5 * κ' / 16)) := by
        rcases hreg with ⟨_, hx2⟩ | h2 | h3
        · exact Or.inl (le_abs.mpr (Or.inr (by linarith only [hx2])))
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      have hbd := norm_diagStieltjes_deformed_le hN_ge1 hd_mono (by norm_num) hd_bd
        (by linarith only [hκ'_pos] : (0 : ℝ) < κ' / 4)
        (by linarith only [hκ'_pos] : κ' / 4 < 9 * κ' / 32)
        (by linarith only [hκ'_pos] : 9 * κ' / 32 < 5 * κ' / 16)
        (by linarith only [hκ'_half] : 5 * κ' / 16 < 1 / 2)
        (by positivity) hd_rig hu0 (hu_le_136.trans (by norm_num))
        hr₀_pos (by norm_num) (by norm_num) hδq_pos le_rfl hN_α hN_bulk hN_in hNr₀
        hδu_r₀ hδu_δq hy1 hreg'
      have hmax : max (1 / 2 : ℝ)⁻¹ (max (1 / 2 : ℝ)⁻¹ (6 + 3 / δ_q)) = C_κ := by
        have h2le : (1 / 2 : ℝ)⁻¹ ≤ 6 + 3 / δ_q := by
          have : (0 : ℝ) < 3 / δ_q := by positivity
          norm_num; linarith only [this]
        rw [max_eq_right h2le, max_eq_right h2le]
      exact hbd.trans_eq hmax
    have hLD_pt : ∀ (a : Fin (8 * N ^ 2 + 1 + 1)) (b : Fin (N ^ 2 + 1 + 1)),
        dbGoodPt q_mid (dbXGrid N a) (dbYGrid N r₀ b) →
        upperMap (gaussianEnsemble 2 N) g ∈
          deformedLDEvent d u ⟨dbXGrid N a, dbYGrid N r₀ b⟩ (1 / 400) S :=
      fun a b hgood ↦ Set.mem_iInter₂.mp hLD_all (a, b)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
    have hgrid_bd := deformed_grid_vertical_induction hN_ge1 hC_ge2 rfl rfl rfl rfl
      hr₀_le_quarter hCst_t₁_r₀ hCΔ_t₁_r₀ hN3400_geSq hu0 hu1 hS_eq hdu_st hLD_pt
    refine ⟨hrad, fun z hre hy1 hy2 hgood ↦
      deformed_grid_transfer hN_ge1 hq_mid_mem hC_ge2 rfl rfl rfl rfl hr₀_le_quarter
        hr₀_le_qmid hCst_t₁_r₀ hdu_st hgrid_bd z hre hy1 hy2 hgood⟩
  have hpre : (gaussianMatrixMeasure N).real ((upperMap (gaussianEnsemble 2 N)) ⁻¹' E_ldᶜ) =
      ν.real E_ldᶜ := by
    simp only [Measure.real]
    rw [hmp.measure_preimage hEld_meas.compl.nullMeasurableSet]
  have h1 : (gaussianMatrixMeasure N).real _ ≤
      (gaussianMatrixMeasure N).real (E_out ∪ (upperMap (gaussianEnsemble 2 N)) ⁻¹' E_ldᶜ) :=
    measureReal_mono hsub (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := gaussianMatrixMeasure N) E_out
    ((upperMap (gaussianEnsemble 2 N)) ⁻¹' E_ldᶜ)
  exact h1.trans (h2.trans (by linarith only [hpre, hEout_prob, hEld_prob]))

end DeformedBootstrapMain

end ProbabilityTheory

end
