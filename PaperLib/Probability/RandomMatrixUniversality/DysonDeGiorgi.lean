/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonEnergy

/-!
# Dyson Brownian Motion Edge Bound and Bulk Geometry

This file provides two core analytic pillars feeding into the De Giorgi--Nash--Moser
regularity and row-tightness theorem for the discrete Dyson Brownian motion semigroup:
1. Conditioned uniform-in-`K` spectral edge bound `|z_k a| ≤ 4` along stationary GUE `dysonChain`
   trajectories (`prob_dysonChain_gue_edge_bound_compl_le`,
   `prob_dysonChain_gue_edge_bound_conditioned`).
2. Bulk semicircle quantile spacing, lower/far-field bounds for `dysonRate`, and `polyWeight`
   `ℓ¹` sum, tail, and interior bounds under bulk rigidity.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Stationary GUE trajectory spectral edge bound -/

section DysonEdgeBound

open scoped Matrix.Norms.L2Operator

/-- Elementary polynomial domination of `exp (-(N^2 / 2))` via Taylor's bound `x^p / p! ≤ exp x`. -/
private lemma exp_neg_sq_poly_le {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Real.exp (-((N : ℝ) ^ 2 / 2)) ≤ (N : ℝ) ^ (-(D + 11)) := by
  let p : ℕ := Nat.ceil (D + 12)
  have hp_ge : D + 12 ≤ (p : ℝ) := Nat.le_ceil _
  have hp_pos : 1 ≤ p := by
    have : (1 : ℝ) ≤ (p : ℝ) := by linarith only [hD, hp_ge]
    exact_mod_cast this
  refine ⟨max 16 (Nat.factorial p * 2 ^ p), le_max_left _ _, fun N hN ↦ ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_fac : Nat.factorial p * 2 ^ p ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hexp : ((N : ℝ) ^ 2 / 2) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp ((N : ℝ) ^ 2 / 2) :=
    Real.pow_div_factorial_le_exp ((N : ℝ) ^ 2 / 2) (by positivity) p
  have h1 : Real.exp (-((N : ℝ) ^ 2 / 2)) ≤
      (Nat.factorial p : ℝ) * (2 : ℝ) ^ p / ((N : ℝ) ^ 2) ^ p := by
    rw [Real.exp_neg, ← one_div, div_pow] at *
    have hden_pos : (0 : ℝ) < ((N : ℝ) ^ 2) ^ p := pow_pos (sq_pos_of_pos hN_pos) p
    rw [div_le_div_iff₀ (Real.exp_pos _) hden_pos, one_mul]
    have hmul := (div_le_iff₀ hfac_pos).mp hexp
    rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) p)] at hmul
    nlinarith only [hmul]
  have hpow : (N : ℝ) ^ (D + 11) * (N : ℝ) ≤ ((N : ℝ) ^ 2) ^ p := by
    rw [← pow_mul, ← Real.rpow_natCast (N : ℝ) (2 * p)]
    calc (N : ℝ) ^ (D + 11) * (N : ℝ)
        = (N : ℝ) ^ (D + 11 + 1) := by
          rw [Real.rpow_add hN_pos (D + 11) 1, Real.rpow_one]
      _ ≤ (N : ℝ) ^ ((2 * p : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
          push_cast; linarith only [hp_ge, hD]
  have h2fac : (Nat.factorial p : ℝ) * (2 : ℝ) ^ p ≤ (N : ℝ) := by exact_mod_cast hN_fac
  rw [Real.rpow_neg hN_pos.le, ← one_div]
  calc Real.exp (-((N : ℝ) ^ 2 / 2))
      ≤ (Nat.factorial p : ℝ) * (2 : ℝ) ^ p / ((N : ℝ) ^ 2) ^ p := h1
    _ ≤ (N : ℝ) / ((N : ℝ) ^ (D + 11) * (N : ℝ)) :=
        div_le_div₀ hN_pos.le h2fac (mul_pos (Real.rpow_pos_of_pos hN_pos _) hN_pos) hpow
    _ = 1 / (N : ℝ) ^ (D + 11) := by field_simp [hN_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']

/-- Elementary polynomial domination of `2 * N^2 * exp (-(N^4 / 64))`. -/
private lemma exp_neg_quartic_poly_le {D : ℝ} (_hD : 0 < D) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      2 * (N : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ 4 / 64)) ≤ (N : ℝ) ^ (-(D + 11)) := by
  let p : ℕ := Nat.ceil (D + 14)
  have hp_ge : D + 14 ≤ (p : ℝ) := Nat.le_ceil _
  refine ⟨max 16 (2 * Nat.factorial p * 64 ^ p), le_max_left _ _, fun N hN ↦ ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_fac : 2 * Nat.factorial p * 64 ^ p ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hx_pos : (0 : ℝ) < (N : ℝ) ^ 4 / 64 := by positivity
  have hexp : ((N : ℝ) ^ 4 / 64) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp ((N : ℝ) ^ 4 / 64) :=
    Real.pow_div_factorial_le_exp _ hx_pos.le p
  have h1 : Real.exp (-((N : ℝ) ^ 4 / 64)) ≤
      (Nat.factorial p : ℝ) * (64 : ℝ) ^ p / ((N : ℝ) ^ 4) ^ p := by
    rw [Real.exp_neg, ← one_div, div_pow] at *
    have hden_pos : (0 : ℝ) < ((N : ℝ) ^ 4) ^ p := pow_pos (pow_pos hN_pos 4) p
    rw [div_le_div_iff₀ (Real.exp_pos _) hden_pos, one_mul]
    have hmul := (div_le_iff₀ hfac_pos).mp hexp
    rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 64) p)] at hmul
    nlinarith only [hmul]
  have hpow : (N : ℝ) ^ (D + 11) * (N : ℝ) ^ 3 ≤ ((N : ℝ) ^ 4) ^ p := by
    rw [← pow_mul, ← Real.rpow_natCast (N : ℝ) (4 * p)]
    calc (N : ℝ) ^ (D + 11) * (N : ℝ) ^ 3
        = (N : ℝ) ^ (D + 11 + 3) := by
          rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hN_pos]; norm_num
      _ ≤ (N : ℝ) ^ ((4 * p : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
          push_cast; linarith only [hp_ge]
  have h2fac : 2 * (Nat.factorial p : ℝ) * (64 : ℝ) ^ p ≤ (N : ℝ) := by exact_mod_cast hN_fac
  rw [Real.rpow_neg hN_pos.le, ← one_div]
  calc 2 * (N : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ 4 / 64))
      ≤ 2 * (N : ℝ) ^ 2 * ((Nat.factorial p : ℝ) * (64 : ℝ) ^ p / ((N : ℝ) ^ 4) ^ p) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((2 * (Nat.factorial p : ℝ) * (64 : ℝ) ^ p) * (N : ℝ) ^ 2) / ((N : ℝ) ^ 4) ^ p := by ring
    _ ≤ ((N : ℝ) * (N : ℝ) ^ 2) / ((N : ℝ) ^ (D + 11) * (N : ℝ) ^ 3) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h2fac (sq_nonneg _))
          (mul_pos (Real.rpow_pos_of_pos hN_pos _) (pow_pos hN_pos 3)) hpow
    _ = 1 / (N : ℝ) ^ (D + 11) := by field_simp [hN_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']

/-- Deterministic window propagation for the spectral edge bound `|eigAsc| ≤ 4`. -/
private lemma dyson_ou_window_edge_det {N : ℕ} (hN16 : 16 ≤ N) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    {g : ℕ → Fin N × Fin N → ℝ} {A₀ : Matrix (Fin N) (Fin N) ℂ} (hA₀ : A₀.IsHermitian)
    {k₀ m : ℕ} (hmδ : (m : ℝ) * δ ≤ (N : ℝ) ^ (-9 : ℝ)) (a : Fin N)
    (hedge : |eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) a| ≤ 3)
    (hfrob : beyFrobSq (matrixOUChain δ g A₀ k₀) ≤ 4 * (N : ℝ))
    (hnoise : ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
      ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) • gaussianEnsemble 2 N (g (k₀ + j))‖ ≤
      (N : ℝ) ^ (-2 : ℝ) / 4) :
    |eigAsc (matrixOUChain δ g A₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) a| ≤
      4 := by
  have hN_ge16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge16]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith only [hN_ge16]
  have hdiff_mat : matrixOUChain δ g A₀ (k₀ + m) - matrixOUChain δ g A₀ k₀ =
      ((Real.sqrt (1 - δ) ^ m - 1 : ℝ) : ℂ) • matrixOUChain δ g A₀ k₀ +
      ((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
        ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) • gaussianEnsemble 2 N (g (k₀ + j)) := by
    rw [matrixOUChain_add_eq]
    ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hnorm_k₀ : ‖matrixOUChain δ g A₀ k₀‖ ≤ 2 * Real.sqrt (N : ℝ) := by
    have hrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc ‖matrixOUChain δ g A₀ k₀‖ ≤ Real.sqrt (beyFrobSq _) := norm_le_sqrt_frobNormSq _
      _ ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hfrob
      _ = 2 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (by norm_num), hrt4]
  have hdrift_le : ‖((Real.sqrt (1 - δ) ^ m - 1 : ℝ) : ℂ) • matrixOUChain δ g A₀ k₀‖ ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |Real.sqrt (1 - δ) ^ m - 1| * ‖matrixOUChain δ g A₀ k₀‖ ≤
        (N : ℝ) ^ (-9 : ℝ) * (2 * Real.sqrt (N : ℝ)) :=
      mul_le_mul ((one_sub_sqrt_pow_le hδ0 (by linarith only [hδ1]) m).trans hmδ)
        hnorm_k₀ (norm_nonneg _) (Real.rpow_pos_of_pos hN_pos _).le
    have hrt : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      nlinarith [Real.sq_sqrt hN_pos.le, Real.sqrt_nonneg (N : ℝ), hN_ge1]
    have h8 : (N : ℝ) ^ (-9 : ℝ) * (N : ℝ) = (N : ℝ) ^ (-8 : ℝ) := by
      rw [show (-8 : ℝ) = (-9 : ℝ) + 1 by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
    have h8le : (N : ℝ) ^ (-8 : ℝ) ≤ 1 / 4 := by
      rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
        Real.rpow_natCast, inv_le_comm₀ (pow_pos hN_pos 8) (by norm_num)]
      have h16 : (16 : ℝ) ≤ (N : ℝ) ^ (8 : ℕ) :=
        hN_ge16.trans (le_self_pow₀ hN_ge1 (by omega))
      linarith only [h16]
    have hp := Real.rpow_pos_of_pos hN_pos (-9 : ℝ)
    nlinarith only [h1, hrt, h8, h8le, hp]
  have hnoise_le : (N : ℝ) ^ (-2 : ℝ) / 4 ≤ 1 / 4 := by
    have h1 : (N : ℝ) ^ (-2 : ℝ) ≤ 1 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hN_ge1)
    linarith only [h1]
  have hw := abs_eigAsc_sub_le_norm
    (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ k₀) a
  rw [hdiff_mat] at hw
  have hosc := hw.trans (norm_add_le _ _)
  have htri : |eigAsc (matrixOUChain δ g A₀ (k₀ + m))
        (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) a| ≤
      |eigAsc (matrixOUChain δ g A₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) a -
        eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) a| +
      |eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) a| := by
    have := abs_add_le
      (eigAsc (matrixOUChain δ g A₀ (k₀ + m)) (isHermitian_matrixOUChain δ g hA₀ (k₀ + m)) a -
        eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) a)
      (eigAsc (matrixOUChain δ g A₀ k₀) (isHermitian_matrixOUChain δ g hA₀ k₀) a)
    simpa only [sub_add_cancel] using this
  linarith only [htri, hosc, hdrift_le, hnoise, hnoise_le, hedge]

/-- Measurability of the Hermitian-projection `eigAsc` map on all `N × N` complex matrices. -/
private lemma measurable_eigAsc_all {N : ℕ} :
    Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦
      if h : M.IsHermitian then eigAsc M h else 0) := by
  let Hset : Set (Matrix (Fin N) (Fin N) ℂ) := {M | M.IsHermitian}
  have hHclosed : IsClosed Hset :=
    isClosed_eq (Continuous.matrix_conjTranspose continuous_id) continuous_id
  have hsym_herm : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)).IsHermitian := fun M ↦ by
    have h1 : (M + Mᴴ).IsHermitian := by
      change (M + Mᴴ)ᴴ = M + Mᴴ
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    exact h1.smul (Complex.conj_ofReal (2⁻¹ : ℝ))
  have hsym_mat : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦
      ((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)) := by
    rw [Matrix.measurable_iff]; intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    exact measurable_const.mul (((Matrix.measurable_iff.mp measurable_id) i j).add
      (continuous_star.measurable.comp ((Matrix.measurable_iff.mp measurable_id) j i)))
  have heq : (fun M : Matrix (Fin N) (Fin N) ℂ ↦ if h : M.IsHermitian then eigAsc M h else 0) =
      fun M ↦ if M ∈ Hset then eigAsc (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)) (hsym_herm M) else 0 := by
    ext M a
    by_cases hM : M.IsHermitian
    · have hM2 : ((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ) = M := by
        rw [hM.eq]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        push_cast; ring
      have hsub : ∀ {B C : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) (hC : C.IsHermitian),
          B = C → eigAsc B hB a = eigAsc C hC a := by rintro B _ hB hC rfl; rfl
      simp only [hM, dite_true, Hset, Set.mem_ofPred_eq, ite_true]
      exact (hsub _ _ hM2).symm
    · simp only [hM, dite_false, Hset, Set.mem_ofPred_eq, ite_false]
  rw [heq]
  exact Measurable.ite hHclosed.measurableSet
    (measurable_eigAsc_of_measurable hsym_mat hsym_herm) measurable_const

/-- **Uniform-in-`K` trajectory spectral edge bound for the stationary GUE Dyson chain**:
for every `D > 0`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`, all `K : ℕ`, and all
`δ ∈ (0, 1/2]` with `K * δ ≤ 1`, outside an event of
`(gaussianMatrixMeasure N).prod (dysonChainMeasure N K)`-probability at most `N ^ (-D)`, every
step `k ≤ K` and every index `a : Fin N` satisfies `|z_k a| ≤ 4`. -/
theorem prob_dysonChain_gue_edge_bound_compl_le {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ (K : ℕ) (δ : ℝ),
      0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 →
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)).real
        {p | ¬ ∀ k ≤ K, ∀ a : Fin N,
          |dysonChain δ (extendNoise p.2)
            (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k a| ≤ 4} ≤
        (N : ℝ) ^ (-D) := by
  obtain ⟨N₁, _, hedge⟩ := prob_exists_eigenvalue_gt_three_le_gue (D := D + 11) (by linarith)
  obtain ⟨N₂, hN₂16, hfrob_ev⟩ := exp_neg_sq_poly_le hD
  obtain ⟨N₃, _, hnoise_ev⟩ := exp_neg_quartic_poly_le hD
  refine ⟨max N₁ (max N₂ N₃), le_trans (by omega)
    (le_trans (le_max_left _ _) (le_max_right _ _)), fun N hN K δ hδ0 hδ1 hKδ ↦ ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN₂ : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₃ : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN16 : 16 ≤ N := hN₂16.trans hN₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge16 : (16 : ℝ) ≤ N := by exact_mod_cast hN16
  have hNfrob := hfrob_ev N hN₂
  have hNnoise := hnoise_ev N hN₃
  let BadTr : Set (Fin (K + 1) → Fin N → ℝ) :=
    {tr | ∃ k : Fin (K + 1), ∃ a : Fin N, (4 : ℝ) < |tr k a|}
  have hBadTr_meas : MeasurableSet BadTr := by
    have heq : BadTr = ⋃ k : Fin (K + 1), ⋃ a : Fin N,
        {tr : Fin (K + 1) → Fin N → ℝ | (4 : ℝ) < |tr k a|} := by
      ext tr; simp only [BadTr, Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun a ↦
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply a).comp (measurable_pi_apply k)))
  let F_dys : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) → Fin (K + 1) → Fin N → ℝ :=
    fun p k ↦ dysonChain δ (extendNoise p.2)
      (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k.val
  let F_ou : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) → Fin (K + 1) → Fin N → ℝ :=
    fun p k ↦ eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k.val)
      (isHermitian_matrixOUChain δ (extendNoise p.2) (isHermitian_gaussianEnsemble 2 N p.1) k.val)
  have hF_dys_meas : Measurable F_dys :=
    measurable_pi_iff.mpr fun k ↦ measurable_dysonChain_prod N K δ k.val
  have hF_ou_meas : Measurable F_ou :=
    measurable_pi_iff.mpr fun k ↦ measurable_eigAsc_of_measurable
      (measurable_matrixOUChain_prod N K δ k.val)
      (fun p ↦ isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k.val)
  have hlaw_eq : ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) (F_dys ⁻¹' BadTr) =
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) (F_ou ⁻¹' BadTr) := by
    rw [Measure.prod_apply (hF_dys_meas hBadTr_meas), Measure.prod_apply (hF_ou_meas hBadTr_meas)]
    refine lintegral_congr fun g₀ ↦ ?_
    have heq := congrArg (fun ν ↦ ν BadTr)
      (map_dysonChain_eq_map_eigAsc_matrixOUChain δ (isHermitian_gaussianEnsemble 2 N g₀) K)
    have hm1 : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        fun k : Fin (K + 1) ↦ dysonChain δ (extendNoise g)
          (eigAsc (gaussianEnsemble 2 N g₀) (isHermitian_gaussianEnsemble 2 N g₀)) k.val) :=
      measurable_pi_iff.mpr fun k ↦ measurable_dysonChain K δ _ k.val
    have hm2 : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        fun k : Fin (K + 1) ↦ eigAsc
          (matrixOUChain δ (extendNoise g) (gaussianEnsemble 2 N g₀) k.val)
          (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N g₀) k.val)) :=
      measurable_pi_iff.mpr fun k ↦ measurable_eigAsc_matrixOUChain K δ
        (isHermitian_gaussianEnsemble 2 N g₀) k.val
    rw [Measure.map_apply hm1 hBadTr_meas, Measure.map_apply hm2 hBadTr_meas] at heq
    exact heq
  have hset_eq : {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) |
      ¬ ∀ k ≤ K, ∀ a : Fin N,
        |dysonChain δ (extendNoise p.2)
          (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k a| ≤ 4} =
      F_dys ⁻¹' BadTr := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, BadTr, F_dys]; push Not
    exact ⟨fun ⟨k, hk, a, hgt⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, a, hgt⟩,
      fun ⟨k, a, hgt⟩ ↦ ⟨k.val, Nat.lt_succ_iff.mp k.isLt, a, hgt⟩⟩
  rw [hset_eq, Measure.real, hlaw_eq]
  let μ := (gaussianMatrixMeasure N).prod (dysonChainMeasure N K)
  have hedge_step : ∀ k ≤ K,
      μ.real {p | ¬ ∀ a : Fin N,
        |eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k)
          (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k) a| ≤ 3} ≤
      (N : ℝ) ^ (-(D + 11)) := by
    intro k hk
    let f_eig : Matrix (Fin N) (Fin N) ℂ → Fin N → ℝ := fun M ↦
      if h : M.IsHermitian then eigAsc M h else 0
    let S_ed : Set (Matrix (Fin N) (Fin N) ℂ) := {M | ∃ a : Fin N, (3 : ℝ) < |f_eig M a|}
    have hS_meas : MeasurableSet S_ed := by
      have heq : S_ed = ⋃ a : Fin N, {M : Matrix (Fin N) (Fin N) ℂ | (3 : ℝ) < |f_eig M a|} := by
        ext M; simp only [S_ed, Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [heq]
      exact MeasurableSet.iUnion fun a ↦ measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((measurable_pi_apply a).comp measurable_eigAsc_all))
    have hlaw := congrArg (fun ν ↦ ν.real S_ed)
      (map_matrixOUChain_gue_marginal (N := N) hδ0.le (by linarith only [hδ1]) hk)
    rw [Measure.real, Measure.map_apply (measurable_matrixOUChain_prod N K δ k) hS_meas,
      Measure.real, Measure.map_apply (measurable_gaussianEnsemble_two N) hS_meas] at hlaw
    have hpre1 : {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) | ¬ ∀ a : Fin N,
        |eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k)
          (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k) a| ≤ 3} =
        (fun p ↦ matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k) ⁻¹' S_ed := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_ed, f_eig,
        isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k, dite_true]
      push Not; rfl
    have hpre2 : (gaussianEnsemble 2 N) ⁻¹' S_ed ⊆ {g | ∃ j : Fin (Fintype.card (Fin N)),
        (3 : ℝ) < |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ j|} := by
      intro g hg
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_ed, f_eig,
        isHermitian_gaussianEnsemble 2 N g, dite_true, eigAsc_def] at hg
      rcases hg with ⟨a, ha⟩
      exact ⟨a.rev.cast (Fintype.card_fin N).symm, ha⟩
    rw [hpre1, Measure.real, hlaw]
    exact (measureReal_mono hpre2).trans (hedge N hN₁)
  have hfrob_step : ∀ k ≤ K,
      μ.real {p | 4 * (N : ℝ) < beyFrobSq
        (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k)} ≤
      (N : ℝ) ^ (-(D + 11)) := by
    intro k hk
    let S_frob : Set (Matrix (Fin N) (Fin N) ℂ) := {M | 4 * (N : ℝ) < beyFrobSq M}
    have hfrob_meas : Measurable (beyFrobSq (N := N)) :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        (continuous_norm.measurable.comp ((Matrix.measurable_iff.mp measurable_id) i j)).pow_const 2
    have hS_meas : MeasurableSet S_frob := measurableSet_lt measurable_const hfrob_meas
    have hlaw := congrArg (fun ν ↦ ν.real S_frob)
      (map_matrixOUChain_gue_marginal (N := N) hδ0.le (by linarith only [hδ1]) hk)
    rw [Measure.real, Measure.map_apply (measurable_matrixOUChain_prod N K δ k) hS_meas,
      Measure.real, Measure.map_apply (measurable_gaussianEnsemble_two N) hS_meas] at hlaw
    have hpre2 : (gaussianEnsemble 2 N) ⁻¹' S_frob =
        {g | (2 * (N : ℝ)) ^ 2 < beyFrobSq (gueMat g)} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_frob, gaussianEnsemble_two_eq_smul_gueMat]
      have hsc : beyFrobSq ((((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) • gueMat g) =
          (N : ℝ)⁻¹ * beyFrobSq (gueMat g) := by
        simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hN_pos.le, Finset.mul_sum]
      rw [hsc, ← div_eq_inv_mul, lt_div_iff₀ hN_pos]
      constructor <;> intro h <;> nlinarith
    change μ.real ((fun p ↦ matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k) ⁻¹'
      S_frob) ≤ _
    rw [Measure.real, hlaw, hpre2]
    have hpb := prob_frobNormSq_gueMat_gt_le (N := N) (2 * (N : ℝ))
    have hexp : -((2 * (N : ℝ)) ^ 2) / 4 = -((N : ℝ) ^ 2) := by ring
    rw [hexp] at hpb
    have hsqrt2 : Real.sqrt 2 ^ N ^ 2 * Real.exp (-((N : ℝ) ^ 2)) ≤
        Real.exp (-((N : ℝ) ^ 2 / 2)) := by
      have hs2 : Real.sqrt 2 ≤ Real.exp (1 / 2) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2,
          Real.exp_pos (1 / 2 : ℝ), h2e, hsq]
      have hpow : Real.sqrt 2 ^ N ^ 2 ≤ Real.exp ((N : ℝ) ^ 2 / 2) := by
        calc Real.sqrt 2 ^ N ^ 2 ≤ Real.exp (1 / 2) ^ N ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg 2) hs2 (N ^ 2)
          _ = Real.exp (((N ^ 2 : ℕ) : ℝ) * (1 / 2)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp ((N : ℝ) ^ 2 / 2) := by push_cast; ring_nf
      calc Real.sqrt 2 ^ N ^ 2 * Real.exp (-((N : ℝ) ^ 2))
          ≤ Real.exp ((N : ℝ) ^ 2 / 2) * Real.exp (-((N : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = Real.exp (-((N : ℝ) ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
    exact hpb.trans (hsqrt2.trans hNfrob)
  let δ₀ : ℝ := (N : ℝ) ^ (-9 : ℝ)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hN_pos _
  have hδ₀_le : δ₀ ≤ 1 / 2 := by
    have h1 : (16 : ℝ) ≤ (N : ℝ) ^ (9 : ℕ) :=
      hN_ge16.trans (le_self_pow₀ (by linarith only [hN_ge16]) (by omega))
    dsimp only [δ₀]
    rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast,
      inv_le_comm₀ (pow_pos hN_pos 9) (by norm_num)]
    linarith only [h1]
  have h911 : (N : ℝ) ^ (9 : ℕ) * (N : ℝ) ^ (-11 : ℝ) = (N : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 9, ← Real.rpow_add hN_pos]; norm_num
  have h9le : 9 * (N : ℝ) ^ (-2 : ℝ) ≤ 1 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
      Real.rpow_natCast, ← div_eq_mul_inv, div_le_one (pow_pos hN_pos 2)]
    nlinarith only [hN_ge16]
  by_cases hh : δ₀ < δ
  · have hK_lt : (K : ℝ) < (N : ℝ) ^ (9 : ℕ) := by
      have hinv : δ₀ = ((N : ℝ) ^ (9 : ℕ))⁻¹ := by
        dsimp only [δ₀]
        rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      by_cases hK0 : K = 0
      · subst hK0; simp [pow_pos hN_pos 9]
      · have hlt := lt_of_lt_of_le
          (mul_lt_mul_of_pos_left hh (Nat.cast_pos.mpr (by omega))) hKδ
        rwa [hinv, ← div_eq_mul_inv, div_lt_one (pow_pos hN_pos 9)] at hlt
    have hsub : F_ou ⁻¹' BadTr ⊆ ⋃ k : Fin (K + 1),
        {p | ¬ ∀ a : Fin N,
          |eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k.val)
            (isHermitian_matrixOUChain δ _
              (isHermitian_gaussianEnsemble 2 N p.1) k.val) a| ≤ 3} := by
      intro p hp
      rcases hp with ⟨k, a, hgt⟩
      refine Set.mem_iUnion.mpr ⟨k, fun hall ↦ ?_⟩
      linarith only [hall a, hgt]
    calc (μ (F_ou ⁻¹' BadTr)).toReal
        = μ.real (F_ou ⁻¹' BadTr) := rfl
      _ ≤ μ.real (⋃ k : Fin (K + 1), _) := measureReal_mono hsub
      _ ≤ ∑ k : Fin (K + 1), μ.real _ := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _k : Fin (K + 1), (N : ℝ) ^ (-(D + 11)) :=
          Finset.sum_le_sum fun k _ ↦ hedge_step k.val (Nat.lt_succ_iff.mp k.isLt)
      _ = ((K + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(D + 11)) := by simp
      _ ≤ (2 * (N : ℝ) ^ (9 : ℕ)) * (N : ℝ) ^ (-(D + 11)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hN_pos _).le
          have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by linarith only [hN_ge16])
          push_cast; linarith only [hK_lt, h1]
      _ ≤ (N : ℝ) ^ (-D) := by
          rw [show (-(D + 11) : ℝ) = -D + (-11 : ℝ) by ring, Real.rpow_add hN_pos]
          have heq : 2 * (N : ℝ) ^ (9 : ℕ) * ((N : ℝ) ^ (-D) * (N : ℝ) ^ (-11 : ℝ)) =
              (2 * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (-D) := by rw [← h911]; ring
          rw [heq]
          have hp := Real.rpow_pos_of_pos hN_pos (-D)
          have hnn := (Real.rpow_pos_of_pos hN_pos (-2 : ℝ)).le
          nlinarith only [h9le, hp, hnn]
  · push Not at hh
    let L : ℕ := Nat.floor (δ₀ / δ)
    have hL_ge1 : 1 ≤ L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr ((one_le_div hδ0).mpr hh)).ne'
    have hLδ_le : (L : ℝ) * δ ≤ δ₀ := (le_div_iff₀ hδ0).mp (Nat.floor_le (by positivity))
    have hLδ_ge : δ₀ / 2 ≤ (L : ℝ) * δ := by
      have hlt : δ₀ / δ < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
      have hmul := (div_le_iff₀ hδ0).mp (show δ₀ / δ ≤ 2 * (L : ℝ) by linarith only [hlt, hL1])
      linarith only [hmul]
    let Q : ℕ := K / L
    have hQ_le : (Q : ℝ) ≤ 2 * (N : ℝ) ^ (9 : ℕ) := by
      have hreal : (Q : ℝ) * (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.div_mul_le_self K L)
      have hQL : (Q : ℝ) * ((L : ℝ) * δ) ≤ (K : ℝ) * δ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hreal hδ0.le
      have h1 : (Q : ℝ) * (δ₀ / 2) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hLδ_ge (Nat.cast_nonneg _)).trans (hQL.trans hKδ)
      have hinv : δ₀ = ((N : ℝ) ^ (9 : ℕ))⁻¹ := by
        dsimp only [δ₀]
        rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le, Real.rpow_natCast]
      rw [hinv] at h1
      have h2 : (Q : ℝ) / (2 * (N : ℝ) ^ (9 : ℕ)) ≤ 1 := by
        simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using h1
      exact (div_le_one (by positivity)).mp h2
    let R_noise : ℝ := (N : ℝ) ^ (-2 : ℝ) / 4
    have hR_pos : 0 < R_noise := by dsimp only [R_noise]; positivity
    let BadWin : Fin (Q + 1) → Set ((Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ)) := fun q ↦
      let k₀ := q.val * L
      let Lq := min L (K - k₀)
      {p | ¬ ∀ a : Fin N,
          |eigAsc (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k₀)
            (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) k₀) a| ≤ 3} ∪
      {p | 4 * (N : ℝ) < beyFrobSq
          (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) k₀)} ∪
      {p | ∃ m ≤ Lq,
          R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
            ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
              gaussianEnsemble 2 N (extendNoise p.2 (k₀ + j))‖}
    have hsub : F_ou ⁻¹' BadTr ⊆ ⋃ q : Fin (Q + 1), BadWin q := by
      intro p hp
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      rcases hp with ⟨k, a, hgt⟩
      have hk_le : k.val ≤ K := Nat.lt_succ_iff.mp k.isLt
      let q : Fin (Q + 1) := ⟨k.val / L, Nat.lt_succ_of_le (Nat.div_le_div_right hk_le)⟩
      have hgood := hnot q
      simp only [BadWin, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_lt,
        not_exists, not_and] at hgood
      rcases hgood with ⟨⟨hedge_q, hfrob_q⟩, hnoise_q⟩
      let k₀ : ℕ := q.val * L
      let m : ℕ := k.val % L
      have hkm : k₀ + m = k.val := by
        dsimp only [k₀, m, q]; rw [mul_comm]; exact Nat.div_add_mod k.val L
      have hm_le : m ≤ min L (K - k₀) := le_min (Nat.mod_lt k.val (by omega)).le (by omega)
      have hmδ_le : (m : ℝ) * δ ≤ (N : ℝ) ^ (-9 : ℝ) := by
        have hmL : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans hm_le (min_le_left _ _))
        exact (mul_le_mul_of_nonneg_right hmL hδ0.le).trans hLδ_le
      have htot := dyson_ou_window_edge_det hN16 hδ0.le hδ1
        (isHermitian_gaussianEnsemble 2 N p.1) hmδ_le a (hedge_q a) hfrob_q (hnoise_q m hm_le)
      have hsub_eig : ∀ {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
          A = B → eigAsc A hA a = eigAsc B hB a := by rintro A _ hA hB rfl; rfl
      have hsame : F_ou p k a = eigAsc
          (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1) (k₀ + m))
          (isHermitian_matrixOUChain δ _ (isHermitian_gaussianEnsemble 2 N p.1) (k₀ + m)) a :=
        hsub_eig _ _ (congrArg (matrixOUChain δ (extendNoise p.2) (gaussianEnsemble 2 N p.1))
          hkm.symm)
      rw [← hsame] at htot
      exact not_lt_of_ge htot hgt
    have hwin_bd : ∀ q : Fin (Q + 1), μ.real (BadWin q) ≤ 3 * (N : ℝ) ^ (-(D + 11)) := by
      intro q
      let k₀ : ℕ := q.val * L
      let Lq : ℕ := min L (K - k₀)
      have hk₀_le : k₀ ≤ K :=
        (Nat.mul_le_mul_right L (Nat.lt_succ_iff.mp q.isLt)).trans (Nat.div_mul_le_self K L)
      have h1 := hedge_step k₀ hk₀_le
      have h2 := hfrob_step k₀ hk₀_le
      have h3 : μ.real {p | ∃ m ≤ Lq,
          R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
            ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
              gaussianEnsemble 2 N (extendNoise p.2 (k₀ + j))‖} ≤ (N : ℝ) ^ (-(D + 11)) := by
        by_cases hLq0 : Lq = 0
        · have hempty : {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) | ∃ m ≤ Lq,
              R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
                ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                  gaussianEnsemble 2 N (extendNoise p.2 (k₀ + j))‖} = ∅ := by
            ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
              not_and, hLq0, Nat.le_zero]
            rintro m rfl
            simp only [Finset.range_zero, Finset.sum_empty, smul_zero, norm_zero, not_lt]
            exact hR_pos.le
          rw [hempty, measureReal_empty]
          exact (Real.rpow_pos_of_pos hN_pos _).le
        · have hLq_ge1 : 1 ≤ Lq := Nat.one_le_iff_ne_zero.mpr hLq0
          have hk₀Lq : k₀ + Lq ≤ K := by dsimp only [Lq]; omega
          have hLqδ_le : (Lq : ℝ) * δ ≤ δ₀ := by
            have hle : (Lq : ℝ) ≤ (L : ℝ) := by exact_mod_cast (min_le_left L (K - k₀))
            exact (mul_le_mul_of_nonneg_right hle hδ0.le).trans hLδ_le
          let E_noise : Set (Fin K → Fin N × Fin N → ℝ) :=
            {g | ∃ m ≤ Lq, R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
              ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                gaussianEnsemble 2 N (extendNoise g (k₀ + j))‖}
          have hpre : {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) | ∃ m ≤ Lq,
              R_noise < ‖((Real.sqrt δ : ℝ) : ℂ) • ∑ j ∈ Finset.range m,
                ((Real.sqrt (1 - δ) ^ (m - 1 - j) : ℝ) : ℂ) •
                  gaussianEnsemble 2 N (extendNoise p.2 (k₀ + j))‖} = Set.univ ×ˢ E_noise := by
            ext p; simp [E_noise]
          rw [hpre, Measure.real, Measure.prod_prod, measure_univ, one_mul]
          have hpb := prob_matrixOUChain_noise_window_gt_le (N := N) (by omega) hLq_ge1 hk₀Lq hδ0
            (hLqδ_le.trans hδ₀_le) hR_pos
          refine hpb.trans (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (by positivity)) hNnoise)
          have hden_le : 4 * (N : ℝ) * (Lq : ℝ) * δ ≤ 4 * (N : ℝ) * δ₀ := by
            rw [mul_assoc (4 * (N : ℝ))]
            exact mul_le_mul_of_nonneg_left hLqδ_le (by positivity)
          have hdiv_ge : R_noise ^ 2 / (4 * (N : ℝ) * δ₀) ≤
              R_noise ^ 2 / (4 * (N : ℝ) * (Lq : ℝ) * δ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
          have heq : R_noise ^ 2 / (4 * (N : ℝ) * δ₀) = (N : ℝ) ^ 4 / 64 := by
            dsimp only [R_noise, δ₀]
            have ha : ((N : ℝ) ^ (-2 : ℝ)) ^ 2 = (N : ℝ) ^ (-4 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (-2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]; norm_num
            have hb : (N : ℝ) * (N : ℝ) ^ (-9 : ℝ) = (N : ℝ) ^ (-8 : ℝ) := by
              rw [show (-8 : ℝ) = 1 + (-9 : ℝ) by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
            have hc : (N : ℝ) ^ (-4 : ℝ) / (N : ℝ) ^ (-8 : ℝ) = (N : ℝ) ^ (4 : ℕ) := by
              rw [← Real.rpow_sub hN_pos, show (-4 : ℝ) - (-8 : ℝ) = (4 : ℕ) by norm_num,
                Real.rpow_natCast]
            rw [div_pow, ha]
            calc (N : ℝ) ^ (-4 : ℝ) / 4 ^ 2 / (4 * (N : ℝ) * (N : ℝ) ^ (-9 : ℝ))
                = ((N : ℝ) ^ (-4 : ℝ) / ((N : ℝ) * (N : ℝ) ^ (-9 : ℝ))) / 64 := by ring
              _ = (N : ℝ) ^ 4 / 64 := by rw [hb, hc]
          rw [neg_div]; linarith only [hdiv_ge, heq]
      dsimp only [BadWin]
      exact (measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3) |>.trans_eq (by ring)
    calc (μ (F_ou ⁻¹' BadTr)).toReal
        = μ.real (F_ou ⁻¹' BadTr) := rfl
      _ ≤ μ.real (⋃ q : Fin (Q + 1), BadWin q) := measureReal_mono hsub
      _ ≤ ∑ q : Fin (Q + 1), μ.real (BadWin q) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _q : Fin (Q + 1), 3 * (N : ℝ) ^ (-(D + 11)) :=
          Finset.sum_le_sum fun q _ ↦ hwin_bd q
      _ = ((Q + 1 : ℕ) : ℝ) * (3 * (N : ℝ) ^ (-(D + 11))) := by simp
      _ ≤ (3 * (N : ℝ) ^ (9 : ℕ)) * (3 * (N : ℝ) ^ (-(D + 11))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (9 : ℕ) := one_le_pow₀ (by linarith only [hN_ge16])
          push_cast; linarith only [hQ_le, h1]
      _ ≤ (N : ℝ) ^ (-D) := by
          rw [show (-(D + 11) : ℝ) = -D + (-11 : ℝ) by ring, Real.rpow_add hN_pos]
          have heq : 3 * (N : ℝ) ^ (9 : ℕ) * (3 * ((N : ℝ) ^ (-D) * (N : ℝ) ^ (-11 : ℝ))) =
              (9 * (N : ℝ) ^ (-2 : ℝ)) * (N : ℝ) ^ (-D) := by rw [← h911]; ring
          rw [heq]
          have hp := Real.rpow_pos_of_pos hN_pos (-D)
          nlinarith only [h9le, hp]

/-- **Conditioned GUE trajectory spectral edge bound**: outside an initial-GUE event of
probability at most `N ^ (-D)`, the conditional trajectory failure probability of
`∀ k ≤ K, ∀ a, |z_k a| ≤ 4` under `dysonChainMeasure N K` is at most `N ^ (-D)`. -/
theorem prob_dysonChain_gue_edge_bound_conditioned {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ (K : ℕ) (δ : ℝ),
      0 < δ → δ ≤ 1 / 2 → (K : ℝ) * δ ≤ 1 →
      (gaussianMatrixMeasure N).real
        {g₀ | (N : ℝ) ^ (-D) < (dysonChainMeasure N K).real
          {g | ¬ ∀ k ≤ K, ∀ a : Fin N,
            |dysonChain δ (extendNoise g)
              (eigAsc (gaussianEnsemble 2 N g₀)
                (isHermitian_gaussianEnsemble 2 N g₀)) k a| ≤ 4}} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀, hjoint⟩ :=
    prob_dysonChain_gue_edge_bound_compl_le (D := 2 * D) (by linarith)
  refine ⟨N₀, hN₀, fun N hN K δ hδ0 hδ1 hKδ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let E : Set ((Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ)) :=
    {p | ¬ ∀ k ≤ K, ∀ a : Fin N,
      |dysonChain δ (extendNoise p.2)
        (eigAsc (gaussianEnsemble 2 N p.1) (isHermitian_gaussianEnsemble 2 N p.1)) k a| ≤ 4}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ k : Fin (K + 1), ⋃ a : Fin N,
        {p : (Fin N × Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) |
          (4 : ℝ) < |dysonChain δ (extendNoise p.2)
            (eigAsc (gaussianEnsemble 2 N p.1)
              (isHermitian_gaussianEnsemble 2 N p.1)) k.val a|} := by
      ext p; simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]; push Not
      exact ⟨fun ⟨k, hk, a, hgt⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le hk⟩, a, hgt⟩,
        fun ⟨k, a, hgt⟩ ↦ ⟨k.val, Nat.lt_succ_iff.mp k.isLt, a, hgt⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun a ↦
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp
          ((measurable_pi_apply a).comp (measurable_dysonChain_prod N K δ k.val)))
  let φ : (Fin N × Fin N → ℝ) → ℝ≥0∞ := fun g₀ ↦ dysonChainMeasure N K (Prod.mk g₀ ⁻¹' E)
  let c : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) ^ (-D))
  have hc_pos : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hN_pos _
  have hsub : {g₀ : Fin N × Fin N → ℝ |
      (N : ℝ) ^ (-D) < (dysonChainMeasure N K).real (Prod.mk g₀ ⁻¹' E)} ⊆
      {g₀ | c ≤ φ g₀} := by
    intro g₀ hg₀
    simp only [Set.mem_ofPred_eq, Measure.real] at hg₀ ⊢
    calc c = ENNReal.ofReal ((N : ℝ) ^ (-D)) := rfl
      _ ≤ ENNReal.ofReal (φ g₀).toReal := ENNReal.ofReal_le_ofReal hg₀.le
      _ = φ g₀ := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hmarkov : c * gaussianMatrixMeasure N {g₀ | c ≤ φ g₀} ≤
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) E := by
    rw [Measure.prod_apply hE_meas]
    exact mul_meas_ge_le_lintegral₀ (measurable_measure_prodMk_left hE_meas).aemeasurable c
  have hjb : ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) E ≤
      ENNReal.ofReal ((N : ℝ) ^ (-(2 * D))) := by
    have h1 := hjoint N hN K δ hδ0 hδ1 hKδ
    have hne : ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K)) E ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal h1
  have htot := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmarkov.trans hjb)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hN_pos _).le] at htot
  have hsq : (N : ℝ) ^ (-(2 * D)) = (N : ℝ) ^ (-D) * (N : ℝ) ^ (-D) := by
    rw [← Real.rpow_add hN_pos]; congr 1; ring
  rw [hsq] at htot
  exact (measureReal_mono hsub).trans (le_of_mul_le_mul_left htot hc_pos)

end DysonEdgeBound

/-! ### Section 2: Bulk geometry and universal `polyWeight` operator-drift-Itô bound -/

section BulkGeometryAndWeightDrift

/-- Minimum semicircle density on the bulk window `[semicircleQuantile (κ' / 4),
-semicircleQuantile (κ' / 4)]`. -/
noncomputable def bulkMinDensity (κ' : ℝ) : ℝ :=
  stdSemicircleDensity (semicircleQuantile (κ' / 4))

@[simp] theorem bulkMinDensity_def (κ' : ℝ) :
    bulkMinDensity κ' = stdSemicircleDensity (semicircleQuantile (κ' / 4)) := rfl

/-- `bulkMinDensity κ'` is strictly positive for `κ' ∈ (0, 1/2)`. -/
theorem bulkMinDensity_pos {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bulkMinDensity κ' := by
  rw [bulkMinDensity_def, stdSemicircleDensity_pos_iff]
  exact semicircleQuantile_mem_Ioo ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩

/-- `bulkMinDensity κ'` is at most `π⁻¹`. -/
theorem bulkMinDensity_le_inv_pi (κ' : ℝ) : bulkMinDensity κ' ≤ Real.pi⁻¹ := by
  rw [bulkMinDensity_def]; exact stdSemicircleDensity_le_inv_pi _

/-- Semicircle CDF increment bounds on `[semicircleQuantile (κ'/4), -semicircleQuantile (κ'/4)]`. -/
private lemma cdf_semicircle_sub_bounds_dg {κ' a b : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha : semicircleQuantile (κ' / 4) ≤ a) (hb : b ≤ -semicircleQuantile (κ' / 4)) (hab : a ≤ b) :
    bulkMinDensity κ' * (b - a) ≤ cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a ∧
    cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a ≤ (b - a) / Real.pi := by
  have hq_neg : semicircleQuantile (κ' / 4) < 0 := by
    have h0 : semicircleQuantile (1 / 2) = 0 := by
      have h := semicircleQuantile_one_sub (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num at h; linarith
    rw [← h0]
    exact strictMonoOn_semicircleQuantile ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩
      ⟨by norm_num, by norm_num⟩ (by linarith [hκ'.2])
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x :=
    fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_stdSemicircleDensity.intervalIntegrable a b)]
  refine ⟨?_, ?_⟩
  · calc bulkMinDensity κ' * (b - a)
        = ∫ _x in a..b, bulkMinDensity κ' := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in a..b, stdSemicircleDensity x := by
            refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
              (continuous_stdSemicircleDensity.intervalIntegrable a b) fun x hx ↦ ?_
            rw [bulkMinDensity_def, stdSemicircleDensity_def, stdSemicircleDensity_def]
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
            have h1 : |x| ≤ -semicircleQuantile (κ' / 4) :=
              abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
            have h2 := pow_le_pow_left₀ (abs_nonneg x) h1 2
            rw [sq_abs, neg_sq] at h2; linarith
  · calc ∫ x in a..b, stdSemicircleDensity x
        ≤ ∫ _x in a..b, Real.pi⁻¹ :=
          intervalIntegral.integral_mono_on hab
            (continuous_stdSemicircleDensity.intervalIntegrable a b) intervalIntegrable_const
            fun x _ ↦ stdSemicircleDensity_le_inv_pi x
      _ = (b - a) / Real.pi := by
          rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

/-- Two-sided bulk semicircle classical-location spacing on `[(κ'/2) N, (1 - κ'/2) N]`. -/
theorem semicircleClassicalLocation_sub_bounds {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 4 ≤ κ' * (N : ℝ)) {x y : Fin N}
    (hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1) (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))
    (hy1 : (κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1) (hy2 : (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)) :
    Real.pi * idxDist x y / (N : ℝ) ≤
      |semicircleClassicalLocation N x.rev - semicircleClassicalLocation N y.rev| ∧
    |semicircleClassicalLocation N x.rev - semicircleClassicalLocation N y.rev| ≤
      idxDist x y / ((N : ℝ) * bulkMinDensity κ') := by
  have hN_pos : (0 : ℝ) < N := by
    have : (0 : ℝ) < κ' * (N : ℝ) := by linarith
    exact pos_of_mul_pos_right this hκ'.1.le
  have hρ_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  have hγ_eq : ∀ a : Fin N, semicircleClassicalLocation N a.rev =
      semicircleQuantile (((a.val : ℝ) + 1 / 2) / (N : ℝ)) := fun a ↦ by
    have hrev : (a.rev.val : ℝ) = (N : ℝ) - 1 - (a.val : ℝ) := by
      rw [Fin.val_rev, Nat.cast_sub a.isLt, Nat.cast_succ]; ring
    rw [semicircleClassicalLocation_def, hrev]
    congr 1; field_simp [hN_pos.ne']; ring
  have hu_qlo : κ' / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩
  have hu_qhi : 1 - κ' / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hκ'.2], by linarith [hκ'.1]⟩
  have hmem : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      (((a.val : ℝ) + 1 / 2) / (N : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      semicircleQuantile (κ' / 4) ≤ semicircleClassicalLocation N a.rev ∧
      semicircleClassicalLocation N a.rev ≤ -semicircleQuantile (κ' / 4) := fun a ha1 ha2 ↦ by
    have hlo : κ' / 4 ≤ ((a.val : ℝ) + 1 / 2) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; linarith only [ha1, hκN]
    have hhi : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 - κ' / 4 := by
      rw [div_le_iff₀ hN_pos]; linarith only [ha2, hκN]
    have hum : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hlo, hκ'.1], by linarith [hhi, hκ'.1]⟩
    refine ⟨hum, ?_, ?_⟩
    · rw [hγ_eq]; exact strictMonoOn_semicircleQuantile.monotoneOn hu_qlo hum hlo
    · rw [hγ_eq, ← semicircleQuantile_one_sub hu_qlo]
      exact strictMonoOn_semicircleQuantile.monotoneOn hum hu_qhi hhi
  have hord : ∀ a b : Fin N, a ≤ b →
      (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 → (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      (κ' / 2) * (N : ℝ) ≤ (b.val : ℝ) + 1 → (b.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      Real.pi * idxDist a b / (N : ℝ) ≤
        semicircleClassicalLocation N b.rev - semicircleClassicalLocation N a.rev ∧
      semicircleClassicalLocation N b.rev - semicircleClassicalLocation N a.rev ≤
        idxDist a b / ((N : ℝ) * bulkMinDensity κ') := fun a b hab ha1 ha2 hb1 hb2 ↦ by
    obtain ⟨hua, hga_lo, _⟩ := hmem a ha1 ha2
    obtain ⟨hub, _, hgb_hi⟩ := hmem b hb1 hb2
    have hab_r : (a.val : ℝ) ≤ (b.val : ℝ) := Nat.cast_le.mpr hab
    have hdist : idxDist a b = (b.val : ℝ) - (a.val : ℝ) := by
      rw [idxDist_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab_r)]
    have hule : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ≤ ((b.val : ℝ) + 1 / 2) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have hγle : semicircleClassicalLocation N a.rev ≤ semicircleClassicalLocation N b.rev := by
      rw [hγ_eq a, hγ_eq b]; exact strictMonoOn_semicircleQuantile.monotoneOn hua hub hule
    obtain ⟨hlo, hhi⟩ := cdf_semicircle_sub_bounds_dg hκ' hga_lo hgb_hi hγle
    have hcdf : cdf (semicircleReal 0 1) (semicircleClassicalLocation N b.rev) -
        cdf (semicircleReal 0 1) (semicircleClassicalLocation N a.rev) = idxDist a b / (N : ℝ) := by
      rw [hγ_eq b, hγ_eq a, cdf_semicircleQuantile hub, cdf_semicircleQuantile hua, hdist]
      field_simp [hN_pos.ne']; ring
    rw [hcdf] at hlo hhi
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ Real.pi_pos] at hhi
      have hmul : idxDist a b / (N : ℝ) * Real.pi = Real.pi * idxDist a b / (N : ℝ) := by ring
      linarith only [hhi, hmul]
    · rw [le_div_iff₀ (mul_pos hN_pos hρ_pos)]
      have hmul := (le_div_iff₀ hN_pos).mp hlo
      linarith only [hmul]
  rcases le_total x y with hxy | hyx
  · obtain ⟨h1, h2⟩ := hord x y hxy hx1 hx2 hy1 hy2
    have hnn : 0 ≤ semicircleClassicalLocation N y.rev - semicircleClassicalLocation N x.rev :=
      le_trans (div_nonneg (mul_nonneg Real.pi_pos.le (idxDist_nonneg x y)) hN_pos.le) h1
    rw [abs_sub_comm, abs_of_nonneg hnn]; exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := hord y x hyx hy1 hy2 hx1 hx2
    have hnn : 0 ≤ semicircleClassicalLocation N x.rev - semicircleClassicalLocation N y.rev :=
      le_trans (div_nonneg (mul_nonneg Real.pi_pos.le (idxDist_nonneg y x)) hN_pos.le) h1
    rw [abs_of_nonneg hnn, idxDist_comm]; exact ⟨h1, h2⟩

/-- Under bulk rigidity `|z a - γ_a| ≤ δ` on `[(κ'/2) N, (1 - κ'/2) N]`, any two bulk indices with
`2 * N * δ ≤ idxDist x y` satisfy `idxDist x y / N ≤ |z x - z y|`. -/
theorem abs_sub_ge_idxDist_div_N {κ' δ : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 4 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ}
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {x y : Fin N}
    (hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1) (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))
    (hy1 : (κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1) (hy2 : (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))
    (hsep : 2 * (N : ℝ) * δ ≤ idxDist x y) :
    idxDist x y / (N : ℝ) ≤ |z x - z y| := by
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκ'.1.le
  have hγ := (semicircleClassicalLocation_sub_bounds hκ' hκN hx1 hx2 hy1 hy2).1
  have hrx := hrig x hx1 hx2
  have hry := hrig y hy1 hy2
  have htri : |semicircleClassicalLocation N x.rev - semicircleClassicalLocation N y.rev| ≤
      |z x - z y| + |z x - semicircleClassicalLocation N x.rev| +
      |z y - semicircleClassicalLocation N y.rev| := by
    have heq : semicircleClassicalLocation N x.rev - semicircleClassicalLocation N y.rev =
        (z x - z y) - (z x - semicircleClassicalLocation N x.rev) +
        (z y - semicircleClassicalLocation N y.rev) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h2δ : 2 * δ ≤ idxDist x y / (N : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [hsep])
  have h2d : 2 * (idxDist x y / (N : ℝ)) ≤ Real.pi * idxDist x y / (N : ℝ) := by
    have hnn : 0 ≤ idxDist x y / (N : ℝ) := div_nonneg (idxDist_nonneg _ _) hN_pos.le
    rw [mul_div_assoc]; nlinarith only [hpi, hnn]
  linarith only [hγ, hrx, hry, htri, h2δ, h2d]

/-- Under monotone `z` and bulk rigidity on `[(κ'/2) N, (1 - κ'/2) N]` (`δ ≤ κ' / 8`,
`16 ≤ κ' * N`), any bulk index `x ∈ [κ' N, (1 - κ') N]` and outer index
`y ∉ [(κ'/2) N, (1 - κ'/2) N]` satisfy `κ' / 4 ≤ |z x - z y|`. -/
theorem abs_sub_ge_of_bulk_edge {κ' δ : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 16 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz : Monotone z)
    (hδ : δ ≤ κ' / 8)
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {x y : Fin N}
    (hx1 : κ' * (N : ℝ) ≤ (x.val : ℝ) + 1) (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    (hy : ¬ ((κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧ (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))) :
    κ' / 4 ≤ |z x - z y| := by
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκ'.1.le
  have hκ4 : 4 ≤ κ' * (N : ℝ) := by linarith only [hκN]
  have hx1' : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 := by linarith only [hx1, hκN]
  have hx2' : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by linarith only [hx2, hκN]
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  by_cases hyl : (y.val : ℝ) + 1 < (κ' / 2) * (N : ℝ)
  · let m : ℕ := Nat.ceil ((κ' / 2) * (N : ℝ))
    have hm_ge : (κ' / 2) * (N : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hm_lt : (m : ℝ) < (κ' / 2) * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith only [hκN])
    have hm_ge1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ (m : ℝ) := by linarith only [hm_ge, hκN]
      exact_mod_cast this
    have hm_leN : m ≤ N := by
      have : (m : ℝ) ≤ (N : ℝ) := by nlinarith only [hm_lt, hκN, hκ'.2]
      exact_mod_cast this
    let a : Fin N := ⟨m - 1, by omega⟩
    have ha_val : (a.val : ℝ) + 1 = (m : ℝ) := by
      change ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ); rw [Nat.cast_sub hm_ge1]; ring
    have ha1 : (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 := by rw [ha_val]; exact hm_ge
    have ha2 : (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
      rw [ha_val]; nlinarith only [hm_lt, hκN, hκ'.2]
    have hy_le : y ≤ a := by
      change y.val ≤ m - 1
      have : (y.val : ℝ) + 1 < (m : ℝ) := lt_of_lt_of_le hyl hm_ge
      have hnat : y.val + 1 < m := by exact_mod_cast this
      omega
    have ha_lt_x : a ≤ x := by
      change m - 1 ≤ x.val
      have : (m : ℝ) ≤ (x.val : ℝ) + 1 := by linarith only [hm_lt, hx1, hκN]
      have hnat : m ≤ x.val + 1 := by exact_mod_cast this
      omega
    have hdist_ge : (κ' / 4) * (N : ℝ) ≤ idxDist x a := by
      rw [idxDist_def]
      have hle : (a.val : ℝ) ≤ (x.val : ℝ) := Nat.cast_le.mpr ha_lt_x
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [hx1, ha_val, hm_lt, hκN]
    have hγ := (semicircleClassicalLocation_sub_bounds hκ' hκ4 hx1' hx2' ha1 ha2).1
    have hγ_pos : semicircleClassicalLocation N a.rev ≤ semicircleClassicalLocation N x.rev := by
      have h1 : ((a.val : ℝ) + 1 / 2) / (N : ℝ) ≤ ((x.val : ℝ) + 1 / 2) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr ha_lt_x]) hN_pos.le
      have hrev_eq : ∀ b : Fin N, semicircleClassicalLocation N b.rev =
          semicircleQuantile (((b.val : ℝ) + 1 / 2) / (N : ℝ)) := fun b ↦ by
        have hr : (b.rev.val : ℝ) = (N : ℝ) - 1 - (b.val : ℝ) := by
          rw [Fin.val_rev, Nat.cast_sub b.isLt, Nat.cast_succ]; ring
        rw [semicircleClassicalLocation_def, hr]; congr 1; field_simp [hN_pos.ne']; ring
      rw [hrev_eq a, hrev_eq x]
      refine strictMonoOn_semicircleQuantile.monotoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ h1
      · rw [div_lt_one hN_pos]; linarith only [ha2, hκN]
      · rw [div_lt_one hN_pos]; linarith only [hx2', hκN]
    rw [abs_of_nonneg (sub_nonneg.mpr hγ_pos)] at hγ
    have hgap_γ : κ' / 2 ≤ semicircleClassicalLocation N x.rev -
        semicircleClassicalLocation N a.rev := by
      have h1 : κ' / 4 ≤ idxDist x a / (N : ℝ) :=
        (le_div_iff₀ hN_pos).mpr (by linarith only [hdist_ge])
      have h2 : 2 * (idxDist x a / (N : ℝ)) ≤ Real.pi * idxDist x a / (N : ℝ) := by
        rw [mul_div_assoc]; nlinarith only [hpi, div_nonneg (idxDist_nonneg x a) hN_pos.le]
      linarith only [h1, h2, hγ]
    have hza := (abs_le.mp (hrig a ha1 ha2)).2
    have hzx := (abs_le.mp (hrig x hx1' hx2')).1
    have hzy : z y ≤ z a := hz hy_le
    have hdiff : κ' / 4 ≤ z x - z y := by linarith only [hgap_γ, hza, hzx, hzy, hδ]
    rw [abs_of_nonneg (by linarith only [hdiff, hκ'.1])]; exact hdiff
  · push Not at hyl
    have hyr : (1 - κ' / 2) * (N : ℝ) < (y.val : ℝ) + 1 := by
      by_contra hle; exact hy ⟨hyl, not_lt.mp hle⟩
    let m : ℕ := Nat.floor ((1 - κ' / 2) * (N : ℝ))
    have hm_le : (m : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) :=
      Nat.floor_le (by nlinarith only [hκN, hκ'.2])
    have hm_gt : (1 - κ' / 2) * (N : ℝ) - 1 < (m : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - κ' / 2) * (N : ℝ))]
    have hm_ge1 : 1 ≤ m := by
      have : (1 : ℝ) ≤ (m : ℝ) := by nlinarith only [hm_gt, hκN, hκ'.2]
      exact_mod_cast this
    have hm_leN : m ≤ N := by
      have : (m : ℝ) ≤ (N : ℝ) := by nlinarith only [hm_le, hκN, hκ'.1]
      exact_mod_cast this
    let a : Fin N := ⟨m - 1, by omega⟩
    have ha_val : (a.val : ℝ) + 1 = (m : ℝ) := by
      change ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ); rw [Nat.cast_sub hm_ge1]; ring
    have ha1 : (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 := by
      rw [ha_val]; nlinarith only [hm_gt, hκN, hκ'.2]
    have ha2 : (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by rw [ha_val]; exact hm_le
    have ha_le_y : a ≤ y := by
      change m - 1 ≤ y.val
      have : (m : ℝ) < (y.val : ℝ) + 1 := lt_of_le_of_lt hm_le hyr
      have hnat : m < y.val + 1 := by exact_mod_cast this
      omega
    have hx_le_a : x ≤ a := by
      change x.val ≤ m - 1
      have : (x.val : ℝ) + 1 ≤ (m : ℝ) := by linarith only [hx2, hm_gt, hκN]
      have hnat : x.val + 1 ≤ m := by exact_mod_cast this
      omega
    have hdist_ge : (κ' / 4) * (N : ℝ) ≤ idxDist x a := by
      rw [idxDist_def]
      have hle : (x.val : ℝ) ≤ (a.val : ℝ) := Nat.cast_le.mpr hx_le_a
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith only [hx2, ha_val, hm_gt, hκN]
    have hγ := (semicircleClassicalLocation_sub_bounds hκ' hκ4 hx1' hx2' ha1 ha2).1
    have hγ_pos : semicircleClassicalLocation N x.rev ≤ semicircleClassicalLocation N a.rev := by
      have h1 : ((x.val : ℝ) + 1 / 2) / (N : ℝ) ≤ ((a.val : ℝ) + 1 / 2) / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hx_le_a]) hN_pos.le
      have hrev_eq : ∀ b : Fin N, semicircleClassicalLocation N b.rev =
          semicircleQuantile (((b.val : ℝ) + 1 / 2) / (N : ℝ)) := fun b ↦ by
        have hr : (b.rev.val : ℝ) = (N : ℝ) - 1 - (b.val : ℝ) := by
          rw [Fin.val_rev, Nat.cast_sub b.isLt, Nat.cast_succ]; ring
        rw [semicircleClassicalLocation_def, hr]; congr 1; field_simp [hN_pos.ne']; ring
      rw [hrev_eq x, hrev_eq a]
      refine strictMonoOn_semicircleQuantile.monotoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ h1
      · rw [div_lt_one hN_pos]; linarith only [hx2', hκN]
      · rw [div_lt_one hN_pos]; linarith only [ha2, hκN]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hγ_pos)] at hγ
    have hgap_γ : κ' / 2 ≤ semicircleClassicalLocation N a.rev -
        semicircleClassicalLocation N x.rev := by
      have h1 : κ' / 4 ≤ idxDist x a / (N : ℝ) :=
        (le_div_iff₀ hN_pos).mpr (by linarith only [hdist_ge])
      have h2 : 2 * (idxDist x a / (N : ℝ)) ≤ Real.pi * idxDist x a / (N : ℝ) := by
        rw [mul_div_assoc]; nlinarith only [hpi, div_nonneg (idxDist_nonneg x a) hN_pos.le]
      linarith only [h1, h2, hγ]
    have hza := (abs_le.mp (hrig a ha1 ha2)).1
    have hzx := (abs_le.mp (hrig x hx1' hx2')).2
    have hzy : z a ≤ z y := hz ha_le_y
    have hdiff : κ' / 4 ≤ z y - z x := by linarith only [hgap_γ, hza, hzx, hzy, hδ]
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hdiff, hκ'.1])]; exact hdiff

/-- Lower bound for `dysonRate z x y` on the bulk window `[(κ'/2) N, (1 - κ'/2) N]` matching the
hypothesis of `nash_l2_le_add`. -/
theorem dysonRate_lower_of_rigidity {κ' δ R_min : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 4 ≤ κ' * (N : ℝ)) (hR_min : 0 < R_min) (hNδ : (N : ℝ) * δ ≤ R_min)
    {z : Fin N → ℝ} (hz_sm : StrictMono z)
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {x y : Fin N} (hxy : x ≠ y)
    (hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1) (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))
    (hy1 : (κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1) (hy2 : (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)) :
    (N : ℝ) * (bulkMinDensity κ' ^ 2 / 2) / (idxDist x y ^ 2 + R_min ^ 2) ≤ dysonRate z x y := by
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκ'.1.le
  have hρ_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  have hρ_le : bulkMinDensity κ' ≤ 1 / 2 := by
    calc bulkMinDensity κ' ≤ Real.pi⁻¹ := bulkMinDensity_le_inv_pi κ'
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) Real.two_le_pi
      _ = 1 / 2 := by norm_num
  have hγ := (semicircleClassicalLocation_sub_bounds hκ' hκN hx1 hx2 hy1 hy2).2
  have hrx := hrig x hx1 hx2
  have hry := hrig y hy1 hy2
  have hdiff : |z x - z y| ≤ idxDist x y / ((N : ℝ) * bulkMinDensity κ') + 2 * R_min / (N : ℝ) := by
    have htri : |z x - z y| ≤ |semicircleClassicalLocation N x.rev -
        semicircleClassicalLocation N y.rev| +
        |z x - semicircleClassicalLocation N x.rev| +
        |z y - semicircleClassicalLocation N y.rev| := by
      have heq : z x - z y =
          (semicircleClassicalLocation N x.rev - semicircleClassicalLocation N y.rev) +
          (z x - semicircleClassicalLocation N x.rev) -
          (z y - semicircleClassicalLocation N y.rev) := by ring
      rw [heq]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hδ_le : δ ≤ R_min / (N : ℝ) := (le_div_iff₀ hN_pos).mpr (by linarith only [hNδ])
    have h2r : 2 * (R_min / (N : ℝ)) = 2 * R_min / (N : ℝ) := by ring
    linarith only [htri, hγ, hrx, hry, hδ_le, h2r]
  have hsq : (z x - z y) ^ 2 ≤
      (2 / ((N : ℝ) ^ 2 * bulkMinDensity κ' ^ 2)) * (idxDist x y ^ 2 + R_min ^ 2) := by
    have h1 : (z x - z y) ^ 2 ≤
        (idxDist x y / ((N : ℝ) * bulkMinDensity κ') + 2 * R_min / (N : ℝ)) ^ 2 := by
      rw [← sq_abs (z x - z y)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have h2 : (idxDist x y / ((N : ℝ) * bulkMinDensity κ') + 2 * R_min / (N : ℝ)) ^ 2 ≤
        2 * (idxDist x y / ((N : ℝ) * bulkMinDensity κ')) ^ 2 + 2 * (2 * R_min / (N : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (idxDist x y / ((N : ℝ) * bulkMinDensity κ') - 2 * R_min / (N : ℝ))]
    have h4ρ : 4 * bulkMinDensity κ' ^ 2 ≤ 1 := by nlinarith only [hρ_pos, hρ_le]
    have h3 : 2 * (idxDist x y / ((N : ℝ) * bulkMinDensity κ')) ^ 2 +
          2 * (2 * R_min / (N : ℝ)) ^ 2 ≤
        (2 / ((N : ℝ) ^ 2 * bulkMinDensity κ' ^ 2)) * (idxDist x y ^ 2 + R_min ^ 2) := by
      have heq : 2 * (idxDist x y / ((N : ℝ) * bulkMinDensity κ')) ^ 2 +
            2 * (2 * R_min / (N : ℝ)) ^ 2 =
          (2 / ((N : ℝ) ^ 2 * bulkMinDensity κ' ^ 2)) *
            (idxDist x y ^ 2 + (4 * bulkMinDensity κ' ^ 2) * R_min ^ 2) := by
        field_simp [hN_pos.ne', hρ_pos.ne']; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith only [h4ρ, sq_nonneg R_min]
    linarith only [h1, h2, h3]
  rw [dysonRate_of_ne z hxy]
  have hzx : z x ≠ z y := hz_sm.injective.ne hxy
  have hpos_den : 0 < (N : ℝ) * (z x - z y) ^ 2 :=
    mul_pos hN_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hzx))
  rw [div_le_iff₀ (by positivity : 0 < idxDist x y ^ 2 + R_min ^ 2),
    mul_comm (((N : ℝ) * (z x - z y) ^ 2)⁻¹), le_mul_inv_iff₀ hpos_den]
  have hrew : (N : ℝ) * (bulkMinDensity κ' ^ 2 / 2) * ((N : ℝ) * (z x - z y) ^ 2) =
      ((N : ℝ) ^ 2 * bulkMinDensity κ' ^ 2 / 2) * (z x - z y) ^ 2 := by ring
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hsq
    (show (0 : ℝ) ≤ (N : ℝ) ^ 2 * bulkMinDensity κ' ^ 2 / 2 by positivity)
  have hsimp : (N : ℝ) ^ 2 * bulkMinDensity κ' ^ 2 / 2 *
      (2 / ((N : ℝ) ^ 2 * bulkMinDensity κ' ^ 2) * (idxDist x y ^ 2 + R_min ^ 2)) =
      idxDist x y ^ 2 + R_min ^ 2 := by field_simp [hN_pos.ne', hρ_pos.ne']
  linarith only [hmul, hsimp]

/-- Elementary telescoping tail sum `∑_{k=L+1}^{M} k⁻² ≤ L⁻¹` (`1 ≤ L`). -/
private lemma sum_inv_sq_Ioc_le_dg (L M : ℕ) (hL : 1 ≤ L) :
    ∑ k ∈ Finset.Ioc L M, ((k : ℝ) ^ 2)⁻¹ ≤ (L : ℝ)⁻¹ := by
  have htele : ∀ n : ℕ,
      ∑ k ∈ Finset.Ioc L (L + n), ((k : ℝ) ^ 2)⁻¹ ≤ (L : ℝ)⁻¹ - ((L + n : ℕ) : ℝ)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : Finset.Ioc L (L + (n + 1)) = insert (L + n + 1) (Finset.Ioc L (L + n)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : L + n + 1 ∉ Finset.Ioc L (L + n) := by simp
      rw [hsub, Finset.sum_insert hnot]
      have h1 : (0 : ℝ) < (L + n : ℕ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < (L + n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hstep : (((L + n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          ((L + n : ℕ) : ℝ)⁻¹ - ((L + n + 1 : ℕ) : ℝ)⁻¹ := by
        have hrhs : ((L + n : ℕ) : ℝ)⁻¹ - ((L + n + 1 : ℕ) : ℝ)⁻¹ =
            (((L + n : ℕ) : ℝ) * ((L + n + 1 : ℕ) : ℝ))⁻¹ := by
          have hc : ((L + n + 1 : ℕ) : ℝ) = ((L + n : ℕ) : ℝ) + 1 := by push_cast; ring
          field_simp [h1.ne', h2.ne']; linarith
        rw [hrhs]
        refine inv_anti₀ (mul_pos h1 h2) ?_
        have hc : ((L + n + 1 : ℕ) : ℝ) = ((L + n : ℕ) : ℝ) + 1 := by push_cast; ring
        nlinarith [h1, hc]
      have hcast : ((L + (n + 1) : ℕ) : ℝ) = ((L + n + 1 : ℕ) : ℝ) := by norm_cast
      rw [hcast]; linarith only [ih, hstep]
  by_cases hM : M ≤ L
  · have hemp : Finset.Ioc L M = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hM)
    rw [hemp, Finset.sum_empty]; positivity
  · push Not at hM
    have hEq : M = L + (M - L) := by omega
    rw [hEq]
    have hnn : (0 : ℝ) ≤ ((L + (M - L) : ℕ) : ℝ)⁻¹ := by positivity
    linarith only [htele (M - L), hnn]

/-- Inverse-square tail sum over indices at distance `> L` from `x`. -/
theorem sum_inv_sq_idxDist_gt_le {N : ℕ} (x : Fin N) (L : ℕ) (hL : 1 ≤ L) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))),
      (idxDist x y ^ 2)⁻¹ ≤ 2 / (L : ℝ) := by
  let S := Finset.univ.filter (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)))
  let Sr := S.filter (fun y : Fin N ↦ x.val < y.val)
  let Sl := S.filter (fun y : Fin N ↦ ¬ x.val < y.val)
  have hsplit : ∑ y ∈ S, (idxDist x y ^ 2)⁻¹ =
      (∑ y ∈ Sr, (idxDist x y ^ 2)⁻¹) + (∑ y ∈ Sl, (idxDist x y ^ 2)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not S (fun y : Fin N ↦ x.val < y.val) _).symm
  have hr : ∑ y ∈ Sr, (idxDist x y ^ 2)⁻¹ ≤ (L : ℝ)⁻¹ := by
    let f : Fin N → ℕ := fun y ↦ y.val - x.val
    have hinj : Set.InjOn f Sr := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Sr] at ha hb
      exact Fin.ext (by dsimp only [f] at hab; omega)
    have hsub : Sr.image f ⊆ Finset.Ioc L N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sr, S] at hy
      have hna : Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) = y.val - x.val := by omega
      simp only [Finset.mem_Ioc, f]; omega
    have hcongr : ∑ y ∈ Sr, (idxDist x y ^ 2)⁻¹ = ∑ y ∈ Sr, ((f y : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [Finset.mem_filter, Sr] at hy
      have hd : idxDist x y = (f y : ℝ) := by
        rw [idxDist_def, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hy.2.le)),
          Nat.cast_sub hy.2.le]
      rw [hd]
    calc ∑ y ∈ Sr, (idxDist x y ^ 2)⁻¹
        = ∑ y ∈ Sr, ((f y : ℝ) ^ 2)⁻¹ := hcongr
      _ = ∑ k ∈ Sr.image f, ((k : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image (f := fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) (by simpa using hinj)).symm
      _ ≤ ∑ k ∈ Finset.Ioc L N, ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ (L : ℝ)⁻¹ := sum_inv_sq_Ioc_le_dg L N hL
  have hl : ∑ y ∈ Sl, (idxDist x y ^ 2)⁻¹ ≤ (L : ℝ)⁻¹ := by
    let g : Fin N → ℕ := fun y ↦ x.val - y.val
    have hinj : Set.InjOn g Sl := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter, Sl] at ha hb
      exact Fin.ext (by dsimp only [g] at hab; omega)
    have hsub : Sl.image g ⊆ Finset.Ioc L N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sl, S] at hy
      have hna : Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) = x.val - y.val := by omega
      simp only [Finset.mem_Ioc, g]; omega
    have hcongr : ∑ y ∈ Sl, (idxDist x y ^ 2)⁻¹ = ∑ y ∈ Sl, ((g y : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [Finset.mem_filter, Sl] at hy
      have hle : y.val ≤ x.val := not_lt.mp hy.2
      have hd : idxDist x y = (g y : ℝ) := by
        rw [idxDist_def, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), Nat.cast_sub hle]
      rw [hd]
    calc ∑ y ∈ Sl, (idxDist x y ^ 2)⁻¹
        = ∑ y ∈ Sl, ((g y : ℝ) ^ 2)⁻¹ := hcongr
      _ = ∑ k ∈ Sl.image g, ((k : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image (f := fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) (by simpa using hinj)).symm
      _ ≤ ∑ k ∈ Finset.Ioc L N, ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ ≤ (L : ℝ)⁻¹ := sum_inv_sq_Ioc_le_dg L N hL
  have h2 : (L : ℝ)⁻¹ + (L : ℝ)⁻¹ = 2 / (L : ℝ) := by ring
  linarith only [hsplit, hr, hl, h2]

/-- Cardinality of the discrete ball `{y : Fin N | |y - x| ≤ L}` is at most `2 * L + 1`. -/
theorem card_filter_natAbs_le {N : ℕ} (x : Fin N) (L : ℕ) :
    (Finset.univ.filter (fun y : Fin N ↦
      Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L)).card ≤ 2 * L + 1 := by
  let S := Finset.univ.filter (fun y : Fin N ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L)
  let f : Fin N → ℕ := fun y ↦ y.val + L - x.val
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at ha hb
    dsimp only [f] at hab
    exact Fin.ext (by omega)
  have hsub : S.image f ⊆ Finset.range (2 * L + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨y, hy, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy
    simp only [Finset.mem_range, f]; omega
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (2 * L + 1)).card := Finset.card_le_card hsub
    _ = 2 * L + 1 := Finset.card_range _

/-- Far-field sum of `dysonRate z x y` for `|y - x| > L` under bulk rigidity. -/
theorem sum_dysonRate_far_le_of_rigidity {κ' δ : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 16 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz : Monotone z)
    (hδ : δ ≤ κ' / 8)
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {x : Fin N} (hx1 : κ' * (N : ℝ) ≤ (x.val : ℝ) + 1)
    (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    {L : ℕ} (hL : 1 ≤ L) (hLδ : 2 * (N : ℝ) * δ ≤ (L : ℝ)) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))),
      dysonRate z x y ≤ 2 * (N : ℝ) / (L : ℝ) + 16 / κ' ^ 2 := by
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκ'.1.le
  have hκ4 : 4 ≤ κ' * (N : ℝ) := by linarith only [hκN]
  have hx1' : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 := by linarith only [hx1, hκN]
  have hx2' : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by linarith only [hx2, hκN]
  let S := Finset.univ.filter (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)))
  let isBulk : Fin N → Prop :=
    fun y ↦ (κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧ (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
  have hsplit : ∑ y ∈ S, dysonRate z x y =
      (∑ y ∈ S.filter isBulk, dysonRate z x y) +
      (∑ y ∈ S.filter (fun y ↦ ¬ isBulk y), dysonRate z x y) :=
    (Finset.sum_filter_add_sum_filter_not S isBulk _).symm
  have hbulk : ∑ y ∈ S.filter isBulk, dysonRate z x y ≤ 2 * (N : ℝ) / (L : ℝ) := by
    have hpt : ∀ y ∈ S.filter isBulk, dysonRate z x y ≤ (N : ℝ) * (idxDist x y ^ 2)⁻¹ := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, isBulk] at hy
      obtain ⟨hgt, hy1, hy2⟩ := hy
      have hxy : x ≠ y := by
        intro heq; subst heq; simp only [sub_self, Int.natAbs_zero] at hgt; omega
      have hdist_eq : idxDist x y = (Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) : ℝ) := by
        rw [idxDist_def, abs_sub_comm, ← Int.cast_natCast (R := ℝ) y.val,
          ← Int.cast_natCast (R := ℝ) x.val, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
        rfl
      have hdist_gt : (L : ℝ) < idxDist x y := by rw [hdist_eq]; exact_mod_cast hgt
      have hdist_pos : 0 < idxDist x y := lt_of_le_of_lt (Nat.cast_nonneg L) hdist_gt
      have hsep : 2 * (N : ℝ) * δ ≤ idxDist x y := by linarith only [hLδ, hdist_gt]
      have hgap := abs_sub_ge_idxDist_div_N hκ' hκ4 hrig hx1' hx2' hy1 hy2 hsep
      have hsq : (idxDist x y / (N : ℝ)) ^ 2 ≤ (z x - z y) ^ 2 := by
        rw [← sq_abs (z x - z y)]; exact pow_le_pow_left₀ (by positivity) hgap 2
      rw [dysonRate_of_ne z hxy]
      have hpos1 : 0 < (N : ℝ) * (idxDist x y / (N : ℝ)) ^ 2 := by positivity
      calc ((N : ℝ) * (z x - z y) ^ 2)⁻¹
          ≤ ((N : ℝ) * (idxDist x y / (N : ℝ)) ^ 2)⁻¹ :=
            inv_anti₀ hpos1 (mul_le_mul_of_nonneg_left hsq hN_pos.le)
        _ = (N : ℝ) * (idxDist x y ^ 2)⁻¹ := by
            field_simp [hN_pos.ne', hdist_pos.ne']
    calc ∑ y ∈ S.filter isBulk, dysonRate z x y
        ≤ ∑ y ∈ S.filter isBulk, (N : ℝ) * (idxDist x y ^ 2)⁻¹ := Finset.sum_le_sum hpt
      _ ≤ ∑ y ∈ S, (N : ℝ) * (idxDist x y ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun y _ _ ↦ by positivity)
      _ = (N : ℝ) * ∑ y ∈ S, (idxDist x y ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ) * (2 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_idxDist_gt_le x L hL) hN_pos.le
      _ = 2 * (N : ℝ) / (L : ℝ) := by ring
  have hout : ∑ y ∈ S.filter (fun y ↦ ¬ isBulk y), dysonRate z x y ≤ 16 / κ' ^ 2 := by
    have hpt : ∀ y ∈ S.filter (fun y ↦ ¬ isBulk y),
        dysonRate z x y ≤ 16 / ((N : ℝ) * κ' ^ 2) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, isBulk] at hy
      obtain ⟨hgt, hnot⟩ := hy
      have hxy : x ≠ y := by
        intro heq; subst heq; simp only [sub_self, Int.natAbs_zero] at hgt; omega
      have hgap := abs_sub_ge_of_bulk_edge hκ' hκN hz hδ hrig hx1 hx2 hnot
      have hsq : (κ' / 4) ^ 2 ≤ (z x - z y) ^ 2 := by
        rw [← sq_abs (z x - z y)]; exact pow_le_pow_left₀ (by linarith [hκ'.1]) hgap 2
      rw [dysonRate_of_ne z hxy]
      have hpos1 : 0 < (N : ℝ) * (κ' / 4) ^ 2 :=
        mul_pos hN_pos (sq_pos_of_pos (by linarith [hκ'.1]))
      calc ((N : ℝ) * (z x - z y) ^ 2)⁻¹
          ≤ ((N : ℝ) * (κ' / 4) ^ 2)⁻¹ :=
            inv_anti₀ hpos1 (mul_le_mul_of_nonneg_left hsq hN_pos.le)
        _ = 16 / ((N : ℝ) * κ' ^ 2) := by field_simp [hN_pos.ne', hκ'.1.ne']; ring
    calc ∑ y ∈ S.filter (fun y ↦ ¬ isBulk y), dysonRate z x y
        ≤ ∑ _y ∈ S.filter (fun y ↦ ¬ isBulk y), 16 / ((N : ℝ) * κ' ^ 2) := Finset.sum_le_sum hpt
      _ = ((S.filter (fun y ↦ ¬ isBulk y)).card : ℝ) * (16 / ((N : ℝ) * κ' ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (16 / ((N : ℝ) * κ' ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (S.filter (fun y ↦ ¬ isBulk y)).card ≤ Fintype.card (Fin N) :=
            Finset.card_le_univ _
          simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ).mpr hcard)
      _ = 16 / κ' ^ 2 := by field_simp [hN_pos.ne', hκ'.1.ne']
  linarith only [hsplit, hbulk, hout]

/-- Total `ℓ¹` mass of `polyWeight (γ_i) d (z y)` under bulk rigidity: bounded by
`7 * N * d + 64 * N * d ^ 2 / κ' ^ 2`. -/
theorem polyWeight_sum_le_of_rigidity {κ' δ d : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 16 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz : Monotone z)
    (hδ : δ ≤ κ' / 8) (hd : 0 < d) (hNd : 1 ≤ (N : ℝ) * d) (hδd : 2 * δ ≤ d)
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ)) :
    ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z y) ≤
      7 * (N : ℝ) * d + 64 * (N : ℝ) * d ^ 2 / κ' ^ 2 := by
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκ'.1.le
  have hκ4 : 4 ≤ κ' * (N : ℝ) := by linarith only [hκN]
  have hi1' : (κ' / 2) * (N : ℝ) ≤ (i.val : ℝ) + 1 := by linarith only [hi1, hκN]
  have hi2' : (i.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by linarith only [hi2, hκN]
  set z₀ : ℝ := semicircleClassicalLocation N i.rev
  have hw_eq : ∀ u, polyWeight z₀ d u = (1 + ((u - z₀) / d) ^ 2)⁻¹ := fun _ ↦ rfl
  let L : ℕ := Nat.floor ((N : ℝ) * d)
  have hL_le : (L : ℝ) ≤ (N : ℝ) * d := Nat.floor_le (by linarith only [hNd])
  have hL_gt : (N : ℝ) * d < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast hNd)
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  let isNear : Fin N → Prop := fun y ↦ Int.natAbs ((y.val : ℤ) - (i.val : ℤ)) ≤ L
  let isBulk : Fin N → Prop :=
    fun y ↦ (κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧ (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
  have hsplit1 : ∑ y : Fin N, polyWeight z₀ d (z y) =
      (∑ y ∈ Finset.univ.filter isNear, polyWeight z₀ d (z y)) +
      (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ isNear y), polyWeight z₀ d (z y)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ isNear _).symm
  let Sfar := Finset.univ.filter (fun y ↦ ¬ isNear y)
  have hsplit2 : ∑ y ∈ Sfar, polyWeight z₀ d (z y) =
      (∑ y ∈ Sfar.filter isBulk, polyWeight z₀ d (z y)) +
      (∑ y ∈ Sfar.filter (fun y ↦ ¬ isBulk y), polyWeight z₀ d (z y)) :=
    (Finset.sum_filter_add_sum_filter_not Sfar isBulk _).symm
  have hnear : ∑ y ∈ Finset.univ.filter isNear, polyWeight z₀ d (z y) ≤ 3 * (N : ℝ) * d := by
    calc ∑ y ∈ Finset.univ.filter isNear, polyWeight z₀ d (z y)
        ≤ ∑ _y ∈ Finset.univ.filter isNear, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ ↦ polyWeight_le_one z₀ d (z y)
      _ = ((Finset.univ.filter isNear).card : ℝ) := by simp
      _ ≤ (2 * (L : ℝ) + 1) := by
          have hc : (Finset.univ.filter isNear).card ≤ 2 * L + 1 := card_filter_natAbs_le i L
          exact_mod_cast hc
      _ ≤ 3 * (N : ℝ) * d := by linarith only [hL_le, hNd]
  have hfar_bulk : ∑ y ∈ Sfar.filter isBulk, polyWeight z₀ d (z y) ≤ 4 * (N : ℝ) * d := by
    have hpt : ∀ y ∈ Sfar.filter isBulk,
        polyWeight z₀ d (z y) ≤ ((N : ℝ) * d) ^ 2 * (idxDist i y ^ 2)⁻¹ := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sfar, isNear, isBulk, not_le] at hy
      obtain ⟨hgt, hy1, hy2⟩ := hy
      have hdist_eq : idxDist i y = (Int.natAbs ((y.val : ℤ) - (i.val : ℤ)) : ℝ) := by
        rw [idxDist_def, abs_sub_comm, ← Int.cast_natCast (R := ℝ) y.val,
          ← Int.cast_natCast (R := ℝ) i.val, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
        rfl
      have hdist_ge : (L : ℝ) + 1 ≤ idxDist i y := by
        rw [hdist_eq]; exact_mod_cast Nat.succ_le_of_lt hgt
      have hdist_gt_Nd : (N : ℝ) * d < idxDist i y := lt_of_lt_of_le hL_gt hdist_ge
      have hdist_pos : 0 < idxDist i y := lt_trans (by positivity) hdist_gt_Nd
      have hγ : Real.pi * idxDist y i / (N : ℝ) ≤ |semicircleClassicalLocation N y.rev - z₀| :=
        (semicircleClassicalLocation_sub_bounds hκ' hκ4 hy1 hy2 hi1' hi2').1
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h2d : 2 * (idxDist i y / (N : ℝ)) ≤ Real.pi * idxDist y i / (N : ℝ) := by
        rw [idxDist_comm y i, mul_div_assoc]
        nlinarith only [hpi, div_nonneg hdist_pos.le hN_pos.le]
      have hzy_rig := hrig y hy1 hy2
      have htri : |semicircleClassicalLocation N y.rev - z₀| ≤
          |z y - z₀| + |z y - semicircleClassicalLocation N y.rev| := by
        have heq : semicircleClassicalLocation N y.rev - z₀ =
            (z y - z₀) - (z y - semicircleClassicalLocation N y.rev) := by ring
        rw [heq]; exact abs_sub _ _
      have hδ_le : δ ≤ idxDist i y / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]; nlinarith only [hδd, hdist_gt_Nd, hN_pos, hd]
      have hgap : idxDist i y / (N : ℝ) ≤ |z y - z₀| := by
        linarith only [hγ, h2d, hzy_rig, htri, hδ_le]
      have hrat : idxDist i y / ((N : ℝ) * d) ≤ |(z y - z₀) / d| := by
        rw [abs_div, abs_of_pos hd, ← div_div, div_le_div_iff_of_pos_right hd]
        exact hgap
      have hsq : (idxDist i y / ((N : ℝ) * d)) ^ 2 ≤ ((z y - z₀) / d) ^ 2 := by
        rw [← sq_abs ((z y - z₀) / d)]; exact pow_le_pow_left₀ (by positivity) hrat 2
      rw [hw_eq]
      calc (1 + ((z y - z₀) / d) ^ 2)⁻¹
          ≤ ((idxDist i y / ((N : ℝ) * d)) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith only [hsq])
        _ = ((N : ℝ) * d) ^ 2 * (idxDist i y ^ 2)⁻¹ := by
            field_simp [hN_pos.ne', hd.ne', hdist_pos.ne']
    have hSfar_eq : Sfar = Finset.univ.filter
        (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (i.val : ℤ))) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sfar, isNear, not_le]
    have hsum_le : ∑ y ∈ Sfar.filter isBulk, polyWeight z₀ d (z y) ≤
        ((N : ℝ) * d) ^ 2 * (2 / (L : ℝ)) := by
      calc ∑ y ∈ Sfar.filter isBulk, polyWeight z₀ d (z y)
          ≤ ∑ y ∈ Sfar.filter isBulk, ((N : ℝ) * d) ^ 2 * (idxDist i y ^ 2)⁻¹ :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ y ∈ Sfar, ((N : ℝ) * d) ^ 2 * (idxDist i y ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ by positivity)
        _ = ((N : ℝ) * d) ^ 2 * ∑ y ∈ Sfar, (idxDist i y ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ ((N : ℝ) * d) ^ 2 * (2 / (L : ℝ)) := by
            rw [hSfar_eq]
            exact mul_le_mul_of_nonneg_left (sum_inv_sq_idxDist_gt_le i L hL_pos) (by positivity)
    have hNd_le_2L : (N : ℝ) * d ≤ 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      linarith only [hL_gt, this]
    have hmul_bd : ((N : ℝ) * d) ^ 2 * (2 / (L : ℝ)) ≤ 4 * (N : ℝ) * d := by
      rw [mul_div_assoc', div_le_iff₀ hL_rpos]
      nlinarith only [hNd_le_2L, hNd]
    exact hsum_le.trans hmul_bd
  have hfar_out : ∑ y ∈ Sfar.filter (fun y ↦ ¬ isBulk y), polyWeight z₀ d (z y) ≤
      64 * (N : ℝ) * d ^ 2 / κ' ^ 2 := by
    have hκp : 0 < κ' := hκ'.1
    have hpt : ∀ y ∈ Sfar.filter (fun y ↦ ¬ isBulk y),
        polyWeight z₀ d (z y) ≤ 64 * d ^ 2 / κ' ^ 2 := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sfar, isBulk] at hy
      have hgap := abs_sub_ge_of_bulk_edge hκ' hκN hz hδ hrig hi1 hi2 hy.2
      have hzi := hrig i hi1' hi2'
      have htri : |z i - z y| ≤ |z y - z₀| + |z i - z₀| := by
        have heq : z i - z y = (z i - z₀) - (z y - z₀) := by ring
        rw [heq]; linarith only [abs_sub (z i - z₀) (z y - z₀)]
      have hdist : κ' / 8 ≤ |z y - z₀| := by linarith only [hgap, hzi, htri, hδ]
      have hsq : (κ' / (8 * d)) ^ 2 ≤ ((z y - z₀) / d) ^ 2 := by
        rw [← sq_abs ((z y - z₀) / d), abs_div, abs_of_pos hd]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [show κ' / (8 * d) = (κ' / 8) / d by ring, div_le_div_iff_of_pos_right hd]
        exact hdist
      rw [hw_eq]
      calc (1 + ((z y - z₀) / d) ^ 2)⁻¹
          ≤ ((κ' / (8 * d)) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith only [hsq])
        _ = 64 * d ^ 2 / κ' ^ 2 := by field_simp [hd.ne', hκp.ne']; ring
    calc ∑ y ∈ Sfar.filter (fun y ↦ ¬ isBulk y), polyWeight z₀ d (z y)
        ≤ ∑ _y ∈ Sfar.filter (fun y ↦ ¬ isBulk y), 64 * d ^ 2 / κ' ^ 2 := Finset.sum_le_sum hpt
      _ = ((Sfar.filter (fun y ↦ ¬ isBulk y)).card : ℝ) * (64 * d ^ 2 / κ' ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (64 * d ^ 2 / κ' ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Sfar.filter (fun y ↦ ¬ isBulk y)).card ≤ Fintype.card (Fin N) :=
            Finset.card_le_univ _
          simpa only [Fintype.card_fin] using (Nat.cast_le (α := ℝ).mpr hcard)
      _ = 64 * (N : ℝ) * d ^ 2 / κ' ^ 2 := by ring
  linarith only [hsplit1, hsplit2, hnear, hfar_bulk, hfar_out]

/-- Outside the index ball `idxBall i R` (`2 * N * δ ≤ R ≤ (κ'/8) * N`), `polyWeight (γ_i) d (z y)`
decays at least like `(1 + (R / (N * d))^2)⁻¹`. -/
theorem polyWeight_le_of_not_mem_idxBall {κ' δ d R : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 16 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz : Monotone z)
    (hδ : δ ≤ κ' / 8) (hd : 0 < d) (hR_pos : 0 ≤ R)
    (hRδ : 2 * (N : ℝ) * δ ≤ R) (hR_top : R ≤ (κ' / 8) * (N : ℝ))
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i y : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ)) (hy : y ∉ idxBall i R) :
    polyWeight (semicircleClassicalLocation N i.rev) d (z y) ≤
      (1 + (R / ((N : ℝ) * d)) ^ 2)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκ'.1.le
  have hκ4 : 4 ≤ κ' * (N : ℝ) := by linarith only [hκN]
  have hi1' : (κ' / 2) * (N : ℝ) ≤ (i.val : ℝ) + 1 := by linarith only [hi1, hκN]
  have hi2' : (i.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by linarith only [hi2, hκN]
  set z₀ : ℝ := semicircleClassicalLocation N i.rev
  have hw_eq : polyWeight z₀ d (z y) = (1 + ((z y - z₀) / d) ^ 2)⁻¹ := rfl
  have hgt : R < idxDist y i := by
    rw [mem_idxBall] at hy; exact not_le.mp hy
  have hgap : R / (N : ℝ) ≤ |z y - z₀| := by
    by_cases hbulk : (κ' / 2) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧
        (y.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
    · have hγ : Real.pi * idxDist y i / (N : ℝ) ≤ |semicircleClassicalLocation N y.rev - z₀| :=
        (semicircleClassicalLocation_sub_bounds hκ' hκ4 hbulk.1 hbulk.2 hi1' hi2').1
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h2d : 2 * (idxDist y i / (N : ℝ)) ≤ Real.pi * idxDist y i / (N : ℝ) := by
        rw [mul_div_assoc]
        nlinarith only [hpi, div_nonneg (idxDist_nonneg y i) hN_pos.le]
      have hzy := hrig y hbulk.1 hbulk.2
      have htri : |semicircleClassicalLocation N y.rev - z₀| ≤
          |z y - z₀| + |z y - semicircleClassicalLocation N y.rev| := by
        have heq : semicircleClassicalLocation N y.rev - z₀ =
            (z y - z₀) - (z y - semicircleClassicalLocation N y.rev) := by ring
        rw [heq]; exact abs_sub _ _
      have hδ_le : δ ≤ R / (2 * (N : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; linarith only [hRδ]
      have hR_lt : R / (N : ℝ) < idxDist y i / (N : ℝ) :=
        div_lt_div_of_pos_right hgt hN_pos
      have hhalf : R / (2 * (N : ℝ)) = (1 / 2) * (R / (N : ℝ)) := by ring
      linarith only [hγ, h2d, hzy, htri, hδ_le, hR_lt, hhalf, div_nonneg hR_pos hN_pos.le]
    · have hedge := abs_sub_ge_of_bulk_edge hκ' hκN hz hδ hrig hi1 hi2 hbulk
      have hzi := hrig i hi1' hi2'
      have htri : |z i - z y| ≤ |z y - z₀| + |z i - z₀| := by
        have heq : z i - z y = (z i - z₀) - (z y - z₀) := by ring
        rw [heq]; linarith only [abs_sub (z i - z₀) (z y - z₀)]
      have hR_le : R / (N : ℝ) ≤ κ' / 8 := (div_le_iff₀ hN_pos).mpr hR_top
      linarith only [hedge, hzi, htri, hδ, hR_le]
  have hrat : R / ((N : ℝ) * d) ≤ |(z y - z₀) / d| := by
    rw [abs_div, abs_of_pos hd, ← div_div, div_le_div_iff_of_pos_right hd]
    exact hgap
  have hsq : (R / ((N : ℝ) * d)) ^ 2 ≤ ((z y - z₀) / d) ^ 2 := by
    rw [← sq_abs ((z y - z₀) / d)]; exact pow_le_pow_left₀ (by positivity) hrat 2
  rw [hw_eq]
  exact inv_anti₀ (by positivity) (by linarith only [hsq])

/-- Inside `idxBall i r` (`r ≤ (κ'/2) * N`), `1 - polyWeight (γ_i) d (z x)` is small at scale
`(r / (N * ρ_min) + δ) / d`. -/
theorem one_sub_polyWeight_le_of_mem_idxBall {κ' δ d r : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN : 4 ≤ κ' * (N : ℝ)) (hd : 0 < d) (hr_top : r ≤ (κ' / 2) * (N : ℝ))
    {z : Fin N → ℝ}
    (hrig : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i x : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ)) (hx : x ∈ idxBall i r) :
    1 - polyWeight (semicircleClassicalLocation N i.rev) d (z x) ≤
      ((r / ((N : ℝ) * bulkMinDensity κ') + δ) / d) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := pos_of_mul_pos_right (by linarith : (0 : ℝ) < κ' * N) hκ'.1.le
  have hρ_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  have hi1' : (κ' / 2) * (N : ℝ) ≤ (i.val : ℝ) + 1 := by linarith only [hi1, hκN]
  have hi2' : (i.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by linarith only [hi2, hκN]
  rw [mem_idxBall] at hx
  have hix_abs : |(i.val : ℝ) - (x.val : ℝ)| ≤ r := by
    rwa [abs_sub_comm, ← idxDist_def]
  have hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 := by
    linarith only [(abs_le.mp hix_abs).2, hi1, hr_top]
  have hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) := by
    linarith only [(abs_le.mp hix_abs).1, hi2, hr_top]
  set z₀ : ℝ := semicircleClassicalLocation N i.rev
  have hγ := (semicircleClassicalLocation_sub_bounds hκ' hκN hx1 hx2 hi1' hi2').2
  have hrx := hrig x hx1 hx2
  have hdist : |z x - z₀| ≤ r / ((N : ℝ) * bulkMinDensity κ') + δ := by
    have htri : |z x - z₀| ≤ |z x - semicircleClassicalLocation N x.rev| +
        |semicircleClassicalLocation N x.rev - z₀| := by
      have heq : z x - z₀ = (z x - semicircleClassicalLocation N x.rev) +
          (semicircleClassicalLocation N x.rev - z₀) := by ring
      rw [heq]; exact abs_add_le _ _
    have hle : idxDist x i / ((N : ℝ) * bulkMinDensity κ') ≤
        r / ((N : ℝ) * bulkMinDensity κ') :=
      div_le_div_of_nonneg_right hx (by positivity)
    linarith only [htri, hrx, hγ, hle]
  have h1sub : 1 - polyWeight z₀ d (z x) ≤ ((z x - z₀) / d) ^ 2 := by
    have hw_eq : polyWeight z₀ d (z x) = (1 + ((z x - z₀) / d) ^ 2)⁻¹ := rfl
    rw [hw_eq]
    have hden : 0 < 1 + ((z x - z₀) / d) ^ 2 := by positivity
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    have hident : 1 - (1 + ((z x - z₀) / d) ^ 2)⁻¹ =
        ((z x - z₀) / d) ^ 2 * (1 + ((z x - z₀) / d) ^ 2)⁻¹ := by
      field_simp [hden.ne']; ring
    rw [sub_le_iff_le_add]
    have hle1 : (1 + ((z x - z₀) / d) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg ((z x - z₀) / d)])
    nlinarith [hident, hle1, sq_nonneg ((z x - z₀) / d)]
  have hsq : ((z x - z₀) / d) ^ 2 ≤ ((r / ((N : ℝ) * bulkMinDensity κ') + δ) / d) ^ 2 := by
    rw [← sq_abs ((z x - z₀) / d), abs_div, abs_of_pos hd]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hdist hd.le) 2
  linarith only [h1sub, hsq]

end BulkGeometryAndWeightDrift

end ProbabilityTheory
