module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicParams

/-!
# Refutation of the Four Multiplicity-Obstruction Cases for Kunrui Yu's Theorem

This module proves that none of the four numerical disjuncts produced by
`yu_baker_multiplicity_obstruction` can hold for the explicit parameter system defined in
`YuPadicParams`:
- `yu_not_case1`: refutes the pure-torus obstruction (`1 ≤ dT ≤ r - 1`).
- `yu_not_case2`: refutes the mixed torus/polynomial obstruction (`1 ≤ dT ≤ r`).
- `yu_not_case3`: refutes the sublattice-quotient obstruction (`r' ≤ r - 1`, `dT ≤ r'`).
- `yu_not_case4`: refutes the mixed sublattice-quotient/polynomial obstruction (`r' ≤ r - 1`,
  `dT ≤ r'`).
-/

public section

namespace NumberField.YuPadic

section CaseRefutations

private theorem one_sub_eps_pow_ge_three_quarters {r dT : ℕ} (hr : 1 ≤ r) (hdT : dT ≤ r) :
    (3 / 4 : ℝ) ≤ (1 - yuEps r) ^ dT := by
  have h0 : 0 ≤ 1 - yuEps r := by linarith [yuEps_lt_one hr]
  have h1 : 1 - yuEps r ≤ 1 := by linarith [yuEps_nonneg r]
  exact (one_sub_yuEps_pow_ge hr).trans (pow_le_pow_of_le_one h0 h1 hdT)

private theorem yuT'_mul_half_delta_ge {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    2 * ((r + 1 : ℕ) : ℝ) * yuU n d B r volRatio ≤
      (yuT' n d B r volRatio : ℝ) * (δ / 2) := by
  set U := yuU n d B r volRatio
  have hT'_ge := yuT'_ge (B := B) hn hd hr hδ hvr_pos hvr_le
  have hXpos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hT0eq : (yuT0 n d B r volRatio : ℝ) = (yuXNat n d r : ℝ) * U := by
    dsimp only [U]; rw [yuU_def, mul_div_cancel₀ _ hXpos.ne']
  have hU_nn : 0 ≤ U := (yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le).le
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ
  have hXδ := yuXNat_mul_delta_ge (n := n) hd hr hδ
  have hr_sq :
      2 * ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (27 / 200 : ℝ) * (84 * (r : ℝ) * (n : ℝ)) := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrnR : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    push_cast; nlinarith
  have hmain : 2 * ((r + 1 : ℕ) : ℝ) ≤
      (27 / 100 : ℝ) * ((yuXNat n d r : ℝ) * δ) / (2 * ((r + 1 : ℕ) : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc 2 * ((r + 1 : ℕ) : ℝ) * U
      ≤ ((27 / 100 : ℝ) * ((yuXNat n d r : ℝ) * δ) /
            (2 * ((r + 1 : ℕ) : ℝ))) * U := by gcongr
    _ = ((27 / 100 : ℝ) * ((yuXNat n d r : ℝ) * U) /
            ((r + 1 : ℕ) : ℝ)) * (δ / 2) := by ring
    _ = ((27 / 100 : ℝ) * (yuT0 n d B r volRatio : ℝ) / ((r + 1 : ℕ) : ℝ)) * (δ / 2) := by
          rw [hT0eq]
    _ ≤ (yuT' n d B r volRatio : ℝ) * (δ / 2) := by gcongr

private theorem yuT'_ge_269 {n d B r : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r) :
    (269 / 1000 : ℝ) * ((yuXNat n d r : ℝ) + 1) * yuU n d B r volRatio /
        ((r + 1 : ℕ) : ℝ) ≤
      (yuT' n d B r volRatio : ℝ) := by
  have hT' := yuT'_ge (B := B) hn hd hr hδ hvr_pos hvr_le
  have hXpos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hX500 : (500 : ℝ) ≤ (yuXNat n d r : ℝ) := by exact_mod_cast yuXNat_ge_500 hn hd hr
  have hT0eq : (yuT0 n d B r volRatio : ℝ) = (yuXNat n d r : ℝ) * yuU n d B r volRatio := by
    rw [yuU_def, mul_div_cancel₀ _ hXpos.ne']
  have hU_nn : 0 ≤ yuU n d B r volRatio := (yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le).le
  have hnum : (269 / 1000 : ℝ) * ((yuXNat n d r : ℝ) + 1) ≤
      (27 / 100 : ℝ) * (yuXNat n d r : ℝ) := by linarith
  have hle : (269 / 1000 : ℝ) * ((yuXNat n d r : ℝ) + 1) * yuU n d B r volRatio /
        ((r + 1 : ℕ) : ℝ) ≤
      (27 / 100 : ℝ) * (yuT0 n d B r volRatio : ℝ) / ((r + 1 : ℕ) : ℝ) := by
    rw [hT0eq]
    have hmul : (269 / 1000 : ℝ) * ((yuXNat n d r : ℝ) + 1) * yuU n d B r volRatio ≤
        (27 / 100 : ℝ) * (yuXNat n d r : ℝ) * yuU n d B r volRatio :=
      mul_le_mul_of_nonneg_right hnum hU_nn
    have heq : (27 / 100 : ℝ) * ((yuXNat n d r : ℝ) * yuU n d B r volRatio) =
        (27 / 100 : ℝ) * (yuXNat n d r : ℝ) * yuU n d B r volRatio := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right hmul (by positivity)
  exact hle.trans hT'

private theorem yuA_div_max_mul_two_ge {n d r r' : ℕ} (hrn : r ≤ n) (hr' : r' ≤ r - 1) :
    (28 / 25 : ℝ) * ((yuXNat n d r : ℝ) + 1) / ((r + 1 : ℕ) : ℝ) ≤
      yuAVal n d / (max 1 r' : ℝ) * 2 := by
  have hA := yuAVal_ge_X_r (d := d) hrn
  have hmax_pos : (0 : ℝ) < (max 1 r' : ℝ) := by positivity
  have hmax_le : (max 1 r' : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
    have hnat : max 1 r' ≤ r + 1 := max_le (by omega) (by omega)
    exact_mod_cast hnat
  calc (28 / 25 : ℝ) * ((yuXNat n d r : ℝ) + 1) / ((r + 1 : ℕ) : ℝ)
      = ((14 / 25 : ℝ) * ((yuXNat n d r : ℝ) + 1)) / ((r + 1 : ℕ) : ℝ) * 2 := by ring
    _ ≤ yuAVal n d / (max 1 r' : ℝ) * 2 := by
        have hAnn : 0 ≤ yuAVal n d := le_trans (by positivity) hA
        have hdiv : (14 / 25 : ℝ) * ((yuXNat n d r : ℝ) + 1) / ((r + 1 : ℕ) : ℝ) ≤
            yuAVal n d / (max 1 r' : ℝ) :=
          div_le_div₀ hAnn hA hmax_pos hmax_le
        linarith

private theorem choose_exp_le_thirteen_pow {r k : ℕ} (hk : k ≤ r) :
    ((r + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ) *
        ((r.choose k : ℝ) * (1000 / 269 : ℝ) ^ (r - k) * (25 / 28 : ℝ) ^ k) ≤
      (13 : ℝ) ^ r := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hexp : ((r + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ) ≤ (272 / 100 : ℝ) ^ r := by
    rw [div_le_iff₀ hfac_pos]
    linarith [pow_succ_le_factorial_mul_exp r]
  have hch := choose_mul_pow_le_add_pow hk (by norm_num : (0 : ℝ) ≤ 1000 / 269)
    (by norm_num : (0 : ℝ) ≤ 25 / 28)
  have hsum : (272 / 100 : ℝ) * (1000 / 269 + 25 / 28) ≤ 13 := by norm_num
  calc ((r + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ) *
          ((r.choose k : ℝ) * (1000 / 269 : ℝ) ^ (r - k) * (25 / 28 : ℝ) ^ k)
      ≤ (272 / 100 : ℝ) ^ r * (1000 / 269 + 25 / 28 : ℝ) ^ r := by gcongr
    _ = ((272 / 100 : ℝ) * (1000 / 269 + 25 / 28)) ^ r := (mul_pow _ _ r).symm
    _ ≤ (13 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hsum r

private theorem two_pow_K_ge_yuRSNat (d r : ℕ) :
    (4 : ℝ) * (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
        ((Nat.clog 2 d : ℝ) + 4) ≤
      (2 : ℝ) ^ yuKSteps d r := by
  have hnat : yuRSNat d r ≤ 2 ^ yuKSteps d r := by
    rw [yuKSteps_def]
    exact Nat.le_pow_clog one_lt_two _
  have hR : (yuRSNat d r : ℝ) ≤ (2 : ℝ) ^ yuKSteps d r := by exact_mod_cast hnat
  rw [yuRSNat_def] at hR
  push_cast at hR ⊢
  linarith

/-- Refutation of Case 1 of `yu_baker_multiplicity_obstruction`. -/
theorem yu_not_case1 {n d B r dT : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hdT2 : dT ≤ r - 1) :
    ¬ (((r - dT).factorial : ℝ) * (yuT' n d B r volRatio : ℝ) ^ (r - dT) *
          (1 - yuEps r) ^ dT * (δ / 2) ^ (r - dT) ≤
        ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) *
          yuU n d B r volRatio ^ (r - dT)) := by
  intro hle
  set U := yuU n d B r volRatio
  have hU_pos : 0 < U := yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le
  have hTδ := yuT'_mul_half_delta_ge (B := B) hn hd hr hrn hδ hvr_pos hvr_le
  have heps := one_sub_eps_pow_ge_three_quarters (show 1 ≤ r by omega) (by omega : dT ≤ r)
  have hfac_eq : ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) =
      (((r + 1).choose (r - dT) : ℕ) : ℝ) * ((r - dT).factorial : ℝ) := by
    have hnat : (r + 1).choose (r - dT) * (r - dT).factorial * (dT + 1).factorial =
        (r + 1).factorial := by
      have hsub : r + 1 - (r - dT) = dT + 1 := by omega
      simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show r - dT ≤ r + 1 by omega)
    have hR : (((r + 1).choose (r - dT) : ℕ) : ℝ) * ((r - dT).factorial : ℝ) *
        ((dT + 1).factorial : ℝ) = ((r + 1).factorial : ℝ) := by exact_mod_cast hnat
    have hdT_ne : ((dT + 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    exact (div_eq_iff hdT_ne).mpr hR.symm
  have hch : (((r + 1).choose (r - dT) : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ (r - dT) :=
    choose_le_pow_self (r + 1) (r - dT)
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (r - dT) := by
    simpa [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ r - dT by omega)
  have hfac_pos : (0 : ℝ) < ((r - dT).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcommon_pos :
      0 < ((r - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT) * U ^ (r - dT) := by
    positivity
  have hLHS : (3 / 2 : ℝ) *
      (((r - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT) * U ^ (r - dT)) ≤
      ((r - dT).factorial : ℝ) * (yuT' n d B r volRatio : ℝ) ^ (r - dT) *
        (1 - yuEps r) ^ dT * (δ / 2) ^ (r - dT) := by
    have hpow := pow_le_pow_left₀ (by positivity) hTδ (r - dT)
    calc (3 / 2 : ℝ) *
            (((r - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT) * U ^ (r - dT))
        = (3 / 4 : ℝ) * ((r - dT).factorial : ℝ) *
            (2 * (((r + 1 : ℕ) : ℝ) ^ (r - dT) * U ^ (r - dT))) := by ring
      _ ≤ (1 - yuEps r) ^ dT * ((r - dT).factorial : ℝ) *
            ((2 : ℝ) ^ (r - dT) * (((r + 1 : ℕ) : ℝ) ^ (r - dT) * U ^ (r - dT))) := by gcongr
      _ = ((r - dT).factorial : ℝ) * (1 - yuEps r) ^ dT *
            (2 * ((r + 1 : ℕ) : ℝ) * U) ^ (r - dT) := by simp only [mul_pow]; ring
      _ ≤ ((r - dT).factorial : ℝ) * (1 - yuEps r) ^ dT *
            ((yuT' n d B r volRatio : ℝ) * (δ / 2)) ^ (r - dT) := by gcongr
      _ = ((r - dT).factorial : ℝ) * (yuT' n d B r volRatio : ℝ) ^ (r - dT) *
            (1 - yuEps r) ^ dT * (δ / 2) ^ (r - dT) := by rw [mul_pow]; ring
  have hRHS : ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) * U ^ (r - dT) ≤
      ((r - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT) * U ^ (r - dT) := by
    rw [hfac_eq]
    calc (((r + 1).choose (r - dT) : ℕ) : ℝ) * ((r - dT).factorial : ℝ) * U ^ (r - dT)
        ≤ ((r + 1 : ℕ) : ℝ) ^ (r - dT) * ((r - dT).factorial : ℝ) *
            U ^ (r - dT) := by gcongr
      _ = ((r - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT) * U ^ (r - dT) := by ring
  linarith

/-- Refutation of Case 2 of `yu_baker_multiplicity_obstruction`. -/
theorem yu_not_case2 {n d B r dT : ℕ} {δ volRatio : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hδ : 1 / (d : ℝ) ≤ δ) (hvr_pos : 0 < volRatio)
    (hvr_le : volRatio ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hdT2 : dT ≤ r) :
    ¬ (((yuS' d B r + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) *
          (yuT' n d B r volRatio : ℝ) ^ (r + 1 - dT) *
          (1 - yuEps r) ^ dT * (δ / 2) ^ (r - dT) ≤
        ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
          ((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) * yuU n d B r volRatio ^ (r - dT)) := by
  intro hle
  set U := yuU n d B r volRatio
  set L₀ := yuL0 n d B r volRatio
  have hU_pos : 0 < U := yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le
  have hTδ := yuT'_mul_half_delta_ge (B := B) hn hd hr hrn hδ hvr_pos hvr_le
  have hTδ1 : ((r + 1 : ℕ) : ℝ) * U ≤ (yuT' n d B r volRatio : ℝ) * (δ / 2) := by
    have hnn : 0 ≤ ((r + 1 : ℕ) : ℝ) * U := by positivity
    linarith
  have heps := one_sub_eps_pow_ge_three_quarters (show 1 ≤ r by omega) hdT2
  have hS'_ge := yuS'_succ_ge (d := d) (B := B) (r := r)
  have hT'_ge := yuT'_ge (B := B) hn hd hr hδ hvr_pos hvr_le
  have hST_ge :
      (L₀ : ℝ) * (yuFB3 d r : ℝ) ≤ (yuS0 d B : ℝ) * (yuT0 n d B r volRatio : ℝ) :=
    yuS0_mul_yuT0_ge n d B r volRatio
  have hL_ge : ((L₀ - 1 : ℕ) : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast Nat.sub_le L₀ 1
  have hL_pos : (0 : ℝ) < ((L₀ - 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (yuY0_pos hd (by omega) hvr_pos) (yuL0_sub_one_ge n d B r volRatio)
  have hfac_eq : ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) =
      (((r + 1).choose (r + 1 - dT) : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) := by
    have hnat : (r + 1).choose (r + 1 - dT) * (r + 1 - dT).factorial * dT.factorial =
        (r + 1).factorial := by
      have hsub : r + 1 - (r + 1 - dT) = dT := by omega
      simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show r + 1 - dT ≤ r + 1 by omega)
    have hR : (((r + 1).choose (r + 1 - dT) : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) *
        (dT.factorial : ℝ) = ((r + 1).factorial : ℝ) := by exact_mod_cast hnat
    have hdT_ne : (dT.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    exact (div_eq_iff hdT_ne).mpr hR.symm
  have hch : (((r + 1).choose (r + 1 - dT) : ℕ) : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT) := by
    calc (((r + 1).choose (r + 1 - dT) : ℕ) : ℝ)
        ≤ ((r + 1 : ℕ) : ℝ) ^ (r + 1 - dT) := choose_le_pow_self (r + 1) (r + 1 - dT)
      _ = ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT) := by
            rw [show r + 1 - dT = (r - dT) + 1 by omega, pow_succ']
  have hprod_ST : 2 * ((r + 1 : ℕ) : ℝ) * ((L₀ - 1 : ℕ) : ℝ) ≤
      ((yuS' d B r + 1 : ℕ) : ℝ) * (yuT' n d B r volRatio : ℝ) * (1 - yuEps r) ^ dT := by
    have h2K := two_pow_K_ge_yuRSNat d r
    have h13 : (13 : ℝ) ^ 2 ≤ (13 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2K_lo : 4 * ((r + 1 : ℕ) : ℝ) ^ 2 * 169 * 4 ≤ (2 : ℝ) ^ yuKSteps d r := by
      have h4 : (4 : ℝ) ≤ (Nat.clog 2 d : ℝ) + 4 := by
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 d)]
      calc 4 * ((r + 1 : ℕ) : ℝ) ^ 2 * 169 * 4
          = 4 * 1 * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ 2 * 4 := by norm_num
        _ ≤ 4 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
              ((Nat.clog 2 d : ℝ) + 4) := by gcongr
        _ ≤ (2 : ℝ) ^ yuKSteps d r := h2K
    have hFB3_lo : 45 * ((r + 1 : ℕ) : ℝ) ≤ (yuFB3 d r : ℝ) := by
      have hK3r := yuKSteps_ge_three_mul_add_four hd hr
      have hF := yuFB3_ge (d := d) (r := r)
      have hnat : 45 * (r + 1) ≤ yuFB3 d r := by nlinarith
      exact_mod_cast hnat
    have hSK_eq : (yuS d B (yuKSteps d r) : ℝ) = (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) := by
      rw [yuS_def]; push_cast; rfl
    have hconst : 2 * ((r + 1 : ℕ) : ℝ) ≤
        (27 / 100 : ℝ) * (3 / 4 : ℝ) *
          ((2 : ℝ) ^ yuKSteps d r / ((r + 1 : ℕ) : ℝ) ^ 2) * (yuFB3 d r : ℝ) := by
      have hdiv : 4 * 169 * 4 ≤ (2 : ℝ) ^ yuKSteps d r / ((r + 1 : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hr1_nn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
      calc 2 * ((r + 1 : ℕ) : ℝ)
          ≤ (27 / 100 : ℝ) * (3 / 4 : ℝ) * (4 * 169 * 4) * (45 * ((r + 1 : ℕ) : ℝ)) := by
            linarith
        _ ≤ (27 / 100 : ℝ) * (3 / 4 : ℝ) *
              ((2 : ℝ) ^ yuKSteps d r / ((r + 1 : ℕ) : ℝ) ^ 2) *
              (yuFB3 d r : ℝ) := by gcongr
    calc 2 * ((r + 1 : ℕ) : ℝ) * ((L₀ - 1 : ℕ) : ℝ)
        ≤ ((27 / 100 : ℝ) * (3 / 4 : ℝ) *
            ((2 : ℝ) ^ yuKSteps d r / ((r + 1 : ℕ) : ℝ) ^ 2) * (yuFB3 d r : ℝ)) *
            ((L₀ - 1 : ℕ) : ℝ) := by gcongr
      _ = (27 / 100 : ℝ) * (3 / 4 : ℝ) *
            ((2 : ℝ) ^ yuKSteps d r / ((r + 1 : ℕ) : ℝ) ^ 2) *
            (((L₀ - 1 : ℕ) : ℝ) * (yuFB3 d r : ℝ)) := by ring
      _ ≤ (27 / 100 : ℝ) * (3 / 4 : ℝ) *
            ((2 : ℝ) ^ yuKSteps d r / ((r + 1 : ℕ) : ℝ) ^ 2) *
            ((L₀ : ℝ) * (yuFB3 d r : ℝ)) := by gcongr
      _ ≤ (27 / 100 : ℝ) * (3 / 4 : ℝ) *
            ((2 : ℝ) ^ yuKSteps d r / ((r + 1 : ℕ) : ℝ) ^ 2) *
            ((yuS0 d B : ℝ) * (yuT0 n d B r volRatio : ℝ)) := by gcongr
      _ = ((yuS d B (yuKSteps d r) : ℝ) / ((r + 1 : ℕ) : ℝ)) *
            ((27 / 100 : ℝ) * (yuT0 n d B r volRatio : ℝ) / ((r + 1 : ℕ) : ℝ)) *
            (3 / 4 : ℝ) := by rw [hSK_eq]; ring
      _ ≤ ((yuS' d B r + 1 : ℕ) : ℝ) * (yuT' n d B r volRatio : ℝ) *
            (1 - yuEps r) ^ dT := by gcongr
  have hTpow : (yuT' n d B r volRatio : ℝ) ^ (r + 1 - dT) =
      (yuT' n d B r volRatio : ℝ) * (yuT' n d B r volRatio : ℝ) ^ (r - dT) := by
    rw [show r + 1 - dT = (r - dT) + 1 by omega, pow_succ']
  have hcommon_pos : 0 < ((r + 1 - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) *
      ((r + 1 : ℕ) : ℝ) ^ (r - dT) * ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT) := by
    have hfac_pos : (0 : ℝ) < ((r + 1 - dT).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hLHS : 2 * (((r + 1 - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) *
      ((r + 1 : ℕ) : ℝ) ^ (r - dT) * ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT)) ≤
      ((yuS' d B r + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) *
        (yuT' n d B r volRatio : ℝ) ^ (r + 1 - dT) *
        (1 - yuEps r) ^ dT * (δ / 2) ^ (r - dT) := by
    have hpow := pow_le_pow_left₀ (by positivity) hTδ1 (r - dT)
    calc 2 * (((r + 1 - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) *
            ((r + 1 : ℕ) : ℝ) ^ (r - dT) * ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT))
        = ((r + 1 - dT).factorial : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) * ((L₀ - 1 : ℕ) : ℝ)) *
            (((r + 1 : ℕ) : ℝ) * U) ^ (r - dT) := by rw [mul_pow]; ring
      _ ≤ ((r + 1 - dT).factorial : ℝ) *
            (((yuS' d B r + 1 : ℕ) : ℝ) * (yuT' n d B r volRatio : ℝ) * (1 - yuEps r) ^ dT) *
            ((yuT' n d B r volRatio : ℝ) * (δ / 2)) ^ (r - dT) := by gcongr
      _ = ((yuS' d B r + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) *
            ((yuT' n d B r volRatio : ℝ) * (yuT' n d B r volRatio : ℝ) ^ (r - dT)) *
            (1 - yuEps r) ^ dT * (δ / 2) ^ (r - dT) := by rw [mul_pow]; ring
      _ = ((yuS' d B r + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) *
            (yuT' n d B r volRatio : ℝ) ^ (r + 1 - dT) *
            (1 - yuEps r) ^ dT * (δ / 2) ^ (r - dT) := by rw [← hTpow]
  have hRHS : ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
        ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT) ≤
      ((r + 1 - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) *
        ((r + 1 : ℕ) : ℝ) ^ (r - dT) * ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT) := by
    rw [hfac_eq]
    calc (((r + 1).choose (r + 1 - dT) : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) *
            ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT)
        ≤ (((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT)) *
            ((r + 1 - dT).factorial : ℝ) * ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT) := by gcongr
      _ = ((r + 1 - dT).factorial : ℝ) * ((r + 1 : ℕ) : ℝ) *
            ((r + 1 : ℕ) : ℝ) ^ (r - dT) * ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT) := by ring
  linarith

/-- Refutation of Case 3 of `yu_baker_multiplicity_obstruction`. -/
theorem yu_not_case3 {n d B r r' dT : ℕ} {δ cvol covol : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hvr_le : cvol / covol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hr' : r' ≤ r - 1) (hdT : dT ≤ r') :
    let volRatio := cvol / covol
    ¬ (((r - dT - 1).factorial : ℝ) * ((yuS' d B r + 1 : ℕ) : ℝ) *
          (yuT' n d B r volRatio : ℝ) ^ (r - dT - 1) *
          (1 - yuEps r) ^ dT * (yuAVal n d / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT ≤
        ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) *
          cvol * yuU n d B r volRatio ^ (r - dT) / covol) := by
  intro volRatio hle
  set U := yuU n d B r volRatio
  set X1 : ℝ := (yuXNat n d r : ℝ) + 1
  have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
  have hU_pos : 0 < U := yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le
  have hXpos : (0 : ℝ) < (yuXNat n d r : ℝ) :=
    Nat.cast_pos.mpr (yuXNat_pos (show 1 ≤ n by omega) hd)
  have hX500 : (500 : ℝ) ≤ (yuXNat n d r : ℝ) := by exact_mod_cast yuXNat_ge_500 hn hd hr
  have hS0_pos : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have heps_dT := one_sub_eps_pow_ge_three_quarters (show 1 ≤ r by omega) (by omega : dT ≤ r)
  have heps_r : (3 / 4 : ℝ) ≤ (1 - yuEps r) ^ r := one_sub_yuEps_pow_ge (by omega)
  have hS'_ge := yuS'_succ_ge (d := d) (B := B) (r := r)
  have hT'_ge := yuT'_ge_269 (B := B) hn hd hr hδ hvr_pos hvr_le
  have hA_ge := yuA_div_max_mul_two_ge (d := d) hrn hr'
  have hfac_eq : ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) =
      ((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) * ((r - dT - 1).factorial : ℝ) := by
    have hnat : r.choose (dT + 1) * (dT + 1).factorial * (r - (dT + 1)).factorial =
        r.factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
    have hsub : r - (dT + 1) = r - dT - 1 := by omega
    rw [hsub] at hnat
    have h1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
    have hR : ((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) * ((r - dT - 1).factorial : ℝ) *
        ((dT + 1).factorial : ℝ) = ((r + 1).factorial : ℝ) := by
      rw [h1, ← hnat]; push_cast; ring
    have hdT_ne : ((dT + 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    exact (div_eq_iff hdT_ne).mpr hR.symm
  have hT0_103 := yuT0_le_103 (B := B) hn hd hr hδ hvr_pos hvr_le
  have hU_vol : U * volRatio ≤
      (103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) *
        (X1 ^ (r - 1) / (r.factorial : ℝ)) * (4 / 3 : ℝ) * (yuFB3 d r : ℝ) := by
    have hYeq : yuY0 n d B r volRatio / (yuS0 d B : ℝ) * volRatio =
        2 * (d : ℝ) * (X1 ^ r / (r.factorial : ℝ)) / (1 - yuEps r) ^ r := by
      rw [yuY0_def]
      have heps_ne : (1 - yuEps r) ^ r ≠ 0 := by linarith
      dsimp only [X1]
      field_simp [hS0_pos.ne', hvr_pos.ne', heps_ne]
    have hXratio : X1 ^ r / (yuXNat n d r : ℝ) ≤ (501 / 500 : ℝ) * X1 ^ (r - 1) := by
      have hpow : X1 ^ r = X1 * X1 ^ (r - 1) := by
        rw [← pow_succ', show r - 1 + 1 = r by omega]
      rw [hpow, mul_div_right_comm]
      have h1 : X1 / (yuXNat n d r : ℝ) ≤ 501 / 500 := by
        rw [div_le_iff₀ hXpos]; dsimp only [X1]; linarith
      gcongr
    have hinv_eps : 1 / (1 - yuEps r) ^ r ≤ 4 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hU_le : U * volRatio ≤
        (103 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ) * volRatio) *
          (yuFB3 d r : ℝ) / (yuXNat n d r : ℝ) := by
      dsimp only [U]; rw [yuU_def]
      calc (yuT0 n d B r volRatio : ℝ) / (yuXNat n d r : ℝ) * volRatio
          ≤ ((103 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ)) *
              (yuFB3 d r : ℝ)) / (yuXNat n d r : ℝ) * volRatio := by gcongr
        _ = (103 / 100 : ℝ) * (yuY0 n d B r volRatio / (yuS0 d B : ℝ) * volRatio) *
              (yuFB3 d r : ℝ) / (yuXNat n d r : ℝ) := by ring
    calc U * volRatio
        ≤ (103 / 100 : ℝ) *
            (2 * (d : ℝ) * (X1 ^ r / (r.factorial : ℝ)) / (1 - yuEps r) ^ r) *
            (yuFB3 d r : ℝ) / (yuXNat n d r : ℝ) := by rwa [← hYeq]
      _ = (103 / 100 : ℝ) * (2 * (d : ℝ)) * (X1 ^ r / (yuXNat n d r : ℝ)) /
            (r.factorial : ℝ) * (1 / (1 - yuEps r) ^ r) * (yuFB3 d r : ℝ) := by ring
      _ ≤ (103 / 100 : ℝ) * (2 * (d : ℝ)) * ((501 / 500 : ℝ) * X1 ^ (r - 1)) /
            (r.factorial : ℝ) * (4 / 3 : ℝ) * (yuFB3 d r : ℝ) := by gcongr
      _ = (103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) *
            (X1 ^ (r - 1) / (r.factorial : ℝ)) * (4 / 3 : ℝ) * (yuFB3 d r : ℝ) := by ring
  -- Lower bound LHS cleanly.
  have hSK_eq : (yuS d B (yuKSteps d r) : ℝ) = (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) := by
    rw [yuS_def]; push_cast; rfl
  have hexp_r1 : (r - dT - 1) + dT = r - 1 := by omega
  have hLHS : ((r - dT - 1).factorial : ℝ) * X1 ^ (r - 1) * U ^ (r - dT - 1) /
        ((r + 1 : ℕ) : ℝ) ^ r *
        ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) *
          (269 / 1000 : ℝ) ^ (r - dT - 1) * (28 / 25 : ℝ) ^ dT) ≤
      ((r - dT - 1).factorial : ℝ) * ((yuS' d B r + 1 : ℕ) : ℝ) *
        (yuT' n d B r volRatio : ℝ) ^ (r - dT - 1) *
        (1 - yuEps r) ^ dT * (yuAVal n d / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT := by
    have hpowT := pow_le_pow_left₀ (by positivity) hT'_ge (r - dT - 1)
    have hpowA := pow_le_pow_left₀ (by positivity) hA_ge dT
    have hA_comb : (yuAVal n d / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT =
        (yuAVal n d / (max 1 r' : ℝ) * 2) ^ dT := (mul_pow _ _ dT).symm
    have hrew : ((r - dT - 1).factorial : ℝ) * X1 ^ (r - 1) * U ^ (r - dT - 1) /
          ((r + 1 : ℕ) : ℝ) ^ r *
          ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) *
            (269 / 1000 : ℝ) ^ (r - dT - 1) * (28 / 25 : ℝ) ^ dT) =
        ((r - dT - 1).factorial : ℝ) *
          ((yuS d B (yuKSteps d r) : ℝ) / ((r + 1 : ℕ) : ℝ)) *
          ((269 / 1000 : ℝ) * X1 * U / ((r + 1 : ℕ) : ℝ)) ^ (r - dT - 1) *
          (3 / 4 : ℝ) * ((28 / 25 : ℝ) * X1 / ((r + 1 : ℕ) : ℝ)) ^ dT := by
      rw [hSK_eq]
      have hXpow : X1 ^ (r - dT - 1) * X1 ^ dT = X1 ^ (r - 1) := by rw [← pow_add, hexp_r1]
      have hrpow : ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT - 1) *
          ((r + 1 : ℕ) : ℝ) ^ dT = ((r + 1 : ℕ) : ℝ) ^ r := by
        rw [← pow_succ', ← pow_add, show (r - dT - 1) + 1 + dT = r by omega]
      have hp1 : ((269 / 1000 : ℝ) * X1 * U / ((r + 1 : ℕ) : ℝ)) ^ (r - dT - 1) =
          (269 / 1000 : ℝ) ^ (r - dT - 1) * X1 ^ (r - dT - 1) * U ^ (r - dT - 1) /
            ((r + 1 : ℕ) : ℝ) ^ (r - dT - 1) := by rw [div_pow, mul_pow, mul_pow]
      have hp2 : ((28 / 25 : ℝ) * X1 / ((r + 1 : ℕ) : ℝ)) ^ dT =
          (28 / 25 : ℝ) ^ dT * X1 ^ dT / ((r + 1 : ℕ) : ℝ) ^ dT := by rw [div_pow, mul_pow]
      have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hp1, hp2, ← hXpow, ← hrpow]
      field_simp [hr1_ne]
    rw [hrew, mul_assoc _ ((yuAVal n d / (max 1 r' : ℝ)) ^ dT), hA_comb]
    gcongr
  -- Upper bound RHS using `hU_vol`.
  have hRHS : ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) *
        cvol * U ^ (r - dT) / covol ≤
      ((r - dT - 1).factorial : ℝ) * X1 ^ (r - 1) * U ^ (r - dT - 1) *
        ((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) *
        ((103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) / (r.factorial : ℝ) *
          (4 / 3 : ℝ) * (yuFB3 d r : ℝ)) := by
    have hUpow : U ^ (r - dT) = U * U ^ (r - dT - 1) := by
      rw [← pow_succ', show r - dT - 1 + 1 = r - dT by omega]
    have h1 : ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) * cvol * U ^ (r - dT) / covol =
        ((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) * ((r - dT - 1).factorial : ℝ) *
          (U * volRatio) * U ^ (r - dT - 1) := by
      rw [hfac_eq, hUpow]; dsimp only [volRatio]; ring
    rw [h1]
    calc ((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) * ((r - dT - 1).factorial : ℝ) *
            (U * volRatio) * U ^ (r - dT - 1)
        ≤ ((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) * ((r - dT - 1).factorial : ℝ) *
            ((103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) *
              (X1 ^ (r - 1) / (r.factorial : ℝ)) * (4 / 3 : ℝ) * (yuFB3 d r : ℝ)) *
            U ^ (r - dT - 1) := by gcongr
      _ = ((r - dT - 1).factorial : ℝ) * X1 ^ (r - 1) * U ^ (r - dT - 1) *
            ((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) *
            ((103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) / (r.factorial : ℝ) *
              (4 / 3 : ℝ) * (yuFB3 d r : ℝ)) := by ring
  -- Cancel the common positive factor and derive a contradiction.
  have hcomb := hLHS.trans (hle.trans hRHS)
  have hcom_pos : 0 < ((r - dT - 1).factorial : ℝ) * X1 ^ (r - 1) * U ^ (r - dT - 1) := by
    have hfac_pos : (0 : ℝ) < ((r - dT - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hcancel : (3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) *
        (269 / 1000 : ℝ) ^ (r - dT - 1) * (28 / 25 : ℝ) ^ dT / ((r + 1 : ℕ) : ℝ) ^ r ≤
      ((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) *
        ((103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) / (r.factorial : ℝ) *
          (4 / 3 : ℝ) * (yuFB3 d r : ℝ)) := by
    have hmul : (((r - dT - 1).factorial : ℝ) * X1 ^ (r - 1) * U ^ (r - dT - 1)) *
          ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) *
            (269 / 1000 : ℝ) ^ (r - dT - 1) * (28 / 25 : ℝ) ^ dT /
            ((r + 1 : ℕ) : ℝ) ^ r) ≤
        (((r - dT - 1).factorial : ℝ) * X1 ^ (r - 1) * U ^ (r - dT - 1)) *
          (((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) *
            ((103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) / (r.factorial : ℝ) *
              (4 / 3 : ℝ) * (yuFB3 d r : ℝ))) := by
      calc _ = ((r - dT - 1).factorial : ℝ) * X1 ^ (r - 1) * U ^ (r - dT - 1) /
              ((r + 1 : ℕ) : ℝ) ^ r *
              ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) *
                (269 / 1000 : ℝ) ^ (r - dT - 1) * (28 / 25 : ℝ) ^ dT) := by ring
        _ ≤ _ := hcomb
        _ = _ := by ring
    exact le_of_mul_le_mul_left hmul hcom_pos
  -- Multiply by `(r + 1)^r * (1000 / 269)^(r - dT - 1) * (25 / 28)^(dT + 1)`.
  have hmult_pos : 0 < ((r + 1 : ℕ) : ℝ) ^ r *
      (1000 / 269 : ℝ) ^ (r - dT - 1) * (25 / 28 : ℝ) ^ (dT + 1) := by positivity
  have hstep := mul_le_mul_of_nonneg_right hcancel hmult_pos.le
  have hlhs_simp :
      ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) *
        (269 / 1000 : ℝ) ^ (r - dT - 1) * (28 / 25 : ℝ) ^ dT / ((r + 1 : ℕ) : ℝ) ^ r) *
      (((r + 1 : ℕ) : ℝ) ^ r * (1000 / 269 : ℝ) ^ (r - dT - 1) * (25 / 28 : ℝ) ^ (dT + 1)) =
      (3 / 4 : ℝ) * (25 / 28 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) := by
    have h1 : (269 / 1000 : ℝ) ^ (r - dT - 1) * (1000 / 269 : ℝ) ^ (r - dT - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have h2 : (28 / 25 : ℝ) ^ dT * (25 / 28 : ℝ) ^ (dT + 1) = 25 / 28 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ^ r ≠ 0 := by positivity
    calc ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) *
            (269 / 1000 : ℝ) ^ (r - dT - 1) * (28 / 25 : ℝ) ^ dT / ((r + 1 : ℕ) : ℝ) ^ r) *
          (((r + 1 : ℕ) : ℝ) ^ r * (1000 / 269 : ℝ) ^ (r - dT - 1) *
            (25 / 28 : ℝ) ^ (dT + 1))
        = (3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) *
            (((r + 1 : ℕ) : ℝ) ^ r / ((r + 1 : ℕ) : ℝ) ^ r) *
            ((269 / 1000 : ℝ) ^ (r - dT - 1) * (1000 / 269 : ℝ) ^ (r - dT - 1)) *
            ((28 / 25 : ℝ) ^ dT * (25 / 28 : ℝ) ^ (dT + 1)) := by ring
      _ = (3 / 4 : ℝ) * (25 / 28 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) := by
            rw [div_self hr1_ne, h1, h2]; ring
  have hrhs_le :
      (((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) *
        ((103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) / (r.factorial : ℝ) *
          (4 / 3 : ℝ) * (yuFB3 d r : ℝ))) *
      (((r + 1 : ℕ) : ℝ) ^ r * (1000 / 269 : ℝ) ^ (r - dT - 1) *
        (25 / 28 : ℝ) ^ (dT + 1)) ≤
      ((103 / 100 : ℝ) * 2 * (501 / 500 : ℝ) * (4 / 3 : ℝ) * 138) *
        ((d : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
          ((Nat.clog 2 d : ℝ) + 4)) := by
    have hch13 := choose_exp_le_thirteen_pow (r := r) (k := dT + 1) (by omega)
    have hsub : r - (dT + 1) = r - dT - 1 := by omega
    rw [hsub] at hch13
    have hFB3 : (yuFB3 d r : ℝ) ≤
        138 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) * ((Nat.clog 2 d : ℝ) + 4) := by
      exact_mod_cast yuFB3_le_138_mul_r_clog hd hr
    calc (((r + 1 : ℕ) : ℝ) * (r.choose (dT + 1) : ℝ) *
            ((103 / 100 : ℝ) * (2 * (d : ℝ)) * (501 / 500 : ℝ) / (r.factorial : ℝ) *
              (4 / 3 : ℝ) * (yuFB3 d r : ℝ))) *
          (((r + 1 : ℕ) : ℝ) ^ r * (1000 / 269 : ℝ) ^ (r - dT - 1) *
            (25 / 28 : ℝ) ^ (dT + 1))
        = ((103 / 100 : ℝ) * 2 * (501 / 500 : ℝ) * (4 / 3 : ℝ)) *
            (d : ℝ) * ((r + 1 : ℕ) : ℝ) * (yuFB3 d r : ℝ) *
            (((r + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ) *
              ((r.choose (dT + 1) : ℝ) * (1000 / 269 : ℝ) ^ (r - dT - 1) *
                (25 / 28 : ℝ) ^ (dT + 1))) := by ring
      _ ≤ ((103 / 100 : ℝ) * 2 * (501 / 500 : ℝ) * (4 / 3 : ℝ)) *
            (d : ℝ) * ((r + 1 : ℕ) : ℝ) *
            (138 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) * ((Nat.clog 2 d : ℝ) + 4)) *
            (13 : ℝ) ^ r := by gcongr
      _ = ((103 / 100 : ℝ) * 2 * (501 / 500 : ℝ) * (4 / 3 : ℝ) * 138) *
            ((d : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
              ((Nat.clog 2 d : ℝ) + 4)) := by ring
  have hlhs_ge :
      ((3 / 4 : ℝ) * (25 / 28 : ℝ) * 4 * 572) *
        ((d : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
          ((Nat.clog 2 d : ℝ) + 4)) ≤
      (3 / 4 : ℝ) * (25 / 28 : ℝ) * (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) := by
    have h2K := two_pow_K_ge_yuRSNat d r
    have hS0 : 572 * (d : ℝ) ≤ (yuS0 d B : ℝ) := by
      have : 572 * d ≤ yuS0 d B := by have := yuS0_ge (d := d) (B := B); omega
      exact_mod_cast this
    calc ((3 / 4 : ℝ) * (25 / 28 : ℝ) * 4 * 572) *
            ((d : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
              ((Nat.clog 2 d : ℝ) + 4))
        = (3 / 4 : ℝ) * (25 / 28 : ℝ) *
            (4 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
              ((Nat.clog 2 d : ℝ) + 4)) * (572 * (d : ℝ)) := by ring
      _ ≤ (3 / 4 : ℝ) * (25 / 28 : ℝ) *
            (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) := by gcongr
  have hpos_core : 0 < (d : ℝ) ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
      ((Nat.clog 2 d : ℝ) + 4) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  rw [hlhs_simp] at hstep
  nlinarith

/-- Refutation of Case 4 of `yu_baker_multiplicity_obstruction`. -/
theorem yu_not_case4 {n d B r r' dT : ℕ} {δ cvol covol : ℝ}
    (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 2 ≤ r) (hrn : r ≤ n)
    (hδ : 1 / (d : ℝ) ≤ δ) (hcvol_pos : 0 < cvol) (hcovol_pos : 0 < covol)
    (hvr_le : cvol / covol ≤ unitBallVol r * Real.sqrt (n : ℝ) ^ r / δ ^ r)
    (hr' : r' ≤ r - 1) (hdT : dT ≤ r') :
    let volRatio := cvol / covol
    ¬ (((r - dT).factorial : ℝ) * ((yuS' d B r + 1 : ℕ) : ℝ) *
          (yuT' n d B r volRatio : ℝ) ^ (r - dT) *
          (1 - yuEps r) ^ dT * (yuAVal n d / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT ≤
        ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
          ((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) * cvol *
          yuU n d B r volRatio ^ (r - dT) / covol) := by
  intro volRatio hle
  set U := yuU n d B r volRatio
  set X1 : ℝ := (yuXNat n d r : ℝ) + 1
  have hvr_pos : 0 < volRatio := div_pos hcvol_pos hcovol_pos
  have hU_pos : 0 < U := yuU_pos (B := B) hn hd hr hδ hvr_pos hvr_le
  have hS0_pos : (0 : ℝ) < (yuS0 d B : ℝ) := Nat.cast_pos.mpr yuS0_pos
  have heps_dT := one_sub_eps_pow_ge_three_quarters (show 1 ≤ r by omega) (by omega : dT ≤ r)
  have heps_r : (3 / 4 : ℝ) ≤ (1 - yuEps r) ^ r := one_sub_yuEps_pow_ge (by omega)
  have hS'_ge := yuS'_succ_ge (d := d) (B := B) (r := r)
  have hT'_ge := yuT'_ge_269 (B := B) hn hd hr hδ hvr_pos hvr_le
  have hA_ge := yuA_div_max_mul_two_ge (d := d) hrn hr'
  have hfac_eq : ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) =
      ((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) * ((r - dT).factorial : ℝ) := by
    have hnat : r.choose dT * dT.factorial * (r - dT).factorial = r.factorial :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    have h1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
    have hR : ((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) * ((r - dT).factorial : ℝ) *
        (dT.factorial : ℝ) = ((r + 1).factorial : ℝ) := by
      rw [h1, ← hnat]; push_cast; ring
    have hdT_ne : (dT.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    exact (div_eq_iff hdT_ne).mpr hR.symm
  have hY100 := yuY0_ge_100 (B := B) hn hd hr hδ hvr_pos hvr_le
  have hL101 := yuL0_sub_one_le_101 hY100
  have hL_vol : ((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) * volRatio ≤
      (101 / 100 : ℝ) * (2 * (d : ℝ) * (yuS0 d B : ℝ)) *
        (X1 ^ r / (r.factorial : ℝ)) * (4 / 3 : ℝ) := by
    have hYeq : yuY0 n d B r volRatio * volRatio =
        2 * (d : ℝ) * (yuS0 d B : ℝ) * (X1 ^ r / (r.factorial : ℝ)) *
          (1 / (1 - yuEps r) ^ r) := by
      rw [yuY0_def]
      have heps_ne : (1 - yuEps r) ^ r ≠ 0 := by linarith
      dsimp only [X1]
      field_simp [hvr_pos.ne', heps_ne]
    have hinv_eps : 1 / (1 - yuEps r) ^ r ≤ 4 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc ((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) * volRatio
        ≤ ((101 / 100 : ℝ) * yuY0 n d B r volRatio) * volRatio := by gcongr
      _ = (101 / 100 : ℝ) * (yuY0 n d B r volRatio * volRatio) := by ring
      _ = (101 / 100 : ℝ) * (2 * (d : ℝ) * (yuS0 d B : ℝ) *
            (X1 ^ r / (r.factorial : ℝ)) * (1 / (1 - yuEps r) ^ r)) := by rw [hYeq]
      _ ≤ (101 / 100 : ℝ) * (2 * (d : ℝ) * (yuS0 d B : ℝ) *
            (X1 ^ r / (r.factorial : ℝ)) * (4 / 3 : ℝ)) := by gcongr
      _ = (101 / 100 : ℝ) * (2 * (d : ℝ) * (yuS0 d B : ℝ)) *
            (X1 ^ r / (r.factorial : ℝ)) * (4 / 3 : ℝ) := by ring
  have hSK_eq : (yuS d B (yuKSteps d r) : ℝ) = (2 : ℝ) ^ yuKSteps d r * (yuS0 d B : ℝ) := by
    rw [yuS_def]; push_cast; rfl
  have hexp_r : (r - dT) + dT = r := by omega
  have hLHS : ((r - dT).factorial : ℝ) * (yuS0 d B : ℝ) * X1 ^ r * U ^ (r - dT) /
        ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r *
          (269 / 1000 : ℝ) ^ (r - dT) * (28 / 25 : ℝ) ^ dT) ≤
      ((r - dT).factorial : ℝ) * ((yuS' d B r + 1 : ℕ) : ℝ) *
        (yuT' n d B r volRatio : ℝ) ^ (r - dT) *
        (1 - yuEps r) ^ dT * (yuAVal n d / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT := by
    have hpowT := pow_le_pow_left₀ (by positivity) hT'_ge (r - dT)
    have hpowA := pow_le_pow_left₀ (by positivity) hA_ge dT
    have hA_comb : (yuAVal n d / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT =
        (yuAVal n d / (max 1 r' : ℝ) * 2) ^ dT := (mul_pow _ _ dT).symm
    have hrew : ((r - dT).factorial : ℝ) * (yuS0 d B : ℝ) * X1 ^ r * U ^ (r - dT) /
          ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
          ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r *
            (269 / 1000 : ℝ) ^ (r - dT) * (28 / 25 : ℝ) ^ dT) =
        ((r - dT).factorial : ℝ) *
          ((yuS d B (yuKSteps d r) : ℝ) / ((r + 1 : ℕ) : ℝ)) *
          ((269 / 1000 : ℝ) * X1 * U / ((r + 1 : ℕ) : ℝ)) ^ (r - dT) *
          (3 / 4 : ℝ) * ((28 / 25 : ℝ) * X1 / ((r + 1 : ℕ) : ℝ)) ^ dT := by
      rw [hSK_eq]
      have hXpow : X1 ^ (r - dT) * X1 ^ dT = X1 ^ r := by rw [← pow_add, hexp_r]
      have hrpow : ((r + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (r - dT) *
          ((r + 1 : ℕ) : ℝ) ^ dT = ((r + 1 : ℕ) : ℝ) ^ (r + 1) := by
        rw [← pow_succ', ← pow_add, show (r - dT) + 1 + dT = r + 1 by omega]
      have hp1 : ((269 / 1000 : ℝ) * X1 * U / ((r + 1 : ℕ) : ℝ)) ^ (r - dT) =
          (269 / 1000 : ℝ) ^ (r - dT) * X1 ^ (r - dT) * U ^ (r - dT) /
            ((r + 1 : ℕ) : ℝ) ^ (r - dT) := by rw [div_pow, mul_pow, mul_pow]
      have hp2 : ((28 / 25 : ℝ) * X1 / ((r + 1 : ℕ) : ℝ)) ^ dT =
          (28 / 25 : ℝ) ^ dT * X1 ^ dT / ((r + 1 : ℕ) : ℝ) ^ dT := by rw [div_pow, mul_pow]
      have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hp1, hp2, ← hXpow, ← hrpow]
      field_simp [hr1_ne]
    rw [hrew, mul_assoc _ ((yuAVal n d / (max 1 r' : ℝ)) ^ dT), hA_comb]
    gcongr
  have hRHS : ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
        ((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) * cvol * U ^ (r - dT) / covol ≤
      ((r - dT).factorial : ℝ) * (yuS0 d B : ℝ) * X1 ^ r * U ^ (r - dT) *
        (((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) *
          ((101 / 100 : ℝ) * (2 * (d : ℝ)) / (r.factorial : ℝ) * (4 / 3 : ℝ))) := by
    have h1 : ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
          ((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) * cvol * U ^ (r - dT) / covol =
        ((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) * ((r - dT).factorial : ℝ) *
          (((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) * volRatio) * U ^ (r - dT) := by
      rw [hfac_eq]; dsimp only [volRatio]; ring
    rw [h1]
    calc ((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) * ((r - dT).factorial : ℝ) *
            (((yuL0 n d B r volRatio - 1 : ℕ) : ℝ) * volRatio) * U ^ (r - dT)
        ≤ ((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) * ((r - dT).factorial : ℝ) *
            ((101 / 100 : ℝ) * (2 * (d : ℝ) * (yuS0 d B : ℝ)) *
              (X1 ^ r / (r.factorial : ℝ)) * (4 / 3 : ℝ)) * U ^ (r - dT) := by gcongr
      _ = ((r - dT).factorial : ℝ) * (yuS0 d B : ℝ) * X1 ^ r * U ^ (r - dT) *
            (((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) *
              ((101 / 100 : ℝ) * (2 * (d : ℝ)) /
                (r.factorial : ℝ) * (4 / 3 : ℝ))) := by ring
  have hcomb := hLHS.trans (hle.trans hRHS)
  have hcom_pos : 0 < ((r - dT).factorial : ℝ) * (yuS0 d B : ℝ) * X1 ^ r * U ^ (r - dT) := by
    have hfac_pos : (0 : ℝ) < ((r - dT).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hcancel : (3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r *
        (269 / 1000 : ℝ) ^ (r - dT) * (28 / 25 : ℝ) ^ dT / ((r + 1 : ℕ) : ℝ) ^ (r + 1) ≤
      ((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) *
        ((101 / 100 : ℝ) * (2 * (d : ℝ)) / (r.factorial : ℝ) * (4 / 3 : ℝ)) := by
    have hmul : (((r - dT).factorial : ℝ) * (yuS0 d B : ℝ) * X1 ^ r * U ^ (r - dT)) *
          ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r *
            (269 / 1000 : ℝ) ^ (r - dT) * (28 / 25 : ℝ) ^ dT /
            ((r + 1 : ℕ) : ℝ) ^ (r + 1)) ≤
        (((r - dT).factorial : ℝ) * (yuS0 d B : ℝ) * X1 ^ r * U ^ (r - dT)) *
          (((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) *
            ((101 / 100 : ℝ) * (2 * (d : ℝ)) / (r.factorial : ℝ) * (4 / 3 : ℝ))) := by
      calc _ = ((r - dT).factorial : ℝ) * (yuS0 d B : ℝ) * X1 ^ r * U ^ (r - dT) /
              ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
              ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r *
                (269 / 1000 : ℝ) ^ (r - dT) * (28 / 25 : ℝ) ^ dT) := by ring
        _ ≤ _ := hcomb
    exact le_of_mul_le_mul_left hmul hcom_pos
  have hmult_pos : 0 < ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
      (1000 / 269 : ℝ) ^ (r - dT) * (25 / 28 : ℝ) ^ dT := by positivity
  have hstep := mul_le_mul_of_nonneg_right hcancel hmult_pos.le
  have hlhs_simp :
      ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r *
        (269 / 1000 : ℝ) ^ (r - dT) * (28 / 25 : ℝ) ^ dT / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) *
      (((r + 1 : ℕ) : ℝ) ^ (r + 1) * (1000 / 269 : ℝ) ^ (r - dT) * (25 / 28 : ℝ) ^ dT) =
      (3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r := by
    have h1 : (269 / 1000 : ℝ) ^ (r - dT) * (1000 / 269 : ℝ) ^ (r - dT) = 1 := by
      rw [← mul_pow]; norm_num
    have h2 : (28 / 25 : ℝ) ^ dT * (25 / 28 : ℝ) ^ dT = 1 := by
      rw [← mul_pow]; norm_num
    have hr1_ne : ((r + 1 : ℕ) : ℝ) ^ (r + 1) ≠ 0 := by positivity
    calc ((3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r *
            (269 / 1000 : ℝ) ^ (r - dT) * (28 / 25 : ℝ) ^ dT /
            ((r + 1 : ℕ) : ℝ) ^ (r + 1)) *
          (((r + 1 : ℕ) : ℝ) ^ (r + 1) * (1000 / 269 : ℝ) ^ (r - dT) * (25 / 28 : ℝ) ^ dT)
        = (3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r *
            (((r + 1 : ℕ) : ℝ) ^ (r + 1) / ((r + 1 : ℕ) : ℝ) ^ (r + 1)) *
            ((269 / 1000 : ℝ) ^ (r - dT) * (1000 / 269 : ℝ) ^ (r - dT)) *
            ((28 / 25 : ℝ) ^ dT * (25 / 28 : ℝ) ^ dT) := by ring
      _ = (3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r := by rw [div_self hr1_ne, h1, h2]; ring
  have hrhs_le :
      (((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) *
        ((101 / 100 : ℝ) * (2 * (d : ℝ)) / (r.factorial : ℝ) * (4 / 3 : ℝ))) *
      (((r + 1 : ℕ) : ℝ) ^ (r + 1) * (1000 / 269 : ℝ) ^ (r - dT) * (25 / 28 : ℝ) ^ dT) ≤
      ((101 / 100 : ℝ) * 2 * (4 / 3 : ℝ)) *
        ((d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r) := by
    have hch13 := choose_exp_le_thirteen_pow (r := r) (k := dT) (by omega)
    calc (((r + 1 : ℕ) : ℝ) * (r.choose dT : ℝ) *
            ((101 / 100 : ℝ) * (2 * (d : ℝ)) / (r.factorial : ℝ) * (4 / 3 : ℝ))) *
          (((r + 1 : ℕ) : ℝ) ^ (r + 1) * (1000 / 269 : ℝ) ^ (r - dT) * (25 / 28 : ℝ) ^ dT)
        = ((101 / 100 : ℝ) * 2 * (4 / 3 : ℝ)) *
            ((d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) *
            (((r + 1 : ℕ) : ℝ) ^ r / (r.factorial : ℝ) *
              ((r.choose dT : ℝ) * (1000 / 269 : ℝ) ^ (r - dT) * (25 / 28 : ℝ) ^ dT)) := by
            rw [pow_succ]; ring
      _ ≤ ((101 / 100 : ℝ) * 2 * (4 / 3 : ℝ)) *
            ((d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2) * (13 : ℝ) ^ r := by gcongr
      _ = ((101 / 100 : ℝ) * 2 * (4 / 3 : ℝ)) *
            ((d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r) := by ring
  have hlhs_ge : 12 * ((d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r) ≤
      (3 / 4 : ℝ) * (2 : ℝ) ^ yuKSteps d r := by
    have h2K := two_pow_K_ge_yuRSNat d r
    have h4 : (4 : ℝ) ≤ (Nat.clog 2 d : ℝ) + 4 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 d)]
    have h16 :
        16 * ((d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r) ≤
          (2 : ℝ) ^ yuKSteps d r := by
      calc 16 * ((d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r)
          = 4 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r * 4 := by ring
        _ ≤ 4 * (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r *
              ((Nat.clog 2 d : ℝ) + 4) := by gcongr
        _ ≤ (2 : ℝ) ^ yuKSteps d r := h2K
    linarith
  have hpos_core : 0 < (d : ℝ) * ((r + 1 : ℕ) : ℝ) ^ 2 * (13 : ℝ) ^ r := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    positivity
  rw [hlhs_simp] at hstep
  nlinarith

end CaseRefutations

end NumberField.YuPadic
