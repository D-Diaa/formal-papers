module

public import PaperLib.Probability.RandomMatrixUniversality.DysonPositivity

/-!
# Multi-Scale Parabolic Oscillation Decay for `dysonProp`

This module combines `prob_dysonProp_positivity_compl_le`, `prob_dysonProp_shell_tail_compl_le`,
and `parabolic_oscillation_decay` to establish `prob_dysonProp_oscillation_decay_compl_le`:
multi-scale forward parabolic oscillation decay
`|(dysonProp 0 J *ᵥ u₀) x - (dysonProp 0 J *ᵥ u₀) y| ≤ C_osc * U_max * N ^ (-c_osc)` on
`idxBall i (N ^ (3 / 400))` at time `h_tot = 3 * r_inf(1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix BigOperators

namespace ProbabilityTheory

section DysonOscillation

/-- **High-probability multi-scale parabolic oscillation decay** for the discrete Dyson semigroup
`dysonProp` along `dysonChain`: across `M = ⌊(1/400) log N / log Γ⌋` geometric scales down to
`R_min' = N ^ (3 / 400)` at total time `h_tot = 3 * r_inf(1)`, outside an event of probability
`≤ 10 * N^2 * exp(-c_exp * N^(3/2000)) + err_h`, every solution with `|u₀| ≤ U_max` has
oscillation at most `4 * U_max * N ^ (-c_osc)` on `idxBall i (N ^ (3 / 400))`. -/
theorem prob_dysonProp_oscillation_decay_compl_le {κ' : ℝ}
    (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ c_osc > (0 : ℝ), ∃ C_osc > (0 : ℝ), ∃ c_exp > (0 : ℝ), ∃ C_h > (0 : ℝ),
      ∃ Γ : ℝ, 8 ≤ Γ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        let R_min' : ℝ := (N : ℝ) ^ ((3 : ℝ) / 400)
        let M : ℕ := Nat.floor (((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ)
        let R₁ : ℝ := Γ ^ (M - 1) * R_min'
        let h_tot : ℝ := 3 * ((2 / bulkMinDensity κ') * (R₁ / (N : ℝ)))
        1 ≤ M ∧ 0 < h_tot ∧ h_tot ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) ∧
        ∀ (J : ℕ), 3 * Γ ^ M ≤ (J : ℝ) →
          let h : ℝ := h_tot / (J : ℝ)
          let δ : ℝ := 1 - Real.exp (-h)
          h ≤ 1 / 2 →
          ∀ {δ_rig r_gap R_G U_max : ℝ},
            0 ≤ δ_rig → δ_rig ≤ (N : ℝ) ^ (-(1 : ℝ) + (1 : ℝ) / 200) →
            0 < r_gap → 0 ≤ R_G → 0 ≤ U_max →
            Real.sqrt δ * R_G ≤ Real.sqrt (1 - δ) * r_gap / 8 →
            let err_h : ℝ :=
              C_h * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 19 * (1 + 1 / r_gap) ^ 6
            err_h ≤ 1 →
            ∀ (x₀ u₀ : Fin N → ℝ) (i : Fin N),
              (∀ x, |u₀ x| ≤ U_max) →
              κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 → (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
              ∃ Bad : Set (Fin J → Fin N × Fin N → ℝ),
                (dysonChainMeasure N J).real Bad ≤
                  10 * (N : ℝ) ^ 2 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) + err_h ∧
                ∀ g, g ∉ Bad →
                  dysonGoodTraj 0 J (Nat.zero_add J).le δ x₀ κ' δ_rig r_gap R_G g →
                  ∀ x ∈ idxBall i R_min', ∀ y ∈ idxBall i R_min',
                    |(dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
                        h 0 J *ᵥ u₀) x -
                     (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
                        h 0 J *ᵥ u₀) y| ≤
                      C_osc * U_max * (N : ℝ) ^ (-c_osc) := by
  have hκp : 0 < κ' := hκ'.1
  have hρ_pos : 0 < bulkMinDensity κ' := bulkMinDensity_pos hκ'
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, c_pos, hcpos_pos, C_pos, hCpos_pos, c_top, hctop_pos,
    C_h_pos, hChpos_pos, N_pos, hNpos1, hPos_thm⟩ := prob_dysonProp_positivity_compl_le hκ'
  obtain ⟨C_t, hCt_pos, c_st, hcst_pos, C_st, hCst_pos, C_h_st, hChst_pos,
    N_st, hNst1, hSt_thm⟩ := prob_dysonProp_shell_tail_compl_le hκ'
  set Γ : ℝ := max 8 (128 * C_t / δ₀)
  have hΓ8 : 8 ≤ Γ := le_max_left _ _
  have hΓ_pos : 0 < Γ := by linarith only [hΓ8]
  have hlogΓ_ge1 : 1 ≤ Real.log Γ := by
    have h1 : Real.exp 1 ≤ 8 := by
      have h2 := Real.add_one_le_exp (-(1 / 6 : ℝ))
      have h3 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
        calc (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 :=
              pow_le_pow_left₀ (by norm_num) (by linarith only [h2]) 6
          _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : Real.exp 1 ≤ (6 / 5 : ℝ) ^ 6 := by
        rw [show (6 / 5 : ℝ) ^ 6 = ((5 / 6 : ℝ) ^ 6)⁻¹ by norm_num,
          show Real.exp 1 = (Real.exp (-1))⁻¹ by rw [Real.exp_neg, inv_inv]]
        exact inv_anti₀ (by positivity) h3
      have h5 : (6 / 5 : ℝ) ^ 6 ≤ 8 := by norm_num
      exact h4.trans h5
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log Γ := Real.log_le_log (Real.exp_pos 1) (h1.trans hΓ8)
  have hlogΓ_pos : 0 < Real.log Γ := by linarith only [hlogΓ_ge1]
  set θ : ℝ := 1 - δ₀ / 4
  have hθ_ge : (3 / 4 : ℝ) ≤ θ := by dsimp only [θ]; linarith only [hδ₀_le1]
  have hθ_pos : 0 < θ := by linarith only [hθ_ge]
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith only [hδ₀_pos]
  have hneg_logθ_pos : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ_pos hθ_lt1)
  set c_osc : ℝ := (-Real.log θ) / (400 * Real.log Γ)
  have hcosc_pos : 0 < c_osc := by dsimp only [c_osc]; positivity
  set c_exp : ℝ := min c_pos c_st
  have hcexp_pos : 0 < c_exp := by dsimp only [c_exp]; positivity
  set C_h : ℝ := 2 * max C_h_pos C_h_st
  have hCh_pos : 0 < C_h := by dsimp only [C_h]; positivity
  set c_all_top : ℝ := min c_top (min (κ' / 8) (κ' * bulkMinDensity κ' / 200))
  have hcall_pos : 0 < c_all_top := by dsimp only [c_all_top]; positivity
  -- Thresholds on `N`
  let N_1 : ℕ := Nat.ceil (Γ ^ (400 : ℕ)) + 1
  let N_2 : ℕ := Nat.ceil ((max C_pos C_st) ^ (134 : ℕ)) + 1
  let N_3 : ℕ := Nat.ceil ((1 / c_all_top) ^ (2 : ℕ)) + 1
  let N_4 : ℕ := Nat.ceil ((6 / bulkMinDensity κ') ^ (400 : ℕ)) + 1
  let N_5 : ℕ := Nat.ceil ((32 / κ') ^ (2 : ℕ)) + 1
  let N₀ : ℕ := max (max N_pos N_st) (max (max N_1 N_2) (max N_3 (max N_4 N_5)))
  have hN₀1 : 1 ≤ N₀ := le_trans hNpos1 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c_osc, hcosc_pos, 4, by norm_num, c_exp, hcexp_pos, C_h, hCh_pos, Γ, hΓ8,
    N₀, hN₀1, ?_⟩
  intro N hN R_min' M R₁ h_tot
  have hN_pos' : N_pos ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_st' : N_st ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans hNpos1 hN_pos'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge_Γ400 : Γ ^ (400 : ℕ) ≤ (N : ℝ) := by
    have h1 : N_1 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le h1)
  have hN_ge_C134 : (max C_pos C_st) ^ (134 : ℕ) ≤ (N : ℝ) := by
    have h1 : N_2 ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le h1)
  have hN_ge_top2 : (1 / c_all_top) ^ (2 : ℕ) ≤ (N : ℝ) := by
    have h1 : N_3 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le h1)
  have hN_ge_ρ400 : (6 / bulkMinDensity κ') ^ (400 : ℕ) ≤ (N : ℝ) := by
    have h1 : N_4 ≤ N :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le h1)
  have hN_ge_κ2 : (32 / κ') ^ (2 : ℕ) ≤ (N : ℝ) := by
    have h1 : N_5 ≤ N :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hN
    exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le h1)
  have hM_ge1 : 1 ≤ M := by
    refine Nat.le_floor ?_
    rw [Nat.cast_one, one_le_div hlogΓ_pos]
    have hlog := Real.log_le_log (by positivity) hN_ge_Γ400
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by
    have h1 : (M : ℝ) ≤ ((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ :=
      Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hN_ge1)) hlogΓ_pos.le)
    have h2 : Real.log (N : ℝ) ≤ (N : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos hN_pos]
    have h3 : ((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ ≤ Real.log (N : ℝ) := by
      rw [div_le_iff₀ hlogΓ_pos]
      nlinarith only [hlogΓ_ge1, Real.log_nonneg hN_ge1]
    exact h1.trans (h3.trans h2)
  have hRmin'_pos : 0 < R_min' := Real.rpow_pos_of_pos hN_pos _
  have hRmin'_ge1 : 1 ≤ R_min' := Real.one_le_rpow hN_ge1 (by norm_num)
  have hRmin'_ge_C : max C_pos C_st ≤ R_min' := by
    by_cases hle1 : max C_pos C_st ≤ 1
    · exact hle1.trans hRmin'_ge1
    · push Not at hle1
      have h1 := Real.rpow_le_rpow (by positivity) hN_ge_C134 (by norm_num : (0 : ℝ) ≤ 3 / 400)
      have h2 : ((max C_pos C_st) ^ (134 : ℕ)) ^ ((3 : ℝ) / 400) =
          (max C_pos C_st) ^ ((402 : ℝ) / 400) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h3 : max C_pos C_st ≤ (max C_pos C_st) ^ ((402 : ℝ) / 400) := by
        conv_lhs => rw [← Real.rpow_one (max C_pos C_st)]
        exact Real.rpow_le_rpow_of_exponent_le hle1.le (by norm_num)
      exact h3.trans (h2 ▸ h1)
  have hΓM_le : Γ ^ M ≤ (N : ℝ) ^ ((1 : ℝ) / 400) := by
    have h1 : (M : ℝ) * Real.log Γ ≤ ((1 : ℝ) / 400) * Real.log (N : ℝ) :=
      (le_div_iff₀ hlogΓ_pos).mp
        (Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hN_ge1)) hlogΓ_pos.le))
    calc Γ ^ M = Real.exp ((M : ℝ) * Real.log Γ) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hΓ_pos, mul_comm]
      _ ≤ Real.exp (((1 : ℝ) / 400) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr h1
      _ = (N : ℝ) ^ ((1 : ℝ) / 400) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
  have hR0_le : Γ ^ M * R_min' ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
    calc Γ ^ M * R_min' ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ ((3 : ℝ) / 400) :=
          mul_le_mul_of_nonneg_right hΓM_le hRmin'_pos.le
      _ = (N : ℝ) ^ ((1 : ℝ) / 100) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hR1_le_R0 : R₁ ≤ Γ ^ M * R_min' :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hΓ8]) (Nat.sub_le M 1))
      hRmin'_pos.le
  have hhtot_pos : 0 < h_tot := by dsimp only [h_tot, R₁]; positivity
  have hhtot_le : h_tot ≤ (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) := by
    have hρN : 6 / bulkMinDensity κ' ≤ (N : ℝ) ^ ((1 : ℝ) / 400) := by
      have h1 := Real.rpow_le_rpow (by positivity) hN_ge_ρ400 (by norm_num : (0 : ℝ) ≤ 1 / 400)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((400 : ℕ) : ℝ) * ((1 : ℝ) / 400) = 1 by norm_num, Real.rpow_one] at h1
    dsimp only [h_tot]
    calc 3 * ((2 / bulkMinDensity κ') * (R₁ / (N : ℝ)))
        = (6 / bulkMinDensity κ') * R₁ * (N : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 400) * (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ (-(1 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hρN (hR1_le_R0.trans hR0_le) (by dsimp only [R₁]; positivity)
              (by positivity)) (by positivity)
      _ = (N : ℝ) ^ (-(1 : ℝ) + 1 / 80) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
  refine ⟨hM_ge1, hhtot_pos, hhtot_le, ?_⟩
  intro J hJ_ge h δ hh1 δ_rig r_gap R_G U_max hδ0 hδ_rig hr hRG hU hsmall err_h herr1
    x₀ u₀ i hu₀ hi1 hi2
  have hJ_pos : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJ_ge
  have hh0 : 0 < h := div_pos hhtot_pos hJ_pos
  have hN100_le_top : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ c_all_top * (N : ℝ) := by
    have h1 : 1 / c_all_top ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h2 := Real.rpow_le_rpow (by positivity) hN_ge_top2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at h2
    have h3 : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h4 : (1 / c_all_top) * (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) := by
      calc (1 / c_all_top) * (N : ℝ) ^ ((1 : ℝ) / 100)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hm := mul_le_mul_of_nonneg_left h4 hcall_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hcall_pos.ne', one_mul] at hm
  have hδκ : δ_rig ≤ κ' / 32 := by
    have h1 : 32 / κ' ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h2 := Real.rpow_le_rpow (by positivity) hN_ge_κ2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at h2
    have h3 : (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h4 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ κ' / 32 := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hN_pos.le,
        show κ' / 32 = (32 / κ')⁻¹ by field_simp [hκp.ne']]
      exact inv_anti₀ (by positivity) h1
    exact hδ_rig.trans (h3.trans h4)
  let R_min : ℝ := (N : ℝ) ^ ((1 : ℝ) / 200)
  have hRmin1 : 1 ≤ R_min := Real.one_le_rpow hN_ge1 (by norm_num)
  have hNδ : (N : ℝ) * δ_rig ≤ R_min := by
    calc (N : ℝ) * δ_rig ≤ (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) :=
          mul_le_mul_of_nonneg_left hδ_rig hN_pos.le
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 1 / 200) := by rw [Real.rpow_one]
      _ = R_min := by rw [← Real.rpow_add hN_pos]; dsimp only [R_min]; norm_num
  have hRmin_le_Rmin' : R_min ≤ R_min' ^ ((3 : ℝ) / 4) := by
    dsimp only [R_min, R_min']
    rw [← Real.rpow_mul hN_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  let R : ℕ → ℝ := fun r ↦ Γ ^ (M - r) * R_min'
  let t : ℕ → ℕ := fun k ↦ if k < M then J - Nat.floor ((J : ℝ) / Γ ^ k) else J
  have ht0 : t 0 = 0 := by
    have hM0 : 0 < M := hM_ge1
    simp only [t, hM0, ↓reduceIte, pow_zero, div_one, Nat.floor_natCast, Nat.sub_self]
  have htM : t M = J := by simp only [t, lt_irrefl, ↓reduceIte]
  have ht_le_J : ∀ k, t k ≤ J := fun k ↦ by
    dsimp only [t]; split_ifs <;> omega
  have ht_mono : ∀ k < M, t k ≤ t (k + 1) := fun k hk ↦ by
    dsimp only [t]; simp only [hk, ↓reduceIte]
    split_ifs with hk1
    · refine Nat.sub_le_sub_left (Nat.floor_mono ?_) J
      exact div_le_div_of_nonneg_left hJ_pos.le (by positivity)
        (pow_le_pow_right₀ (by linarith only [hΓ8]) (Nat.le_succ k))
    · exact Nat.sub_le J _
  have hLk_eq : ∀ k < M, J - t k = Nat.floor ((J : ℝ) / Γ ^ k) := fun k hk ↦ by
    have hfl_le : Nat.floor ((J : ℝ) / Γ ^ k) ≤ J := Nat.floor_le_of_le (by
      exact div_le_self hJ_pos.le (one_le_pow₀ (by linarith only [hΓ8])))
    simp only [t, hk, ↓reduceIte]; omega
  have hLk_h_bounds : ∀ k < M,
      let r_inf_k := (2 / bulkMinDensity κ') * (R (k + 1) / (N : ℝ))
      2 * r_inf_k ≤ ((J - t k : ℕ) : ℝ) * h ∧ ((J - t k : ℕ) : ℝ) * h ≤ 4 * r_inf_k := by
    intro k hk r_inf_k
    have hRk1 : R (k + 1) = R₁ / Γ ^ k := by
      dsimp only [R, R₁]
      rw [show Γ ^ (M - 1) * R_min' / Γ ^ k = (Γ ^ (M - 1) / Γ ^ k) * R_min' by ring]
      congr 1
      have hadd : (M - (k + 1)) + k = M - 1 := by omega
      rw [eq_div_iff (pow_ne_zero k hΓ_pos.ne'), ← pow_add, hadd]
    have h3r : 3 * r_inf_k = h_tot / Γ ^ k := by
      dsimp only [r_inf_k, h_tot]; rw [hRk1]; ring
    rw [hLk_eq k hk]
    constructor
    · have hfl : (J : ℝ) / Γ ^ k - 1 ≤ (Nat.floor ((J : ℝ) / Γ ^ k) : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      have hJ_big : 3 * Γ ^ k ≤ (J : ℝ) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hΓ8]) hk.le)
          (by norm_num)).trans hJ_ge
      have hh_le_r : h ≤ r_inf_k := by
        have h1 : h_tot / (J : ℝ) ≤ h_tot / (3 * Γ ^ k) :=
          div_le_div_of_nonneg_left hhtot_pos.le (by positivity) hJ_big
        have h2 : h_tot / (3 * Γ ^ k) = r_inf_k := by
          rw [show h_tot / (3 * Γ ^ k) = (h_tot / Γ ^ k) / 3 by ring, ← h3r]; ring
        exact h1.trans_eq h2
      calc 2 * r_inf_k ≤ 3 * r_inf_k - h := by linarith only [hh_le_r]
        _ = ((J : ℝ) / Γ ^ k - 1) * h := by
            rw [h3r]; dsimp only [h]; field_simp [hJ_pos.ne', hΓ_pos.ne']
        _ ≤ (Nat.floor ((J : ℝ) / Γ ^ k) : ℝ) * h := mul_le_mul_of_nonneg_right hfl hh0.le
    · have hfl : (Nat.floor ((J : ℝ) / Γ ^ k) : ℝ) ≤ (J : ℝ) / Γ ^ k :=
        Nat.floor_le (by positivity)
      calc (Nat.floor ((J : ℝ) / Γ ^ k) : ℝ) * h ≤ ((J : ℝ) / Γ ^ k) * h :=
            mul_le_mul_of_nonneg_right hfl hh0.le
        _ = h_tot / Γ ^ k := by dsimp only [h]; field_simp [hJ_pos.ne', hΓ_pos.ne']
        _ = 3 * r_inf_k := h3r.symm
        _ ≤ 4 * r_inf_k := by
            have hrp : 0 < r_inf_k := by dsimp only [r_inf_k, R]; positivity
            linarith only [hrp]
  have hhalf_step : ∀ k < M, (J - t k) / 2 ≤ t (k + 1) - t k := fun k hk ↦ by
    rw [hLk_eq k hk]
    by_cases hk1 : k + 1 < M
    · have hfl_le : Nat.floor ((J : ℝ) / Γ ^ k) ≤ J :=
        Nat.floor_le_of_le (div_le_self hJ_pos.le (one_le_pow₀ (by linarith only [hΓ8])))
      have hfl1_le : Nat.floor ((J : ℝ) / Γ ^ (k + 1)) ≤ Nat.floor ((J : ℝ) / Γ ^ k) :=
        Nat.floor_mono (div_le_div_of_nonneg_left hJ_pos.le (by positivity)
          (pow_le_pow_right₀ (by linarith only [hΓ8]) (Nat.le_succ k)))
      have h2le : 2 * Nat.floor ((J : ℝ) / Γ ^ (k + 1)) ≤ Nat.floor ((J : ℝ) / Γ ^ k) := by
        have hJ_big : 24 ≤ (J : ℝ) / Γ ^ k := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 8 * Γ ^ k ≤ Γ ^ M := by
            calc 8 * Γ ^ k ≤ Γ * Γ ^ k := mul_le_mul_of_nonneg_right hΓ8 (by positivity)
              _ = Γ ^ (k + 1) := (pow_succ' Γ k).symm
              _ ≤ Γ ^ M := pow_le_pow_right₀ (by linarith only [hΓ8]) hk
          linarith only [h1, hJ_ge]
        have hfl_lo : (1 / 2 : ℝ) * ((J : ℝ) / Γ ^ k) ≤ (Nat.floor ((J : ℝ) / Γ ^ k) : ℝ) := by
          have := (Nat.sub_one_lt_floor ((J : ℝ) / Γ ^ k)).le
          linarith only [this, hJ_big]
        have hfl1_hi : (2 : ℝ) * (Nat.floor ((J : ℝ) / Γ ^ (k + 1)) : ℝ) ≤
            (1 / 4 : ℝ) * ((J : ℝ) / Γ ^ k) := by
          have h1 : (Nat.floor ((J : ℝ) / Γ ^ (k + 1)) : ℝ) ≤ (J : ℝ) / Γ ^ (k + 1) :=
            Nat.floor_le (by positivity)
          have h2 : (2 : ℝ) * ((J : ℝ) / Γ ^ (k + 1)) ≤ (1 / 4 : ℝ) * ((J : ℝ) / Γ ^ k) := by
            rw [pow_succ, show (2 : ℝ) * ((J : ℝ) / (Γ ^ k * Γ)) =
              (2 / Γ) * ((J : ℝ) / Γ ^ k) by ring]
            exact mul_le_mul_of_nonneg_right
              ((div_le_iff₀ hΓ_pos).mpr (by linarith only [hΓ8])) (by positivity)
          linarith only [h1, h2]
        have hcast : ((2 * Nat.floor ((J : ℝ) / Γ ^ (k + 1)) : ℕ) : ℝ) ≤
            (Nat.floor ((J : ℝ) / Γ ^ k) : ℝ) := by
          push_cast; linarith only [hfl_lo, hfl1_hi, hJ_big]
        exact_mod_cast hcast
      simp only [t, hk, hk1, ↓reduceIte]; omega
    · simp only [t, hk, hk1, ↓reduceIte]
      have hfl_le : Nat.floor ((J : ℝ) / Γ ^ k) ≤ J :=
        Nat.floor_le_of_le (div_le_self hJ_pos.le (one_le_pow₀ (by linarith only [hΓ8])))
      omega
  have herr_single_pos : C_h_pos * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
      (1 + 1 / r_gap) ^ 6 ≤ err_h / (2 * (N : ℝ) ^ 2) := by
    have h1 : 2 * C_h_pos ≤ C_h :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have h2 : (C_h_pos * (2 * (N : ℝ) ^ 2)) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
        (1 + 1 / r_gap) ^ 6) ≤ (C_h * (N : ℝ) ^ 2) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
        (1 + 1 / r_gap) ^ 6) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [h1, sq_nonneg (N : ℝ)]) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc C_h_pos * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 *
          (2 * (N : ℝ) ^ 2)
        = (C_h_pos * (2 * (N : ℝ) ^ 2)) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
          (1 + 1 / r_gap) ^ 6) := by ac_rfl
      _ ≤ (C_h * (N : ℝ) ^ 2) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
          (1 + 1 / r_gap) ^ 6) := h2
      _ = err_h := by
          dsimp only [err_h]
          rw [show (N : ℝ) ^ 19 = (N : ℝ) ^ 2 * (N : ℝ) ^ 17 by ring]; ac_rfl
  have herr_single_st : C_h_st * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
      (1 + 1 / r_gap) ^ 6 ≤ err_h / (2 * (N : ℝ) ^ 2) := by
    have h1 : 2 * C_h_st ≤ C_h :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have h2 : (C_h_st * (2 * (N : ℝ) ^ 2)) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
        (1 + 1 / r_gap) ^ 6) ≤ (C_h * (N : ℝ) ^ 2) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
        (1 + 1 / r_gap) ^ 6) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [h1, sq_nonneg (N : ℝ)]) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc C_h_st * Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 * (1 + 1 / r_gap) ^ 6 *
          (2 * (N : ℝ) ^ 2)
        = (C_h_st * (2 * (N : ℝ) ^ 2)) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
          (1 + 1 / r_gap) ^ 6) := by ac_rfl
      _ ≤ (C_h * (N : ℝ) ^ 2) * (Real.sqrt h * (1 + R_G) ^ 9 * (N : ℝ) ^ 17 *
          (1 + 1 / r_gap) ^ 6) := h2
      _ = err_h := by
          dsimp only [err_h]
          rw [show (N : ℝ) ^ 19 = (N : ℝ) ^ 2 * (N : ℝ) ^ 17 by ring]; ac_rfl
  have herr_div_le1 : err_h / (2 * (N : ℝ) ^ 2) ≤ 1 := by
    exact (div_le_self (by dsimp only [err_h]; positivity)
      (by nlinarith only [one_le_pow₀ hN_ge1 (n := 2)])).trans herr1
  have hR_bounds : ∀ r ≤ M, max C_pos C_st ≤ R r ∧ R r ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := fun r hrM ↦ by
    have h1 : R_min' ≤ R r := by
      dsimp only [R]; exact le_mul_of_one_le_left hRmin'_pos.le
        (one_le_pow₀ (by linarith only [hΓ8]))
    have h2 : R r ≤ Γ ^ M * R_min' := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [hΓ8]) (Nat.sub_le M r)) hRmin'_pos.le
    exact ⟨hRmin'_ge_C.trans h1, h2.trans hR0_le⟩
  let uSol : (Fin J → Fin N × Fin N → ℝ) → ℕ → Fin N → ℝ := fun g s ↦
    dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h 0 s *ᵥ u₀
  -- Positivity bad sets for `k : Fin M`
  have hPos_ex : ∀ k : Fin M,
      ∃ Bad_p : Set (Fin J → Fin N × Fin N → ℝ),
        (dysonChainMeasure N J).real Bad_p ≤
          5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) + err_h / (2 * (N : ℝ) ^ 2) ∧
        ∀ g, g ∉ Bad_p → dysonGoodTraj 0 J (Nat.zero_add J).le δ x₀ κ' δ_rig r_gap R_G g →
          ∀ j, t (k.val + 1) ≤ j → j ≤ J → ∀ x ∈ idxBall i (R (k.val + 1)),
            δ₀ ≤ (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
              h (t k.val) j *ᵥ
              fun y ↦ if y ∈ oscHalfSet i R t (uSol g) U_max δ₀ k.val then 1 else 0) x := by
    intro k
    have hk : k.val < M := k.isLt
    have hRk1 := hR_bounds (k.val + 1) hk
    have hRk1_ge_Rmin' : R_min' ≤ R (k.val + 1) := by
      dsimp only [R]; exact le_mul_of_one_le_left hRmin'_pos.le
        (one_le_pow₀ (by linarith only [hΓ8]))
    have hS_meas : ∀ y : Fin N, Measurable fun g : Fin J → Fin N × Fin N → ℝ ↦
        if y ∈ oscHalfSet i R t (uSol g) U_max δ₀ k.val then (1 : ℝ) else 0 :=
      (measurable_oscBounds_and_oscHalfSet hh0.le x₀ u₀ i R t U_max δ₀ k.val).2.2
    have hS_adapt : ∀ g₁ g₂ : Fin J → Fin N × Fin N → ℝ,
        (∀ r : Fin J, r.val < t k.val → g₁ r = g₂ r) →
        oscHalfSet i R t (uSol g₁) U_max δ₀ k.val =
          oscHalfSet i R t (uSol g₂) U_max δ₀ k.val := fun g₁ g₂ h12 ↦
      (oscBounds_and_oscHalfSet_adapted δ h x₀ u₀ i R t U_max δ₀ k.val
        (fun r hr ↦ ht_mono r (lt_trans hr hk)) h12).2
    obtain ⟨Bad_p, hBp_prob, hBp_good⟩ := hPos_thm N J (t k.val) (J - t k.val) hN_pos'
      (by have := ht_le_J k.val; omega) hh0 hh1 hδ0 hδκ
      ((le_max_left _ _).trans hRk1.1)
      (hRk1.2.trans (hN100_le_top.trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le)))
      hRmin1 (hRmin_le_Rmin'.trans (Real.rpow_le_rpow hRmin'_pos.le hRk1_ge_Rmin' (by norm_num)))
      hNδ (hLk_h_bounds k.val hk).1 (hLk_h_bounds k.val hk).2 hr hRG hsmall
      (herr_single_pos.trans herr_div_le1) x₀ i hi1 hi2
      hS_meas hS_adapt (fun g ↦ oscHalfSet_subset i R t (uSol g) U_max δ₀ k.val)
      (fun g ↦ card_oscHalfSet_ge i R t (uSol g) U_max δ₀ k.val)
    refine ⟨Bad_p, ?_, ?_⟩
    · have hexp : Real.exp (-c_pos * R (k.val + 1) ^ ((1 : ℝ) / 5)) ≤
          Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (N : ℝ) ^ ((3 : ℝ) / 2000) ≤ R (k.val + 1) ^ ((1 : ℝ) / 5) := by
          calc (N : ℝ) ^ ((3 : ℝ) / 2000) = R_min' ^ ((1 : ℝ) / 5) := by
                dsimp only [R_min']; rw [← Real.rpow_mul hN_pos.le]; norm_num
            _ ≤ R (k.val + 1) ^ ((1 : ℝ) / 5) :=
                Real.rpow_le_rpow hRmin'_pos.le hRk1_ge_Rmin' (by norm_num)
        have h2 : c_exp ≤ c_pos := min_le_left _ _
        nlinarith only [h1, h2, hcexp_pos, Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 2000)]
      linarith only [hBp_prob, hexp, herr_single_pos]
    · intro g hg hgood j hj1 hj2 x hx
      have hsub := dysonGoodTraj_subinterval (Nat.zero_add J).le (k₀ := t k.val)
        (L := J - t k.val) (by have := ht_le_J k.val; omega) hgood
      have htk_le_j : t k.val ≤ j := (ht_mono k.val hk).trans hj1
      have hn1 : (J - t k.val) / 2 ≤ j - t k.val :=
        (hhalf_step k.val hk).trans (Nat.sub_le_sub_right hj1 _)
      have hn2 : j - t k.val ≤ J - t k.val := Nat.sub_le_sub_right hj2 _
      have hadd : t k.val + (j - t k.val) = j := by omega
      simpa only [hadd] using hBp_good g hg hsub (j - t k.val) hn1 hn2 x hx
  -- Shell-tail bad sets for `(k, ℓ) : Fin M × Fin M` with `ℓ ≤ k`
  have hSt_ex : ∀ p : Fin M × Fin M,
      ∃ Bad_s : Set (Fin J → Fin N × Fin N → ℝ),
        (dysonChainMeasure N J).real Bad_s ≤
          5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) + err_h / (2 * (N : ℝ) ^ 2) ∧
        ∀ g, g ∉ Bad_s → dysonGoodTraj 0 J (Nat.zero_add J).le δ x₀ κ' δ_rig r_gap R_G g →
          p.2.val ≤ p.1.val → ∀ j, t (p.1.val + 1) ≤ j → j ≤ J →
            ∀ x ∈ idxBall i (R (p.1.val + 1)),
              ∑ y ∈ Finset.univ \ idxBall i (R (p.1.val - p.2.val)),
                dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j))
                  h (t p.1.val) j x y ≤ C_t / (Γ / 2) ^ (p.2.val + 1) := by
    intro ⟨k, ℓ⟩
    by_cases hℓk : ℓ.val ≤ k.val
    · have hk : k.val < M := k.isLt
      have hRk1 := hR_bounds (k.val + 1) hk
      have hRkℓ := hR_bounds (k.val - ℓ.val) (by omega)
      have hRk1_ge_Rmin' : R_min' ≤ R (k.val + 1) := by
        dsimp only [R]; exact le_mul_of_one_le_left hRmin'_pos.le
          (one_le_pow₀ (by linarith only [hΓ8]))
      have hratio_eq : R (k.val - ℓ.val) = Γ ^ (ℓ.val + 1) * R (k.val + 1) := by
        dsimp only [R]
        rw [← mul_assoc, ← pow_add,
          show ℓ.val + 1 + (M - (k.val + 1)) = M - (k.val - ℓ.val) by omega]
      have h8R : 8 * R (k.val + 1) ≤ R (k.val - ℓ.val) := by
        rw [hratio_eq]
        have hΓ1 : 8 ≤ Γ ^ (ℓ.val + 1) :=
          hΓ8.trans (le_self_pow₀ (by linarith only [hΓ8]) (Nat.succ_ne_zero _))
        exact mul_le_mul_of_nonneg_right hΓ1 (by dsimp only [R]; positivity)
      obtain ⟨Bad_s, hBs_prob, hBs_good⟩ := hSt_thm N J (t k.val) (J - t k.val) hN_st'
        (by have := ht_le_J k.val; omega) hh0 hh1 hδ0 hδκ
        ((le_max_right _ _).trans hRk1.1) h8R
        (hRkℓ.2.trans (hN100_le_top.trans
          (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) hN_pos.le)))
        (hRk1.2.trans (hN100_le_top.trans
          (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) hN_pos.le)))
        hRmin1 (hRmin_le_Rmin'.trans (Real.rpow_le_rpow hRmin'_pos.le hRk1_ge_Rmin' (by norm_num)))
        hNδ (hLk_h_bounds k.val hk).1 (hLk_h_bounds k.val hk).2 hr hRG hsmall
        (herr_single_st.trans herr_div_le1) x₀ i hi1 hi2
      refine ⟨Bad_s, ?_, ?_⟩
      · have hmin_ge : (N : ℝ) ^ ((3 : ℝ) / 2000) ≤
            min (R (k.val + 1) ^ 3 / R (k.val - ℓ.val))
              (min (R (k.val + 1) ^ 4 / R (k.val - ℓ.val) ^ 2)
                (R (k.val + 1) ^ ((1 : ℝ) / 5))) := by
          have h1 : (N : ℝ) ^ ((3 : ℝ) / 2000) ≤ R (k.val + 1) ^ 3 / R (k.val - ℓ.val) := by
            calc (N : ℝ) ^ ((3 : ℝ) / 2000) ≤ (N : ℝ) ^ ((5 : ℝ) / 400) :=
                  Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
              _ = R_min' ^ 3 / (N : ℝ) ^ ((1 : ℝ) / 100) := by
                  dsimp only [R_min']
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_sub hN_pos]
                  norm_num
              _ ≤ R (k.val + 1) ^ 3 / R (k.val - ℓ.val) :=
                  div_le_div₀ (by positivity)
                    (pow_le_pow_left₀ hRmin'_pos.le hRk1_ge_Rmin' 3)
                    (by dsimp only [R]; positivity) hRkℓ.2
          have h2 : (N : ℝ) ^ ((3 : ℝ) / 2000) ≤ R (k.val + 1) ^ 4 / R (k.val - ℓ.val) ^ 2 := by
            calc (N : ℝ) ^ ((3 : ℝ) / 2000) ≤ (N : ℝ) ^ ((4 : ℝ) / 400) :=
                  Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
              _ = R_min' ^ 4 / ((N : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 := by
                  dsimp only [R_min']
                  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
                    ← Real.rpow_mul hN_pos.le, ← Real.rpow_sub hN_pos]
                  norm_num
              _ ≤ R (k.val + 1) ^ 4 / R (k.val - ℓ.val) ^ 2 :=
                  div_le_div₀ (by positivity)
                    (pow_le_pow_left₀ hRmin'_pos.le hRk1_ge_Rmin' 4)
                    (by dsimp only [R]; positivity)
                    (pow_le_pow_left₀ (by dsimp only [R]; positivity) hRkℓ.2 2)
          have h3 : (N : ℝ) ^ ((3 : ℝ) / 2000) ≤ R (k.val + 1) ^ ((1 : ℝ) / 5) := by
            calc (N : ℝ) ^ ((3 : ℝ) / 2000) = R_min' ^ ((1 : ℝ) / 5) := by
                  dsimp only [R_min']; rw [← Real.rpow_mul hN_pos.le]; norm_num
              _ ≤ R (k.val + 1) ^ ((1 : ℝ) / 5) :=
                  Real.rpow_le_rpow hRmin'_pos.le hRk1_ge_Rmin' (by norm_num)
          exact le_min h1 (le_min h2 h3)
        have hexp : Real.exp (-c_st * min (R (k.val + 1) ^ 3 / R (k.val - ℓ.val))
            (min (R (k.val + 1) ^ 4 / R (k.val - ℓ.val) ^ 2)
              (R (k.val + 1) ^ ((1 : ℝ) / 5)))) ≤
            Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) := by
          refine Real.exp_le_exp.mpr ?_
          have hc : c_exp ≤ c_st := min_le_right _ _
          nlinarith only [hmin_ge, hc, hcexp_pos, Real.rpow_nonneg hN_pos.le ((3 : ℝ) / 2000)]
        linarith only [hBs_prob, hexp, herr_single_st]
      · intro g hg hgood _ j hj1 hj2 x hx
        have hsub := dysonGoodTraj_subinterval (Nat.zero_add J).le (k₀ := t k.val)
          (L := J - t k.val) (by have := ht_le_J k.val; omega) hgood
        have htk_le_j : t k.val ≤ j := (ht_mono k.val hk).trans hj1
        have hn1 : (J - t k.val) / 2 ≤ j - t k.val :=
          (hhalf_step k.val hk).trans (Nat.sub_le_sub_right hj1 _)
        have hn2 : j - t k.val ≤ J - t k.val := Nat.sub_le_sub_right hj2 _
        have hadd : t k.val + (j - t k.val) = j := by omega
        have hbd := hBs_good g hg hsub (j - t k.val) hn1 hn2 x hx
        rw [hadd] at hbd
        refine hbd.trans ?_
        rw [hratio_eq, show C_t * (R (k.val + 1) / (Γ ^ (ℓ.val + 1) * R (k.val + 1))) =
          C_t / Γ ^ (ℓ.val + 1) by
          have hRpos : 0 < R (k.val + 1) := by dsimp only [R]; positivity
          field_simp [hRpos.ne', hΓ_pos.ne']]
        exact div_le_div_of_nonneg_left hCt_pos.le (by positivity)
          (pow_le_pow_left₀ (by linarith only [hΓ8]) (by linarith only [hΓ8]) _)
    · exact ⟨∅, by simp only [measureReal_empty]; positivity, fun _ _ _ h ↦ absurd h hℓk⟩
  choose Bad_p hBp_prob hBp_good using hPos_ex
  choose Bad_s hBs_prob hBs_good using hSt_ex
  let Bad : Set (Fin J → Fin N × Fin N → ℝ) :=
    (⋃ k : Fin M, Bad_p k) ∪ (⋃ p : Fin M × Fin M, Bad_s p)
  refine ⟨Bad, ?_, ?_⟩
  · have hup : (dysonChainMeasure N J).real (⋃ k : Fin M, Bad_p k) ≤
        (M : ℝ) * (5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) +
          err_h / (2 * (N : ℝ) ^ 2)) := by
      calc (dysonChainMeasure N J).real (⋃ k : Fin M, Bad_p k)
          ≤ ∑ k : Fin M, (dysonChainMeasure N J).real (Bad_p k) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _k : Fin M, (5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) +
              err_h / (2 * (N : ℝ) ^ 2)) := Finset.sum_le_sum fun k _ ↦ hBp_prob k
        _ = (M : ℝ) * _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hus : (dysonChainMeasure N J).real (⋃ p : Fin M × Fin M, Bad_s p) ≤
        ((M : ℝ) ^ 2) * (5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) +
          err_h / (2 * (N : ℝ) ^ 2)) := by
      calc (dysonChainMeasure N J).real (⋃ p : Fin M × Fin M, Bad_s p)
          ≤ ∑ p : Fin M × Fin M, (dysonChainMeasure N J).real (Bad_s p) :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _p : Fin M × Fin M, (5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) +
              err_h / (2 * (N : ℝ) ^ 2)) := Finset.sum_le_sum fun p _ ↦ hBs_prob p
        _ = ((M : ℝ) ^ 2) * _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast; ring
    have hMsum : (M : ℝ) + (M : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by
      have h1 : (M : ℝ) ≤ (N : ℝ) ^ 2 := hM_le_N.trans (le_self_pow₀ hN_ge1 (by norm_num))
      have h2 : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_N 2
      linarith only [h1, h2]
    have hterm_nn : 0 ≤ 5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) +
        err_h / (2 * (N : ℝ) ^ 2) := by
      have : 0 ≤ err_h := by dsimp only [err_h]; positivity
      positivity
    calc (dysonChainMeasure N J).real Bad
        ≤ (dysonChainMeasure N J).real (⋃ k : Fin M, Bad_p k) +
          (dysonChainMeasure N J).real (⋃ p : Fin M × Fin M, Bad_s p) := measureReal_union_le _ _
      _ ≤ ((M : ℝ) + (M : ℝ) ^ 2) * (5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) +
            err_h / (2 * (N : ℝ) ^ 2)) := by linarith only [hup, hus]
      _ ≤ (2 * (N : ℝ) ^ 2) * (5 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) +
            err_h / (2 * (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hMsum hterm_nn
      _ = 10 * (N : ℝ) ^ 2 * Real.exp (-c_exp * (N : ℝ) ^ ((3 : ℝ) / 2000)) + err_h := by
          field_simp [hN_pos.ne']; ring
  · intro g hg hgood x hx y hy
    have hpos_g : ∀ k < M, ∀ j, t (k + 1) ≤ j → j ≤ J → ∀ a ∈ idxBall i (R (k + 1)),
        δ₀ ≤ (dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h (t k) j *ᵥ
          fun b ↦ if b ∈ oscHalfSet i R t (uSol g) U_max δ₀ k then 1 else 0) a := fun k hk ↦
      hBp_good ⟨k, hk⟩ g (fun h ↦ hg (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩))) hgood
    have hshell_g : ∀ k < M, ∀ ℓ ≤ k, ∀ j, t (k + 1) ≤ j → j ≤ J → ∀ a ∈ idxBall i (R (k + 1)),
        ∑ b ∈ Finset.univ \ idxBall i (R (k - ℓ)),
          dysonProp (fun j ↦ dysonRate (dysonChain δ (extendNoise g) x₀ j)) h (t k) j a b ≤
          C_t / (Γ / 2) ^ (ℓ + 1) := fun k hk ℓ hℓk ↦
      hBs_good (⟨k, hk⟩, ⟨ℓ, lt_of_le_of_lt hℓk hk⟩) g
        (fun h ↦ hg (Or.inr (Set.mem_iUnion.mpr ⟨(⟨k, hk⟩, ⟨ℓ, lt_of_le_of_lt hℓk hk⟩), h⟩)))
        hgood hℓk
    have hdec := parabolic_oscillation_decay hh0.le (fun _ _ _ ↦ dysonRate_nonneg _ _ _)
      hRmin'_pos.le hδ₀_pos hδ₀_le1 hCt_pos.le (le_refl Γ) hU ht_mono htM hu₀ hpos_g hshell_g
      x hx y hy
    have hθM : 2 * U_max * θ ^ M ≤ 4 * U_max * (N : ℝ) ^ (-c_osc) := by
      have hM_gt : ((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ - 1 ≤ (M : ℝ) :=
        (Nat.sub_one_lt_floor _).le
      have hpow : θ ^ M ≤ θ⁻¹ * (N : ℝ) ^ (-c_osc) := by
        have h1 : (M : ℝ) * Real.log θ ≤
            (((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ - 1) * Real.log θ :=
          mul_le_mul_of_nonpos_right hM_gt (Real.log_nonpos hθ_pos.le hθ_lt1.le)
        calc θ ^ M = Real.exp ((M : ℝ) * Real.log θ) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ_pos, mul_comm]
          _ ≤ Real.exp ((((1 : ℝ) / 400) * Real.log (N : ℝ) / Real.log Γ - 1) * Real.log θ) :=
              Real.exp_le_exp.mpr h1
          _ = Real.exp (-Real.log θ) * Real.exp (-c_osc * Real.log (N : ℝ)) := by
              rw [← Real.exp_add]; congr 1; dsimp only [c_osc]; field_simp [hlogΓ_pos.ne']; ring
          _ = θ⁻¹ * (N : ℝ) ^ (-c_osc) := by
              rw [Real.exp_neg, Real.exp_log hθ_pos, Real.rpow_def_of_pos hN_pos,
                mul_comm (Real.log (N : ℝ))]
      have h2θ : 2 * θ⁻¹ ≤ 4 := by
        rw [show 2 * θ⁻¹ = 2 / θ by rw [div_eq_mul_inv], div_le_iff₀ hθ_pos]
        linarith only [hθ_ge]
      calc 2 * U_max * θ ^ M ≤ 2 * U_max * (θ⁻¹ * (N : ℝ) ^ (-c_osc)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * θ⁻¹) * (U_max * (N : ℝ) ^ (-c_osc)) := by ring
        _ ≤ 4 * (U_max * (N : ℝ) ^ (-c_osc)) := mul_le_mul_of_nonneg_right h2θ (by positivity)
        _ = 4 * U_max * (N : ℝ) ^ (-c_osc) := by ring
    exact hdec.trans hθM

end DysonOscillation

end ProbabilityTheory
