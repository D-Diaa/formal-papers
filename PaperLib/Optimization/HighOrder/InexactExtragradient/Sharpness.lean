/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.HighOrder.InexactExtragradient.Convergence

/-!
# Positive Witnesses and Reversed-Oracle Sharpness Counterexamples for AINE

Non-vacuity witnesses for `Optimization.aine_subopt_le` on the scalar quadratic
`F x = x ^ 2 / 2` with the CRN oracle (`Optimization.aine_positive_witness_real`), together with
sharpness counterexamples (`Optimization.exists_reversed_oracle_subopt_gt`,
`Optimization.not_aine_subopt_le_of_reversed_oracle_bound`) proving that reversing the oracle
upper bound `lam ≤ c * (β + L * ‖y - z‖)` to `lam ≥ c * (β + L * ‖y - z‖)` breaks the
$O(\beta D_0 / t^2 + L D_0^{3/2} / t^{7/2})$ convergence guarantee.

## Main declarations

* Positive AINE witness on `ℝ`: `Optimization.aine_positive_witness_real`.
* Reversed-oracle sharpness counterexamples on `ℝ`:
  `Optimization.exists_reversed_oracle_subopt_gt`,
  `Optimization.not_aine_subopt_le_of_reversed_oracle_bound`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace

namespace Optimization

section AineWitnesses

/-- **Positive AINE witness on `ℝ`**: running AINE on `F x = x ^ 2 / 2` from `x₀ = 1` with
`D₀ = 1 / 2`, `β = 1 / 2`, `L = 0`, `c = 2`, and the CRN oracle `z ↦ (z / 2, 1)` satisfies all
hypotheses of `aine_subopt_le` and attains the `O(1 / t ^ 2)` bound around `xStar = 0`. -/
theorem aine_positive_witness_real {t : ℕ} (ht : 1 ≤ t) :
    let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let oracle : ℝ → ℝ × ℝ := fun z ↦ (z / 2, 1)
    F (aineRun F oracle (1 / 2) (1 / 2) 0 2 1 t).x - F 0 ≤
      aineRateConst 2 * ((1 / 2 : ℝ) * (1 / 2) / (t : ℝ) ^ 2 +
        0 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) := by
  dsimp only
  have hFeq : (fun x : ℝ ↦ x ^ 2 / 2) = (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) := by
    ext x; simp [Real.norm_eq_abs, sq_abs]
  have hLip : PaperLib.Optimization.HasLipschitzHessian 0 (fun x : ℝ ↦ x ^ 2 / 2) := by
    rw [hFeq]; exact PaperLib.Optimization.hasLipschitzHessian_half_norm_sq
  have hF : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsub : 0 ≤ a * b * (x - y) ^ 2 / 2 := by
      have : 0 ≤ a * b := mul_nonneg ha hb
      positivity
    have hid : a * (x ^ 2 / 2) + b * (y ^ 2 / 2) - (a * x + b * y) ^ 2 / 2 =
        a * b * (x - y) ^ 2 / 2 := by
      rw [show a = 1 - b by linarith]
      ring
    linarith
  have hmin : PaperLib.Optimization.IsGlobalMinimizer (fun x : ℝ ↦ x ^ 2 / 2) 0 := fun x ↦ by
    norm_num
    positivity
  have horacle : ∀ z : ℝ, IsInexactMSOracle (fun x : ℝ ↦ x ^ 2 / 2) (1 / 2) 0 2 z (z / 2) 1 :=
    fun z ↦ by
      have hw := crn_positive_witness_real z
      rw [hw.2.2.2.1] at hw
      exact hw.2.2.2.2
  exact aine_subopt_le hF hLip.differentiable hmin (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) horacle ht

/-- **Per-horizon reversed-oracle sharpness witness**: on `ℝ` with `F x = x ^ 2 / 2`, `x₀ = 1`,
`D₀ = 1 / 2`, `β = 1`, `L = 1`, `c = 1`, if the upper bound `lam ≤ c * (β + L * ‖y - z‖)` is
reversed to `c * (β + L * ‖y - z‖) ≤ lam`, then for every horizon `t ≥ 1` and every `δ < 1 / 2`,
some reversed-bound oracle keeps `F (aineRun ... t).x - F 0 > δ`. -/
theorem exists_reversed_oracle_subopt_gt {t : ℕ} (ht : 1 ≤ t) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ (oracle : ℝ → ℝ × ℝ),
      (∀ z : ℝ, let (y, lam) := oracle z
        ‖gradient (fun x : ℝ ↦ x ^ 2 / 2) y + lam • (y - z)‖ ≤ (lam / 2) * ‖y - z‖ ∧
          (1 : ℝ) * (1 + 1 * ‖y - z‖) ≤ lam) ∧
      δ < (fun x : ℝ ↦ x ^ 2 / 2)
        (aineRun (fun x : ℝ ↦ x ^ 2 / 2) oracle (1 / 2) 1 1 1 1 t).x -
        (fun x : ℝ ↦ x ^ 2 / 2) 0 := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hFeq : F = (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) := by
    ext x; simp [F, Real.norm_eq_abs, sq_abs]
  have hgrad : ∀ x : ℝ, gradient F x = x := fun x ↦ by
    rw [hFeq]; exact PaperLib.Optimization.gradient_half_norm_sq x
  let η : ℝ := min (1 / 4) ((1 / 2 - δ) / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_lt : η < 1 / 2 - δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let M : ℝ := max 4 ((3 * (t : ℝ) / η) ^ 2)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hM_ge4 : 4 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) hM_ge4
  have hM_ge1 : 1 ≤ M := by linarith
  have hsqrtM : 3 * (t : ℝ) / η ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * (t : ℝ) / η)]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have ha_step_lt : (5 / 2 : ℝ) / Real.sqrt M < η / (t : ℝ) := by
    have h1 : 3 * (t : ℝ) / η ≤ Real.sqrt M := hsqrtM
    have h2 : (1 / Real.sqrt M) ≤ η / (3 * (t : ℝ)) := by
      rw [one_div, inv_le_iff_one_le_mul₀ hsqrtM_pos]
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ η / (3 * (t : ℝ)))
      have heq : 3 * (t : ℝ) / η * (η / (3 * (t : ℝ))) = 1 := by
        field_simp [ht_pos.ne', hη_pos.ne']
      linarith
    calc (5 / 2 : ℝ) / Real.sqrt M = (5 / 2 : ℝ) * (1 / Real.sqrt M) := by ring
      _ ≤ (5 / 2 : ℝ) * (η / (3 * (t : ℝ))) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (5 / 6 : ℝ) * (η / (t : ℝ)) := by ring
      _ < η / (t : ℝ) := by nlinarith [show 0 < η / (t : ℝ) by positivity]
  have hinvM_lt : 1 / M < η / (t : ℝ) := by
    have h1 : 1 ≤ Real.sqrt M := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_ge1
    have h2 : 1 / M ≤ 1 / Real.sqrt M := by
      rw [one_div, one_div]
      exact inv_anti₀ hsqrtM_pos (by nlinarith [Real.sq_sqrt hM_pos.le])
    linarith [ha_step_lt, show (1 : ℝ) / Real.sqrt M ≤ (5 / 2 : ℝ) / Real.sqrt M by
      exact div_le_div_of_nonneg_right (by norm_num) hsqrtM_pos.le]
  let lamFun : ℝ → ℝ := fun z ↦ max M (1 + |z|)
  let oracle : ℝ → ℝ × ℝ := fun z ↦ ((lamFun z / (1 + lamFun z)) * z, lamFun z)
  refine ⟨oracle, fun z ↦ ?_, ?_⟩
  · have hlam_pos : 0 < lamFun z := lt_of_lt_of_le hM_pos (le_max_left _ _)
    have h1lam_pos : 0 < 1 + lamFun z := by positivity
    have hres : gradient F ((lamFun z / (1 + lamFun z)) * z) +
        lamFun z • ((lamFun z / (1 + lamFun z)) * z - z) = 0 := by
      rw [hgrad, smul_eq_mul]
      field_simp [h1lam_pos.ne']
      ring
    refine ⟨?_, ?_⟩
    · rw [hres, norm_zero]
      exact mul_nonneg (by linarith) (norm_nonneg _)
    · have hnorm_diff : ‖(lamFun z / (1 + lamFun z)) * z - z‖ ≤ |z| := by
        have hid : (lamFun z / (1 + lamFun z)) * z - z = -(1 / (1 + lamFun z)) * z := by
          field_simp [h1lam_pos.ne']; ring
        rw [hid, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (div_pos one_pos h1lam_pos)]
        have hle1 : 1 / (1 + lamFun z) ≤ 1 := div_le_one_of_le₀ (by linarith) h1lam_pos.le
        exact mul_le_of_le_one_left (abs_nonneg z) hle1
      have hle_lam : 1 + |z| ≤ lamFun z := le_max_right _ _
      linarith
  · have hlam_of_mem : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → lamFun z = M := fun z hz0 hz1 ↦ by
      dsimp [lamFun]
      rw [max_eq_left]
      rw [abs_of_nonneg hz0]
      linarith
    have hinv : ∀ j : ℕ, j ≤ t →
        1 - (j : ℝ) * η / (t : ℝ) ≤ (aineRun F oracle (1 / 2) 1 1 1 1 j).x ∧
        (aineRun F oracle (1 / 2) 1 1 1 1 j).x ≤ 1 ∧
        1 - (j : ℝ) * η / (t : ℝ) ≤ (aineRun F oracle (1 / 2) 1 1 1 1 j).v ∧
        (aineRun F oracle (1 / 2) 1 1 1 1 j).v ≤ 1 ∧
        0 ≤ (aineRun F oracle (1 / 2) 1 1 1 1 j).A ∧
        (aineRun F oracle (1 / 2) 1 1 1 1 j).A ≤ (j : ℝ) * η / (t : ℝ) ∧
        (1 ≤ j → 1 / M ≤ (aineRun F oracle (1 / 2) 1 1 1 1 j).A) ∧
        (2 ≤ j → 1 / M ≤ (aineRun F oracle (1 / 2) 1 1 1 1 j).AAnchor) ∧
        (1 ≤ j → 0 < (aineRun F oracle (1 / 2) 1 1 1 1 j).lamAnchor) ∧
        (2 ≤ j → (aineRun F oracle (1 / 2) 1 1 1 1 j).lamAnchor ≤ 3 * M) := by
      intro j hj
      induction j with
      | zero =>
        simp only [aineRun_zero, aineInit_x, aineInit_v, aineInit_A, Nat.cast_zero, zero_mul,
          zero_div, sub_zero]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
      | succ k ih =>
        rcases ih (Nat.le_of_succ_le hj) with
          ⟨hxk_lb, hxk_ub, hvk_lb, hvk_ub, hAk_nn, hAk_ub, hAk_geM, hAAnc_geM,
            hlamAnc_pos, hlamAnc_ub⟩
        have hkt_le : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hj)
        have hηk_le : (k : ℝ) * η / (t : ℝ) ≤ η := by
          rw [div_le_iff₀ ht_pos]
          exact (mul_le_mul_of_nonneg_right hkt_le hη_pos.le).trans_eq (mul_comm _ _)
        rcases eq_or_ne k 0 with rfl | hk0
        · have hlam0 : (oracle 1).2 = M := hlam_of_mem 1 zero_le_one le_rfl
          have hlam0_pos : 0 < (oracle 1).2 := by rw [hlam0]; exact hM_pos
          have h1_A := aineRun_one_A (F := F) (oracle := oracle) (D₀ := 1 / 2) (β := 1)
            (L := 1) (c := 1) (x₀ := 1) hlam0_pos
          have h1_eq := aineRun_one_eq (F := F) (oracle := oracle) (D₀ := 1 / 2) (β := 1)
            (L := 1) (c := 1) (x₀ := 1) hlam0_pos
          have hy0 : (oracle 1).1 = M / (1 + M) := by
            dsimp [oracle]
            rw [hlam_of_mem 1 zero_le_one le_rfl]
            ring
          have hM1 : 1 - 1 / M ≤ M / (1 + M) := by
            rw [le_div_iff₀ (by positivity)]
            have : (1 - 1 / M) * (1 + M) = M - 1 / M := by field_simp [hM_pos.ne']; ring
            linarith [show 0 < 1 / M by positivity]
          have hM1_ub : M / (1 + M) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          have h1η : ((1 : ℕ) : ℝ) * η / (t : ℝ) = η / (t : ℝ) := by norm_num
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h ↦ by omega, fun _ ↦ ?_, fun h ↦ by omega⟩
          · rw [h1_eq.1, hy0, h1η]; linarith [hM1, hinvM_lt]
          · rw [h1_eq.1, hy0]; exact hM1_ub
          · rw [h1_eq.2.1, hlam0, hy0, hgrad, smul_eq_mul]
            have heq : 1 - 1 / M * (M / (1 + M)) = M / (1 + M) := by
              field_simp [hM_pos.ne', (by positivity : 1 + M ≠ 0)]; ring
            rw [heq, h1η]; linarith [hM1, hinvM_lt]
          · rw [h1_eq.2.1, hlam0, hy0, hgrad, smul_eq_mul]
            have : 0 ≤ 1 / M * (M / (1 + M)) := by positivity
            linarith
          · rw [h1_A, hlam0]; positivity
          · rw [h1_A, hlam0, h1η]; linarith [hinvM_lt]
          · intro _; rw [h1_A, hlam0]
          · rw [h1_eq.2.2.2, hlam0]; exact hM_pos
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hstep_k : (aineRun F oracle (1 / 2) 1 1 1 1 k).step = k :=
            aineRun_step_eq F oracle (1 / 2) 1 1 1 1 k
          have hf := aineNextStep_fields_of_ne_zero (F := F) (oracle := oracle) (D₀ := 1 / 2)
            (β := 1) (L := 1) (c := 1) (s := aineRun F oracle (1 / 2) 1 1 1 1 k)
            (by rw [hstep_k]; omega)
          set sk := aineRun F oracle (1 / 2) 1 1 1 1 k
          set lam' := aineGuess (1 / 2) 1 1 1 sk
          have hguess_le_3M : ∀ {A : ℝ}, 1 / M ≤ A →
              2 * 1 * 1 + 1 * ((1 / 2 : ℝ) * 1 ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) ≤
                3 * M := by
            intro A hA
            have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA
            have hbase_le : (1 / 2 : ℝ) * 1 ^ 2 / A ^ ((3 : ℝ) / 2) ≤ M ^ ((3 : ℝ) / 2) := by
              have hA32 : (1 / M) ^ ((3 : ℝ) / 2) ≤ A ^ ((3 : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hA (by norm_num)
              have hinv32 : (1 / M) ^ ((3 : ℝ) / 2) = (M ^ ((3 : ℝ) / 2))⁻¹ := by
                rw [one_div, Real.inv_rpow hM_pos.le]
              rw [hinv32] at hA32
              calc (1 / 2 : ℝ) * 1 ^ 2 / A ^ ((3 : ℝ) / 2)
                  ≤ 1 / A ^ ((3 : ℝ) / 2) := by gcongr; norm_num
                _ ≤ 1 / (M ^ ((3 : ℝ) / 2))⁻¹ :=
                    div_le_div_of_nonneg_left zero_le_one (by positivity) hA32
                _ = M ^ ((3 : ℝ) / 2) := by rw [one_div, inv_inv]
            have hrpow_le : ((1 / 2 : ℝ) * 1 ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) ≤ M := by
              calc ((1 / 2 : ℝ) * 1 ^ 2 / A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7)
                  ≤ (M ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) :=
                    Real.rpow_le_rpow (by positivity) hbase_le (by norm_num)
                _ = M ^ ((3 : ℝ) / 7) := by
                    rw [← Real.rpow_mul hM_pos.le]; norm_num
                _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)
                _ = M := Real.rpow_one M
            linarith
          have hlam'_bounds : 0 < lam' ∧ lam' ≤ 3 * M := by
            dsimp only [lam']
            rw [aineGuess_def]
            split_ifs with htr
            · refine ⟨?_, hguess_le_3M (hAk_geM hk1)⟩
              have : 0 ≤ ((1 / 2 : ℝ) * 1 ^ 2 / sk.A ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 7) :=
                Real.rpow_nonneg (by positivity) _
              linarith
            · have h2k : 2 ≤ k := by
                by_contra hlt2
                have : k = 1 := by omega
                exact htr (Or.inl (by rw [hstep_k, this]))
              exact ⟨hlamAnc_pos hk1, hlamAnc_ub h2k⟩
          have hlam'_pos : 0 < lam' := hlam'_bounds.1
          have hlam'_ub : lam' ≤ 3 * M := hlam'_bounds.2
          set a' := aineStepSizePrime lam' sk.A
          set A' := aineAPrime lam' sk.A
          set z := aineQuery sk lam'
          have ha'_pos : 0 < a' := aineStepSizePrime_pos hlam'_pos hAk_nn
          have hA'_pos : 0 < A' := aineAPrime_pos hlam'_pos hAk_nn
          have hz_bounds : 1 - (k : ℝ) * η / (t : ℝ) ≤ z ∧ z ≤ 1 := by
            have hw1 : 0 ≤ sk.A / A' := div_nonneg hAk_nn hA'_pos.le
            have hw2 : 0 ≤ a' / A' := div_nonneg ha'_pos.le hA'_pos.le
            have hwsum : sk.A / A' + a' / A' = 1 := by
              rw [← add_div]; exact div_self (by dsimp [A', aineAPrime_def]; linarith)
            have hz_eq : z = (sk.A / A') * sk.x + (a' / A') * sk.v := by
              dsimp [z, A', a']; rw [aineQuery_def]; rfl
            rw [hz_eq]
            have hlb : 1 - (k : ℝ) * η / (t : ℝ) ≤ (sk.A / A') * sk.x + (a' / A') * sk.v := by
              calc 1 - (k : ℝ) * η / (t : ℝ)
                  = (sk.A / A' + a' / A') * (1 - (k : ℝ) * η / (t : ℝ)) := by
                    rw [hwsum, one_mul]
                _ = (sk.A / A') * (1 - (k : ℝ) * η / (t : ℝ)) +
                      (a' / A') * (1 - (k : ℝ) * η / (t : ℝ)) := by ring
                _ ≤ (sk.A / A') * sk.x + (a' / A') * sk.v := by gcongr
            have hub : (sk.A / A') * sk.x + (a' / A') * sk.v ≤ 1 := by
              calc (sk.A / A') * sk.x + (a' / A') * sk.v
                  ≤ (sk.A / A') * 1 + (a' / A') * 1 := by gcongr
                _ = 1 := by rw [← add_mul, hwsum, one_mul]
            exact ⟨hlb, hub⟩
          have hz_nn : 0 ≤ z := by linarith
          have hlam_z : (oracle z).2 = M := hlam_of_mem z hz_nn hz_bounds.2
          have hy_z : (oracle z).1 = (M / (1 + M)) * z := by
            dsimp [oracle]
            rw [hlam_of_mem z hz_nn hz_bounds.2]
          have hy_bounds : 1 - ((k + 1 : ℕ) : ℝ) * η / (t : ℝ) ≤ (oracle z).1 ∧
              (oracle z).1 ≤ 1 := by
            rw [hy_z]
            have hM1 : M / (1 + M) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            have h1_sub : (M / (1 + M)) * z = z - z / (1 + M) := by
              field_simp [(by positivity : 1 + M ≠ 0)]; ring
            have hz_div : z / (1 + M) ≤ 1 / M := by
              calc z / (1 + M) ≤ 1 / (1 + M) :=
                    div_le_div_of_nonneg_right hz_bounds.2 (by positivity)
                _ ≤ 1 / M := div_le_div_of_nonneg_left zero_le_one hM_pos (by linarith)
            have hadd_step : (k : ℝ) * η / (t : ℝ) + η / (t : ℝ) =
                ((k + 1 : ℕ) : ℝ) * η / (t : ℝ) := by
              push_cast; ring
            refine ⟨?_, ?_⟩
            · rw [h1_sub]; linarith [hz_bounds.1, hz_div, hinvM_lt, hadd_step]
            · calc (M / (1 + M)) * z ≤ 1 * z := mul_le_mul_of_nonneg_right hM1 hz_nn
                _ ≤ 1 := by linarith [hz_bounds.2]
          set θ := min 1 (lam' / (oracle z).2)
          set a := θ * a'
          have hθ_nn : 0 ≤ θ := le_min zero_le_one
            (div_nonneg hlam'_pos.le (by rw [hlam_z]; exact hM_pos.le))
          have hθ_le1 : θ ≤ 1 := min_le_left _ _
          have ha_nn : 0 ≤ a := mul_nonneg hθ_nn ha'_pos.le
          have hAk_le1 : sk.A ≤ 1 := hAk_ub.trans (hηk_le.trans (by linarith))
          have ha_ub : a < η / (t : ℝ) := by
            have hθ_le : θ ≤ lam' / M := by rw [← hlam_z]; exact min_le_right _ _
            have h1 : lam' * a' ≤ (1 + Real.sqrt (1 + 4 * lam' * sk.A)) / 2 := by
              dsimp [a']; rw [aineStepSizePrime_def]
              field_simp [hlam'_pos.ne']; ring_nf; rfl
            have h4 : 1 + 4 * lam' * sk.A ≤ 16 * M := by
              have hmul : lam' * sk.A ≤ (3 * M) * 1 :=
                mul_le_mul hlam'_ub hAk_le1 hAk_nn (by positivity)
              linarith
            have hsq4 : Real.sqrt (1 + 4 * lam' * sk.A) ≤ 4 * Real.sqrt M := by
              have : 16 * M = (4 * Real.sqrt M) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt hM_pos.le]; norm_num
              calc Real.sqrt (1 + 4 * lam' * sk.A) ≤ Real.sqrt (16 * M) := Real.sqrt_le_sqrt h4
                _ = 4 * Real.sqrt M := by rw [this, Real.sqrt_sq (by positivity)]
            have h1_sqrtM : 1 ≤ Real.sqrt M := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_ge1
            have ha_le_52 : a ≤ (5 / 2 : ℝ) / Real.sqrt M := by
              calc a = θ * a' := rfl
                _ ≤ (lam' / M) * a' := mul_le_mul_of_nonneg_right hθ_le ha'_pos.le
                _ = (lam' * a') / M := by ring
                _ ≤ ((1 + Real.sqrt (1 + 4 * lam' * sk.A)) / 2) / M :=
                    div_le_div_of_nonneg_right h1 hM_pos.le
                _ ≤ ((1 + 4 * Real.sqrt M) / 2) / M := by gcongr
                _ ≤ ((5 * Real.sqrt M) / 2) / M := by gcongr; linarith
                _ = (5 / 2 : ℝ) / Real.sqrt M := by
                    have : M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM_pos.le).symm
                    conv_lhs => rhs; rw [this]
                    field_simp [hsqrtM_pos.ne']
            exact lt_of_le_of_lt ha_le_52 ha_step_lt
          have hAx_step : (aineRun F oracle (1 / 2) 1 1 1 1 (k + 1)).A = sk.A + a ∧
              (aineRun F oracle (1 / 2) 1 1 1 1 (k + 1)).x =
                ((1 - θ) * sk.A / (sk.A + a)) • sk.x +
                  (θ * A' / (sk.A + a)) • (oracle z).1 ∧
              (aineRun F oracle (1 / 2) 1 1 1 1 (k + 1)).v = sk.v - a • gradient F (oracle z).1 ∧
              (aineRun F oracle (1 / 2) 1 1 1 1 (k + 1)).AAnchor =
                (if sk.step = 1 ∨ sk.A > 2 * sk.AAnchor then sk.A else sk.AAnchor) ∧
              (aineRun F oracle (1 / 2) 1 1 1 1 (k + 1)).lamAnchor =
                (if sk.step = 1 ∨ sk.A > 2 * sk.AAnchor then lam' else sk.lamAnchor) := by
            rw [aineRun_succ]; exact hf
          have hANext_pos : 0 < sk.A + a := lt_of_lt_of_le (by positivity : 0 < 1 / M)
            (by linarith [hAk_geM hk1])
          have hANext_eq : sk.A + a = (1 - θ) * sk.A + θ * A' := by
            dsimp [a, A', aineAPrime_def]; ring
          have hadd_step : (k : ℝ) * η / (t : ℝ) + η / (t : ℝ) =
              ((k + 1 : ℕ) : ℝ) * η / (t : ℝ) := by
            push_cast; ring
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hw1 : 0 ≤ (1 - θ) * sk.A / (sk.A + a) :=
              div_nonneg (mul_nonneg (sub_nonneg.mpr hθ_le1) hAk_nn) hANext_pos.le
            have hw2 : 0 ≤ θ * A' / (sk.A + a) :=
              div_nonneg (mul_nonneg hθ_nn hA'_pos.le) hANext_pos.le
            have hwsum : (1 - θ) * sk.A / (sk.A + a) + θ * A' / (sk.A + a) = 1 := by
              rw [← add_div, ← hANext_eq, div_self hANext_pos.ne']
            rw [hAx_step.2.1]; simp only [smul_eq_mul]
            have hηt_nn : 0 ≤ η / (t : ℝ) := div_nonneg hη_pos.le ht_pos.le
            have hxk_lb' : 1 - ((k + 1 : ℕ) : ℝ) * η / (t : ℝ) ≤ sk.x := by
              linarith [hxk_lb, hadd_step, hηt_nn]
            calc 1 - ((k + 1 : ℕ) : ℝ) * η / (t : ℝ)
                = ((1 - θ) * sk.A / (sk.A + a) + θ * A' / (sk.A + a)) *
                    (1 - ((k + 1 : ℕ) : ℝ) * η / (t : ℝ)) := by rw [hwsum, one_mul]
              _ = ((1 - θ) * sk.A / (sk.A + a)) * (1 - ((k + 1 : ℕ) : ℝ) * η / (t : ℝ)) +
                    (θ * A' / (sk.A + a)) * (1 - ((k + 1 : ℕ) : ℝ) * η / (t : ℝ)) := by ring
              _ ≤ ((1 - θ) * sk.A / (sk.A + a)) * sk.x +
                    (θ * A' / (sk.A + a)) * (oracle z).1 := by gcongr; exact hy_bounds.1
          · rw [hAx_step.2.1]; simp only [smul_eq_mul]
            have hw1 : 0 ≤ (1 - θ) * sk.A / (sk.A + a) :=
              div_nonneg (mul_nonneg (sub_nonneg.mpr hθ_le1) hAk_nn) hANext_pos.le
            have hw2 : 0 ≤ θ * A' / (sk.A + a) :=
              div_nonneg (mul_nonneg hθ_nn hA'_pos.le) hANext_pos.le
            have hwsum : (1 - θ) * sk.A / (sk.A + a) + θ * A' / (sk.A + a) = 1 := by
              rw [← add_div, ← hANext_eq, div_self hANext_pos.ne']
            calc ((1 - θ) * sk.A / (sk.A + a)) * sk.x + (θ * A' / (sk.A + a)) * (oracle z).1
                ≤ ((1 - θ) * sk.A / (sk.A + a)) * 1 + (θ * A' / (sk.A + a)) * 1 := by
                  gcongr; exact hy_bounds.2
              _ = 1 := by rw [← add_mul, hwsum, one_mul]
          · rw [hAx_step.2.2.1, hgrad, smul_eq_mul]
            have hmul : a * (oracle z).1 ≤ a := mul_le_of_le_one_right ha_nn hy_bounds.2
            linarith [hvk_lb, ha_ub, hadd_step]
          · rw [hAx_step.2.2.1, hgrad, smul_eq_mul]
            have hy_nn : 0 ≤ (oracle z).1 := by
              have hkt1_le : ((k + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hj
              have hk1t : ((k + 1 : ℕ) : ℝ) * η / (t : ℝ) ≤ η := by
                rw [div_le_iff₀ ht_pos]
                exact (mul_le_mul_of_nonneg_right hkt1_le hη_pos.le).trans_eq (mul_comm _ _)
              linarith [hy_bounds.1, hη_le]
            have hmul : 0 ≤ a * (oracle z).1 := mul_nonneg ha_nn hy_nn
            linarith [hvk_ub]
          · rw [hAx_step.1]; linarith
          · rw [hAx_step.1]; linarith [hAk_ub, ha_ub, hadd_step]
          · intro _; rw [hAx_step.1]; linarith [hAk_geM hk1]
          · intro _
            rw [hAx_step.2.2.2.1]
            split_ifs
            · exact hAk_geM hk1
            · have hk2 : 2 ≤ k := by
                by_contra hlt2
                have : k = 1 := by omega
                rename_i hnot
                exact hnot (Or.inl (by rw [hstep_k, this]))
              exact hAAnc_geM hk2
          · intro _
            rw [hAx_step.2.2.2.2]
            split_ifs
            · exact hlam'_pos
            · exact hlamAnc_pos hk1
          · intro _
            rw [hAx_step.2.2.2.2]
            split_ifs
            · exact hlam'_ub
            · have hk2 : 2 ≤ k := by
                by_contra hlt2
                have : k = 1 := by omega
                rename_i hnot
                exact hnot (Or.inl (by rw [hstep_k, this]))
              exact hlamAnc_ub hk2
    have hxt := (hinv t le_rfl).1
    have hxt_lb : 1 - η ≤ (aineRun F oracle (1 / 2) 1 1 1 1 t).x := by
      have heq : (t : ℝ) * η / (t : ℝ) = η := by field_simp [ht_pos.ne']
      linarith [hxt]
    have h1η_nn : 0 ≤ 1 - η := by linarith
    have hsq : (1 - η) ^ 2 ≤ (aineRun F oracle (1 / 2) 1 1 1 1 t).x ^ 2 :=
      (sq_le_sq₀ h1η_nn (by linarith)).mpr hxt_lb
    have hη_sq : δ < (1 - η) ^ 2 / 2 := by
      have hid : (1 - η) ^ 2 / 2 = 1 / 2 - η + η ^ 2 / 2 := by ring
      have hsq_nn : 0 ≤ η ^ 2 / 2 := by positivity
      linarith
    dsimp only [F]
    linarith [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]

/-- **Reversed-oracle sharpness counterexample**: on `ℝ` with `F x = x ^ 2 / 2`, `x₀ = 1`,
`D₀ = 1 / 2`, `β = 1`, `L = 1`, `c = 1`, reversing `lam ≤ c * (β + L * ‖y - z‖)` to
`lam ≥ c * (β + L * ‖y - z‖)` breaks `aine_subopt_le`: no constant `C > 0` bounds the
suboptimality by `C * (β * D₀ / t ^ 2 + L * D₀ ^ (3 / 2) / t ^ (7 / 2))` uniformly over all
`t ≥ 1` and all reversed-bound oracles. -/
theorem not_aine_subopt_le_of_reversed_oracle_bound :
    ∀ C : ℝ, 0 < C →
      ∃ (oracle : ℝ → ℝ × ℝ),
        (∀ z : ℝ, let (y, lam) := oracle z
          ‖gradient (fun x : ℝ ↦ x ^ 2 / 2) y + lam • (y - z)‖ ≤ (lam / 2) * ‖y - z‖ ∧
            (1 : ℝ) * (1 + 1 * ‖y - z‖) ≤ lam) ∧
        ∃ t : ℕ, 1 ≤ t ∧
          C * ((1 : ℝ) * (1 / 2) / (t : ℝ) ^ 2 +
              1 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) <
            (fun x : ℝ ↦ x ^ 2 / 2)
              (aineRun (fun x : ℝ ↦ x ^ 2 / 2) oracle (1 / 2) 1 1 1 1 t).x -
              (fun x : ℝ ↦ x ^ 2 / 2) 0 := by
  intro C hC
  obtain ⟨t, ht1, ht_bound⟩ : ∃ t : ℕ, 1 ≤ t ∧
      C * ((1 : ℝ) * (1 / 2) / (t : ℝ) ^ 2 +
        1 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) / (t : ℝ) ^ ((7 : ℝ) / 2)) < 1 / 4 := by
    refine ⟨max 2 ⌈5 * C⌉₊, (by decide : 1 ≤ 2).trans (le_max_left _ _), ?_⟩
    have ht_ge1 : (1 : ℝ) ≤ (max 2 ⌈5 * C⌉₊ : ℕ) := by
      exact_mod_cast (by decide : 1 ≤ 2).trans (le_max_left 2 ⌈5 * C⌉₊)
    have ht_ge5C : 5 * C ≤ ((max 2 ⌈5 * C⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil (5 * C)).trans (by exact_mod_cast le_max_right 2 ⌈5 * C⌉₊)
    set N : ℝ := ((max 2 ⌈5 * C⌉₊ : ℕ) : ℝ)
    have hN_pos : 0 < N := by linarith
    have hN72 : N ^ 2 ≤ N ^ ((7 : ℝ) / 2) := by
      rw [← Real.rpow_natCast N 2]
      exact Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
    have h12_le : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 1 / 2 := by
      conv_rhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have hterm2 : 1 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) / N ^ ((7 : ℝ) / 2) ≤ (1 / 2) / N ^ 2 := by
      calc 1 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) / N ^ ((7 : ℝ) / 2)
          ≤ (1 / 2) / N ^ ((7 : ℝ) / 2) := by gcongr; linarith
        _ ≤ (1 / 2) / N ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hN72
    have hsum : (1 : ℝ) * (1 / 2) / N ^ 2 +
        1 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) / N ^ ((7 : ℝ) / 2) ≤ 1 / N ^ 2 := by
      have hid : (1 : ℝ) * (1 / 2) / N ^ 2 + (1 / 2) / N ^ 2 = 1 / N ^ 2 := by ring
      linarith
    have hC_N : C / N ≤ 1 / 5 := by
      rw [div_le_iff₀ hN_pos]; linarith
    have hN2 : N ≤ N ^ 2 := by
      calc N = N * 1 := (mul_one N).symm
        _ ≤ N * N := mul_le_mul_of_nonneg_left ht_ge1 hN_pos.le
        _ = N ^ 2 := by ring
    have hdiv_N : 1 / N ^ 2 ≤ 1 / N := div_le_div_of_nonneg_left zero_le_one hN_pos hN2
    calc C * ((1 : ℝ) * (1 / 2) / N ^ 2 +
            1 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) / N ^ ((7 : ℝ) / 2))
        ≤ C * (1 / N ^ 2) := mul_le_mul_of_nonneg_left hsum hC.le
      _ ≤ C * (1 / N) := mul_le_mul_of_nonneg_left hdiv_N hC.le
      _ = C / N := by ring
      _ ≤ 1 / 5 := hC_N
      _ < 1 / 4 := by norm_num
  obtain ⟨oracle, horacle, hgt⟩ :=
    exists_reversed_oracle_subopt_gt ht1 (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  exact ⟨oracle, horacle, t, ht1, ht_bound.trans hgt⟩

end AineWitnesses

end Optimization
