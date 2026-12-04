/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomKeyGraph.SmallCuts

/-!
# Medium-Range Geometric Envelope and Cut Asymptotics in Random Key Graphs

This module establishes the uniform geometric upper bound and asymptotic vanishing of medium-range
(`R + 1 ≤ r ≤ keyCutCutoff n K_n P_n`) cut sums for strongly admissible random key graph scalings
with diverging deviation sequence and linear key-pool growth `P_n ≥ σ * n`:

1. **Medium-cut parameters**: `SimpleGraph.mediumCutConstC`, `SimpleGraph.mediumCutConstB`, and
   parameter existence `SimpleGraph.exists_mediumCut_param`.
2. **Uniform geometric key-union bound**: `SimpleGraph.medium_cut_keyUnion_le_pow` bounds
   `n.choose r * ℙ[|keyUnion (prefixVertFinset n r)| ≤ ⌊λ r K⌋₊] ≤ (mediumCutConstB λ σ K) ^ r`.
3. **Medium-cut sum vanishing**: `SimpleGraph.tendsto_keySize_atTop_of_linear_pool`,
   `SimpleGraph.tendsto_medium_cut_connected_sum_zero`,
   `SimpleGraph.tendsto_medium_cut_keyUnion_sum_zero`, and
   `SimpleGraph.tendsto_medium_cuts_sum_zero`.

## Main declarations

* `SimpleGraph.mediumCutConstC`, `SimpleGraph.mediumCutConstB`,
  `SimpleGraph.exists_mediumCut_param`.
* `SimpleGraph.medium_cut_keyUnion_le_pow`.
* `SimpleGraph.tendsto_keySize_atTop_of_linear_pool`,
  `SimpleGraph.tendsto_medium_cut_connected_sum_zero`,
  `SimpleGraph.tendsto_medium_cut_keyUnion_sum_zero`,
  `SimpleGraph.tendsto_medium_cuts_sum_zero`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

namespace SimpleGraph

/-! ### 3. Medium-Range Geometric Envelope and Sum Limits -/

section MediumCuts

/-- Auxiliary constant `C(λ; σ) = (exp 2 / σ) ^ (λ / (1 - 2 λ))` in the medium-cut analysis. -/
noncomputable def mediumCutConstC (lam σ : ℝ) : ℝ :=
  (Real.exp 2 / σ) ^ (lam / (1 - 2 * lam))

/-- Definitional unfolding of `SimpleGraph.mediumCutConstC`. -/
theorem mediumCutConstC_def (lam σ : ℝ) :
    mediumCutConstC lam σ = (Real.exp 2 / σ) ^ (lam / (1 - 2 * lam)) := rfl

/-- Geometric envelope base
`B(λ; σ; K)` defined as the maximum of `λ ^ (1 - 2 λ)`,
`λ ^ (1 - 2 λ) * (exp 2 / σ) ^ λ`, and `exp 2 / (σ * K ^ (K - 2))`.
-/
noncomputable def mediumCutConstB (lam σ : ℝ) (K : ℕ) : ℝ :=
  max (max (lam ^ (1 - 2 * lam)) (lam ^ (1 - 2 * lam) * (Real.exp 2 / σ) ^ lam))
    (Real.exp 2 / (σ * (K : ℝ) ^ (K - 2)))

/-- Definitional unfolding of `SimpleGraph.mediumCutConstB`. -/
theorem mediumCutConstB_def (lam σ : ℝ) (K : ℕ) :
    mediumCutConstB lam σ K =
      max (max (lam ^ (1 - 2 * lam)) (lam ^ (1 - 2 * lam) * (Real.exp 2 / σ) ^ lam))
        (Real.exp 2 / (σ * (K : ℝ) ^ (K - 2))) := rfl

/-- For every `σ > 0`, there exist `λ ∈ (0, 1 / 2)` and `R ≥ 2` simultaneously satisfying
`2 < λ * (R + 1)` and `max (max (2 * λ * σ) (λ ^ (1 - 2 * λ))) (λ * mediumCutConstC λ σ) < 1`. -/
theorem exists_mediumCut_param {σ : ℝ} (hσ : 0 < σ) :
    ∃ (lam : ℝ) (R : ℕ), 0 < lam ∧ lam < 1 / 2 ∧ 2 ≤ R ∧
      2 < lam * ((R : ℝ) + 1) ∧
      max (max (2 * lam * σ) (lam ^ (1 - 2 * lam))) (lam * mediumCutConstC lam σ) < 1 := by
  have h1 : Tendsto (fun lam : ℝ ↦ 2 * lam * σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous (fun lam : ℝ ↦ 2 * lam * σ) := by fun_prop
    simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun lam : ℝ ↦ lam ^ (1 - 2 * lam)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hexp : Tendsto (fun lam : ℝ ↦ Real.exp ((1 - 2 * lam) * Real.log lam))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [Real.tendsto_exp_comp_nhds_zero]
      refine Filter.tendsto_atBot.mpr fun B ↦ ?_
      have hlog : Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) atBot := Real.tendsto_log_nhdsGT_zero
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
        hlog.eventually (eventually_le_atBot (min 0 (2 * B)))] with lam hlam hlog_le
      have hlog_neg : Real.log lam ≤ 0 := le_trans hlog_le (min_le_left _ _)
      have hlog_2B : Real.log lam ≤ 2 * B := le_trans hlog_le (min_le_right _ _)
      have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * lam := by linarith [hlam.2]
      nlinarith
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [Real.rpow_def_of_pos hlam, mul_comm]
  have h3 : Tendsto (fun lam : ℝ ↦ lam * mediumCutConstC lam σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hexp_C : ContinuousAt (fun lam : ℝ ↦ mediumCutConstC lam σ) 0 := by
      have he : ContinuousAt (fun lam : ℝ ↦ lam / (1 - 2 * lam)) 0 :=
        continuousAt_id.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (by norm_num)
      have hc := (Real.continuousAt_const_rpow (div_pos (Real.exp_pos 2) hσ).ne').comp he
      exact hc
    have hc : ContinuousAt (fun lam : ℝ ↦ lam * mediumCutConstC lam σ) 0 :=
      continuousAt_id.mul hexp_C
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ lam : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < lam ∧ lam < 1 / 2 ∧ 2 * lam * σ < 1 ∧
        lam ^ (1 - 2 * lam) < 1 ∧ lam * mediumCutConstC lam σ < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      h1.eventually (Iio_mem_nhds zero_lt_one),
      h2.eventually (Iio_mem_nhds zero_lt_one),
      h3.eventually (Iio_mem_nhds zero_lt_one)] with lam hlam hc1 hc2 hc3
    exact ⟨hlam.1, hlam.2, hc1, hc2, hc3⟩
  obtain ⟨lam, hlam0, hlam_half, hc1, hc2, hc3⟩ := hev.exists
  let R : ℕ := max 2 (Nat.floor (2 / lam) + 1)
  refine ⟨lam, R, hlam0, hlam_half, le_max_left _ _, ?_, max_lt (max_lt hc1 hc2) hc3⟩
  have hR_gt : 2 / lam < (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one (2 / lam)
    have hle : ((Nat.floor (2 / lam) + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_max_right 2 _
    push_cast at hle
    linarith
  have := (div_lt_iff₀ hlam0).mp hR_gt
  nlinarith

private lemma medium_cut_case_one_le {K P r M x : ℕ} {σ lam : ℝ}
    (hK2 : 2 ≤ K) (hσ : 0 < σ) (hlam0 : 0 < lam) (hlam_half : lam < 1 / 2)
    (h2lamσ : 2 * lam * σ < 1) (hlamC : lam * mediumCutConstC lam σ < 1)
    (hx_pos : 1 ≤ x) (hcase : r ≤ x) (hrK_lt_P : r * K < P)
    (hx_le_lam : (x : ℝ) ≤ lam * (r : ℝ) * (K : ℝ))
    (hM_eq : M = Nat.floor ((P : ℝ) / σ))
    (hM_le_real : (M : ℝ) ≤ (P : ℝ) / σ) :
    (M.choose r : ℝ) * ((P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K)) ≤
      (mediumCutConstB lam σ K) ^ r := by
  have hrK_lt_PR : (r : ℝ) * (K : ℝ) < (P : ℝ) := by exact_mod_cast hrK_lt_P
  have hrK_le_P : (r : ℝ) * (K : ℝ) ≤ (P : ℝ) := hrK_lt_PR.le
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_posR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  have hx_half_M : x ≤ M / 2 := by
    have h2x_lt : 2 * (x : ℝ) < (P : ℝ) / σ := by
      rw [lt_div_iff₀ hσ]
      calc 2 * (x : ℝ) * σ ≤ 2 * (lam * (r : ℝ) * (K : ℝ)) * σ := by nlinarith
        _ = (2 * lam * σ) * ((r : ℝ) * (K : ℝ)) := by ring
        _ < 1 * (P : ℝ) := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h2lamσ.le hrK_lt_PR
            (by positivity) zero_lt_one
        _ = (P : ℝ) := one_mul _
    have h2x_nat : 2 * x ≤ M := hM_eq ▸ Nat.le_floor (by push_cast; exact h2x_lt.le)
    omega
  have hM_unimod : (M.choose r : ℝ) ≤ (M.choose x : ℝ) := by
    exact_mod_cast choose_mono_of_le_half hcase hx_half_M
  have h2x_lt_rK : 2 * x < r * K := by
    have : 2 * (x : ℝ) < (r : ℝ) * (K : ℝ) := by nlinarith
    exact_mod_cast this
  have hdiff_pos : 0 < ((r * K - 2 * x : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod1 : (M.choose x : ℝ) * (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K) ≤
      ((Real.exp 2 / σ) ^ x) * ((x : ℝ) / (P : ℝ)) ^ (r * K - 2 * x) := by
    have hbM := choose_le_exp_mul_div_pow M hx_pos
    have hbP := choose_le_exp_mul_div_pow P hx_pos
    have hbM' : (M.choose x : ℝ) ≤ (Real.exp 1 * (P : ℝ) / (σ * (x : ℝ))) ^ x := by
      refine hbM.trans (pow_le_pow_left₀ (by positivity) ?_ x)
      have h1 : Real.exp 1 * (M : ℝ) ≤ Real.exp 1 * ((P : ℝ) / σ) :=
        mul_le_mul_of_nonneg_left hM_le_real (Real.exp_pos 1).le
      calc Real.exp 1 * (M : ℝ) / (x : ℝ)
          ≤ (Real.exp 1 * ((P : ℝ) / σ)) / (x : ℝ) :=
            div_le_div_of_nonneg_right h1 hx_posR.le
        _ = Real.exp 1 * (P : ℝ) / (σ * (x : ℝ)) := by ring
    calc (M.choose x : ℝ) * (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K)
        ≤ (Real.exp 1 * (P : ℝ) / (σ * (x : ℝ))) ^ x *
            (Real.exp 1 * (P : ℝ) / (x : ℝ)) ^ x * ((x : ℝ) / (P : ℝ)) ^ (r * K) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hbM' hbP (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = ((Real.exp 2 / σ) ^ x) * ((x : ℝ) / (P : ℝ)) ^ (r * K - 2 * x) := by
          conv_lhs => rw [show r * K = 2 * x + (r * K - 2 * x) by omega, pow_add]
          have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
            rw [← Real.exp_add]; norm_num
          have hcancel : (Real.exp 1 * (P : ℝ) / (σ * (x : ℝ))) ^ x *
                (Real.exp 1 * (P : ℝ) / (x : ℝ)) ^ x * ((x : ℝ) / (P : ℝ)) ^ (2 * x) =
              (Real.exp 2 / σ) ^ x := by
            rw [pow_mul, sq ((x : ℝ) / (P : ℝ)), ← mul_pow, ← mul_pow]
            congr 1
            field_simp [hσ.ne', hx_posR.ne', hP_pos.ne']
            linarith [he2]
          rw [← mul_assoc, hcancel]
  have hsub_eq : ((r * K - 2 * x : ℕ) : ℝ) = (r : ℝ) * (K : ℝ) - 2 * (x : ℝ) := by
    rw [Nat.cast_sub h2x_lt_rK.le]
    push_cast
    rfl
  have hratio_le : (x : ℝ) / ((r * K - 2 * x : ℕ) : ℝ) ≤ lam / (1 - 2 * lam) := by
    have h12 : 0 < 1 - 2 * lam := by linarith
    rw [hsub_eq, div_le_div_iff₀ (by rwa [hsub_eq] at hdiff_pos) h12]
    nlinarith
  have he2σ_pow : (Real.exp 2 / σ) ^ ((x : ℝ) / ((r * K - 2 * x : ℕ) : ℝ)) ≤
      max 1 (mediumCutConstC lam σ) := by
    rw [mediumCutConstC_def]
    by_cases hge1 : 1 ≤ Real.exp 2 / σ
    · exact (Real.rpow_le_rpow_of_exponent_le hge1 hratio_le).trans (le_max_right _ _)
    · push Not at hge1
      exact (Real.rpow_le_one (by positivity) hge1.le (by positivity)).trans (le_max_left _ _)
  have hxP_le_lam : (x : ℝ) / (P : ℝ) ≤ lam := by
    rw [div_le_iff₀ hP_pos]
    calc (x : ℝ) ≤ lam * ((r : ℝ) * (K : ℝ)) := by linarith
      _ ≤ lam * (P : ℝ) := mul_le_mul_of_nonneg_left hrK_le_P hlam0.le
  have hbase_lt1 : lam * max 1 (mediumCutConstC lam σ) < 1 := by
    rw [mul_max_of_nonneg _ _ hlam0.le, mul_one]
    exact max_lt (by linarith) hlamC
  have hexp_ge : (1 - 2 * lam) * (r : ℝ) ≤ ((r * K - 2 * x : ℕ) : ℝ) := by
    have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have hrK_ge : (r : ℝ) ≤ (r : ℝ) * (K : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg r) hK1R
    rw [hsub_eq]
    nlinarith
  have hrpow_id : (lam * max 1 (mediumCutConstC lam σ)) ^ ((1 - 2 * lam) * (r : ℝ)) =
      (max (lam ^ (1 - 2 * lam)) (lam ^ (1 - 2 * lam) * (Real.exp 2 / σ) ^ lam)) ^ r := by
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    congr 1
    rw [Real.mul_rpow hlam0.le (by positivity)]
    by_cases hC1 : mediumCutConstC lam σ ≤ 1
    · rw [max_eq_left hC1, Real.one_rpow, mul_one]
      symm
      refine max_eq_left ?_
      have he2_le1 : Real.exp 2 / σ ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : 1 < mediumCutConstC lam σ := by
          rw [mediumCutConstC_def]
          exact Real.one_lt_rpow hgt (div_pos hlam0 (by linarith))
        linarith
      exact mul_le_of_le_one_right (Real.rpow_nonneg hlam0.le _)
        (Real.rpow_le_one (by positivity) he2_le1 hlam0.le)
    · push Not at hC1
      rw [max_eq_right hC1.le]
      have hCrpow : (mediumCutConstC lam σ) ^ (1 - 2 * lam) = (Real.exp 2 / σ) ^ lam := by
        rw [mediumCutConstC_def, ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ (by linarith)]
      rw [hCrpow]
      symm
      refine max_eq_right ?_
      have h1le : 1 ≤ (Real.exp 2 / σ) ^ lam := by
        rw [← hCrpow]
        exact Real.one_le_rpow hC1.le (by linarith)
      exact le_mul_of_one_le_right (Real.rpow_nonneg hlam0.le _) h1le
  calc (M.choose r : ℝ) * ((P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K))
      ≤ (M.choose x : ℝ) * (P.choose x : ℝ) * ((x : ℝ) / (P : ℝ)) ^ (r * K) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hM_unimod (by positivity)
    _ ≤ ((Real.exp 2 / σ) ^ x) * ((x : ℝ) / (P : ℝ)) ^ (r * K - 2 * x) := hprod1
    _ = (((Real.exp 2 / σ) ^ ((x : ℝ) / ((r * K - 2 * x : ℕ) : ℝ))) *
          ((x : ℝ) / (P : ℝ))) ^ (r * K - 2 * x) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.exp 2 / σ) ^ _),
          ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hdiff_pos.ne',
          Real.rpow_natCast]
    _ ≤ (lam * max 1 (mediumCutConstC lam σ)) ^ (r * K - 2 * x) :=
        pow_le_pow_left₀ (by positivity)
          ((mul_le_mul he2σ_pow hxP_le_lam (by positivity) (by positivity)).trans_eq
            (mul_comm _ _)) _
    _ = (lam * max 1 (mediumCutConstC lam σ)) ^ (((r * K - 2 * x : ℕ) : ℝ)) :=
        (Real.rpow_natCast _ _).symm
    _ ≤ (lam * max 1 (mediumCutConstC lam σ)) ^ ((1 - 2 * lam) * (r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_lt1.le hexp_ge
    _ = (max (lam ^ (1 - 2 * lam)) (lam ^ (1 - 2 * lam) * (Real.exp 2 / σ) ^ lam)) ^ r :=
        hrpow_id
    _ ≤ (mediumCutConstB lam σ K) ^ r := by
        rw [mediumCutConstB_def]
        exact pow_le_pow_left₀
          (le_max_of_le_left (Real.rpow_nonneg hlam0.le _)) (le_max_left _ _) r

/-- **Uniform Geometric Medium-Cut Bound**: for `2 ≤ K ≤ P`, `σ * n ≤ P` (`σ > 0`),
`0 < λ < 1 / 2` with `max (2 * λ * σ) (λ * mediumCutConstC λ σ) < 1`, and
`1 ≤ r ≤ keyCutCutoff n K P`,
`(n.choose r : ℝ) * ℙ[|keyUnion (prefixVertFinset n r)| ≤ ⌊λ * r * K⌋₊]`
is at most `(mediumCutConstB λ σ K) ^ r`.
-/
theorem medium_cut_keyUnion_le_pow {n K P r : ℕ} {σ lam : ℝ}
    (hK2 : 2 ≤ K) (hKP : K ≤ P) (hσ : 0 < σ) (hPn : σ * (n : ℝ) ≤ (P : ℝ))
    (hlam0 : 0 < lam) (hlam_half : lam < 1 / 2)
    (hcond : max (2 * lam * σ) (lam * mediumCutConstC lam σ) < 1)
    (hr1 : 1 ≤ r) (hr_cut : r ≤ keyCutCutoff n K P) :
    (n.choose r : ℝ) *
      (keyRingAssignmentMeasure (Fin n) (Fin P) K).real
        {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ Nat.floor (lam * (r : ℝ) * (K : ℝ))} ≤
      (mediumCutConstB lam σ K) ^ r := by
  have hB_nonneg : 0 ≤ mediumCutConstB lam σ K := by
    rw [mediumCutConstB_def]
    exact le_max_of_le_left (le_max_of_le_left (Real.rpow_nonneg hlam0.le _))
  have hrn : r ≤ n := (hr_cut.trans (min_le_right _ _)).trans (Nat.div_le_self n 2)
  set x : ℕ := Nat.floor (lam * (r : ℝ) * (K : ℝ))
  by_cases hxK : x < K
  · have hpref_ne : (prefixVertFinset n r).Nonempty := by
      rw [← Finset.card_pos, card_prefixVertFinset hrn]
      omega
    rw [keyRingAssignmentMeasure_real_card_keyUnion_le_eq_zero_of_lt
      (by simpa using hKP) hpref_ne hxK, mul_zero]
    exact pow_nonneg hB_nonneg r
  push Not at hxK
  have hx_pos : 1 ≤ x := by omega
  have hr_div : r ≤ P / K - 1 := hr_cut.trans (min_le_left _ _)
  have hPK_pos : 1 ≤ P / K := Nat.div_pos hKP (by omega)
  have hrK_lt_P : r * K < P := by
    have h1 : (r + 1) * K ≤ P := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    nlinarith
  have hrK_le_P : (r : ℝ) * (K : ℝ) ≤ (P : ℝ) := by exact_mod_cast hrK_lt_P.le
  have hx_le_lam : (x : ℝ) ≤ lam * (r : ℝ) * (K : ℝ) := Nat.floor_le (by positivity)
  have h2lamσ : 2 * lam * σ < 1 := (le_max_left _ _).trans_lt hcond
  have hlamC : lam * mediumCutConstC lam σ < 1 := (le_max_right _ _).trans_lt hcond
  let M : ℕ := Nat.floor ((P : ℝ) / σ)
  have hn_le_M : n ≤ M := Nat.le_floor ((le_div_iff₀ hσ).mpr (by linarith))
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_posR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  have hx_le_P : x ≤ P := by
    have hlt : (x : ℝ) < (P : ℝ) := by
      calc (x : ℝ) ≤ lam * ((r : ℝ) * (K : ℝ)) := by linarith
        _ ≤ lam * (P : ℝ) := mul_le_mul_of_nonneg_left hrK_le_P hlam0.le
        _ < (1 / 2) * (P : ℝ) := mul_lt_mul_of_pos_right hlam_half hP_pos
        _ < (P : ℝ) := by linarith
    exact le_of_lt (by exact_mod_cast hlt)
  have hu := keyRingAssignmentMeasure_real_card_keyUnion_le
    (V := Fin n) (W := Fin P) (K := K) (x := x)
    (by simpa using (show 1 ≤ P by omega)) (by simpa using hKP)
    (prefixVertFinset n r) (by simpa using hx_le_P)
  rw [Fintype.card_fin, card_prefixVertFinset hrn] at hu
  have hchoose_n : (n.choose r : ℝ) ≤ (M.choose r : ℝ) := by
    exact_mod_cast Nat.choose_le_choose r hn_le_M
  have hM_le_real : (M : ℝ) ≤ (P : ℝ) / σ := Nat.floor_le (by positivity)
  by_cases hcase : r ≤ x
  · exact (mul_le_mul hchoose_n hu measureReal_nonneg (by positivity)).trans
      (medium_cut_case_one_le hK2 hσ hlam0 hlam_half h2lamσ hlamC hx_pos hcase hrK_lt_P
        hx_le_lam rfl hM_le_real)
  · push Not at hcase
    have hx_le_r : x ≤ r := hcase.le
    have hr_half_P : r ≤ P / 2 := by
      have : 2 * r ≤ P := by
        have : r * 2 ≤ r * K := Nat.mul_le_mul_left r hK2
        omega
      omega
    have hP_unimod : (P.choose x : ℝ) ≤ (P.choose r : ℝ) := by
      exact_mod_cast choose_mono_of_le_half hx_le_r hr_half_P
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hbM := choose_le_exp_mul_div_pow M hr1
    have hbP := choose_le_exp_mul_div_pow P hr1
    have hbM' : (M.choose r : ℝ) ≤ (Real.exp 1 * (P : ℝ) / (σ * (r : ℝ))) ^ r := by
      refine hbM.trans (pow_le_pow_left₀ (by positivity) ?_ r)
      have h1 : Real.exp 1 * (M : ℝ) ≤ Real.exp 1 * ((P : ℝ) / σ) :=
        mul_le_mul_of_nonneg_left hM_le_real (Real.exp_pos 1).le
      calc Real.exp 1 * (M : ℝ) / (r : ℝ)
          ≤ (Real.exp 1 * ((P : ℝ) / σ)) / (r : ℝ) :=
            div_le_div_of_nonneg_right h1 hr_posR.le
        _ = Real.exp 1 * (P : ℝ) / (σ * (r : ℝ)) := by ring
    have hrP_le_invK : (r : ℝ) / (P : ℝ) ≤ 1 / (K : ℝ) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hP_pos hK_pos, one_mul]
      exact hrK_le_P
    calc (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin P) K).real
            {ω | (keyUnion (prefixVertFinset n r) ω).card ≤ x}
        ≤ (M.choose r : ℝ) * ((P.choose r : ℝ) * ((r : ℝ) / (P : ℝ)) ^ (r * K)) := by
          refine mul_le_mul hchoose_n (hu.trans ?_) measureReal_nonneg (by positivity)
          exact mul_le_mul hP_unimod
            (pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (by exact_mod_cast hx_le_r) hP_pos.le) _)
            (by positivity) (by positivity)
      _ ≤ (Real.exp 1 * (P : ℝ) / (σ * (r : ℝ))) ^ r *
            ((Real.exp 1 * (P : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) / (P : ℝ)) ^ (r * K)) :=
          mul_le_mul hbM' (mul_le_mul_of_nonneg_right hbP (by positivity))
            (by positivity) (by positivity)
      _ = (Real.exp 2 / σ * ((r : ℝ) / (P : ℝ)) ^ (K - 2)) ^ r := by
          conv_lhs => rw [show r * K = 2 * r + (K - 2) * r by
            rw [← add_mul, show 2 + (K - 2) = K by omega, Nat.mul_comm]]
          rw [pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_assoc,
            ← mul_pow, ← mul_pow, ← mul_pow]
          congr 1
          have he2 : Real.exp 1 ^ (2 : ℕ) = Real.exp 2 := by
            rw [sq, ← Real.exp_add]; norm_num
          rw [sq ((r : ℝ) / (P : ℝ))]
          field_simp [hσ.ne', hr_posR.ne', hP_pos.ne']
          rw [he2]
      _ ≤ (Real.exp 2 / (σ * (K : ℝ) ^ (K - 2))) ^ r := by
          refine pow_le_pow_left₀ (by positivity) ?_ r
          calc Real.exp 2 / σ * ((r : ℝ) / (P : ℝ)) ^ (K - 2)
              ≤ Real.exp 2 / σ * (1 / (K : ℝ)) ^ (K - 2) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (by positivity) hrP_le_invK _) (by positivity)
            _ = Real.exp 2 / (σ * (K : ℝ) ^ (K - 2)) := by
                rw [one_div_pow, div_mul_eq_div_mul_one_div, mul_one_div]
      _ ≤ (mediumCutConstB lam σ K) ^ r := by
          rw [mediumCutConstB_def]
          exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) r


private lemma sum_Icc_pow_le_div {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (A B : ℕ) :
    (∑ r ∈ Finset.Icc A B, a ^ r) ≤ a ^ A / (1 - a) := by
  have h1a : 0 < 1 - a := by linarith
  have hrange : ∀ k : ℕ, (1 - a) * (∑ j ∈ Finset.range k, a ^ (A + j)) =
      a ^ A - a ^ (A + k) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show A + (m + 1) = (A + m) + 1 by omega, pow_succ]
      ring
  have hsub : Finset.Icc A B ⊆ (Finset.range (B + 1 - A)).image (fun j ↦ A + j) := by
    intro r hr
    obtain ⟨hAr, hrB⟩ := Finset.mem_Icc.mp hr
    exact Finset.mem_image.mpr ⟨r - A, Finset.mem_range.mpr (by omega), Nat.add_sub_of_le hAr⟩
  have hle_map : (∑ r ∈ Finset.Icc A B, a ^ r) ≤
      ∑ j ∈ Finset.range (B + 1 - A), a ^ (A + j) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg ha0 _).trans_eq ?_
    exact Finset.sum_image fun _ _ _ _ h ↦ add_left_cancel h
  rw [le_div_iff₀ h1a, mul_comm]
  calc (1 - a) * ∑ r ∈ Finset.Icc A B, a ^ r
      ≤ (1 - a) * ∑ j ∈ Finset.range (B + 1 - A), a ^ (A + j) :=
        mul_le_mul_of_nonneg_left hle_map h1a.le
    _ = a ^ A - a ^ (A + (B + 1 - A)) := hrange _
    _ ≤ a ^ A := sub_le_self _ (pow_nonneg ha0 _)

private lemma medium_cut_connected_term_le {K P : ℕ → ℕ} {n r : ℕ} {lam : ℝ}
    (hn2 : 2 ≤ n) (hr2 : 2 ≤ r) (hr_half : r ≤ n / 2)
    (hK1 : 1 ≤ K n) (hKP : K n ≤ P n) (hlam0 : 0 < lam)
    (hα0 : 0 ≤ keyDeviationSeq K P n)
    (h1q_le : 1 - keyRingDisjointProb (K n) (P n) ≤
      2 * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ))) :
    (n.choose r : ℝ) *
        (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
          (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
        Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
          ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1)) ≤
      ((n : ℝ) * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) *
        (2 * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) *
          (Real.log (n : ℝ) + keyDeviationSeq K P n)) ^ (r - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogα_nn : 0 ≤ Real.log (n : ℝ) + keyDeviationSeq K P n :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) hα0
  have hr1 : 1 ≤ r := by omega
  have hrn : r ≤ n := hr_half.trans (Nat.div_le_self n 2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hpref_ne : (prefixVertFinset n r).Nonempty := by
    rw [← Finset.card_pos, card_prefixVertFinset hrn]; omega
  have hcay := keyRingAssignmentMeasure_real_inducedConnectedEvent_le_cayley
    (V := Fin n) (W := Fin (P n)) (K := K n) (by simpa using hKP) hpref_ne
  rw [Fintype.card_fin, card_prefixVertFinset hrn] at hcay
  have hcomb : (n.choose r : ℝ) * ((r : ℝ) ^ (r - 2)) ≤ (Real.exp 1) ^ r * (n : ℝ) ^ r := by
    calc (n.choose r : ℝ) * ((r : ℝ) ^ (r - 2))
        ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r * (r : ℝ) ^ (r - 2) :=
          mul_le_mul_of_nonneg_right (choose_le_exp_mul_div_pow n hr1) (by positivity)
      _ = (Real.exp 1) ^ r * (n : ℝ) ^ r / (r : ℝ) ^ (2 : ℕ) := by
          have hr_sp : (r : ℝ) ^ r = (r : ℝ) ^ (r - 2) * (r : ℝ) ^ (2 : ℕ) := by
            rw [← pow_add, show r - 2 + 2 = r by omega]
          rw [div_pow, mul_pow, hr_sp]
          field_simp [pow_ne_zero (r - 2) hr_pos.ne', hr_pos.ne']
      _ ≤ (Real.exp 1) ^ r * (n : ℝ) ^ r :=
          div_le_self (by positivity) (by
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            nlinarith)
  have hexp_r : Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
        ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1)) ≤
      Real.exp (-(lam / 2) * (r : ℝ) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) := by
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_sub hrn]
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf : lam * (r : ℝ) * (K n : ℝ) ≤
        (Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hnr_nn : 0 ≤ (n : ℝ) - (r : ℝ) := sub_nonneg.mpr (by exact_mod_cast hrn)
    have h1 : -((n : ℝ) - (r : ℝ)) * ((K n : ℝ) / (P n : ℝ)) *
          ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1) ≤
        -lam * (r : ℝ) * ((n : ℝ) - (r : ℝ)) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hf
        (show 0 ≤ ((n : ℝ) - (r : ℝ)) * ((K n : ℝ) / (P n : ℝ)) from
          mul_nonneg hnr_nn (by positivity))
      have hrw : ((n : ℝ) - (r : ℝ)) * ((K n : ℝ) / (P n : ℝ)) *
          (lam * (r : ℝ) * (K n : ℝ)) =
          lam * (r : ℝ) * ((n : ℝ) - (r : ℝ)) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)) := by ring
      linarith
    rw [sq_div_eq_log_add_keyDeviationSeq (by omega)] at h1
    have hnr_half : (n : ℝ) / 2 ≤ (n : ℝ) - (r : ℝ) := by
      have : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
      linarith
    have h2 : (lam / 2) * (r : ℝ) * (Real.log (n : ℝ) + keyDeviationSeq K P n) ≤
        lam * (r : ℝ) * ((n : ℝ) - (r : ℝ)) *
          ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnr_half (by positivity : 0 ≤ lam * (r : ℝ)))
        (div_nonneg hlogα_nn hn_pos.le)
      have hrw : lam * (r : ℝ) * ((n : ℝ) / 2) *
          ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) =
          (lam / 2) * (r : ℝ) * (Real.log (n : ℝ) + keyDeviationSeq K P n) := by
        field_simp [hn_pos.ne']
      linarith
    linarith
  calc (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
            (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
          Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
            ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1))
      ≤ (((Real.exp 1) ^ r * (n : ℝ) ^ r) *
          (2 * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ))) ^ (r - 1)) *
          Real.exp (-(lam / 2) * (r : ℝ) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) := by
        refine mul_le_mul ?_ hexp_r (Real.exp_pos _).le (by positivity)
        calc (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r))
            ≤ ((n.choose r : ℝ) * (r : ℝ) ^ (r - 2)) *
                (1 - keyRingDisjointProb (K n) (P n)) ^ (r - 1) := by
              have := mul_le_mul_of_nonneg_left hcay (Nat.cast_nonneg (n.choose r))
              linarith
          _ ≤ ((Real.exp 1) ^ r * (n : ℝ) ^ r) *
                (2 * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ))) ^ (r - 1) :=
              mul_le_mul hcomb
                (pow_le_pow_left₀ (sub_nonneg.mpr (keyRingDisjointProb_le_one _ _)) h1q_le _)
                (pow_nonneg (sub_nonneg.mpr (keyRingDisjointProb_le_one _ _)) _)
                (by positivity)
    _ = ((n : ℝ) * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) *
          (2 * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) *
            (Real.log (n : ℝ) + keyDeviationSeq K P n)) ^ (r - 1) := by
        rw [mul_pow, mul_pow, div_pow]
        have hn_split : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
        have hexp_split : (Real.exp 1) ^ r *
              Real.exp (-(lam / 2) * (r : ℝ) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) =
            Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) *
              (Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) ^
                (r - 1) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [Nat.cast_sub hr1, Nat.cast_one]
          ring
        have hn_div : (n : ℝ) * (n : ℝ) ^ (r - 1) *
            ((2 : ℝ) ^ (r - 1) *
              ((Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (r - 1) / (n : ℝ) ^ (r - 1))) =
            (n : ℝ) * ((2 : ℝ) ^ (r - 1) *
              (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (r - 1)) := by
          field_simp [pow_ne_zero (r - 1) hn_pos.ne']
        calc ((Real.exp 1) ^ r * (n : ℝ) ^ r *
                ((2 : ℝ) ^ (r - 1) *
                  ((Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (r - 1) /
                    (n : ℝ) ^ (r - 1)))) *
                Real.exp (-(lam / 2) * (r : ℝ) * (Real.log (n : ℝ) + keyDeviationSeq K P n))
            = ((Real.exp 1) ^ r *
                Real.exp (-(lam / 2) * (r : ℝ) *
                  (Real.log (n : ℝ) + keyDeviationSeq K P n))) *
                ((n : ℝ) ^ r *
                  ((2 : ℝ) ^ (r - 1) *
                    ((Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (r - 1) /
                      (n : ℝ) ^ (r - 1)))) := by ring
          _ = _ := by rw [hn_split, hn_div, hexp_split]; ring

/-- **Medium-Cut Connected-Component Sum Vanishing**: for any strongly admissible scaling `(K, P)`
with `keyDeviationSeq K P → +∞`, `0 < λ < 1`, and `R ≥ 2` satisfying `2 < λ * (R + 1)`,
`∑ r ∈ Finset.Icc (R + 1) (n / 2), n.choose r * ℙ[inducedConnectedEvent (prefixVertFinset n r)] *
exp (-(n - r) * (K_n / P_n) * (⌊λ * r * K_n⌋₊ + 1)) → 0`. -/
theorem tendsto_medium_cut_connected_sum_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {lam : ℝ} (hlam0 : 0 < lam) {R : ℕ} (hR : 2 ≤ R)
    (hcond : 2 < lam * ((R : ℝ) + 1)) :
    Tendsto (fun n : ℕ ↦
      ∑ r ∈ Finset.Icc (R + 1) (n / 2),
        (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
            (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
          Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
            ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1)))
      atTop (nhds 0) := by
  obtain ⟨hsq0, _, _, _⟩ := IsStronglyAdmissibleKeyScaling.consequences hS
  have hdiv_1q := tendsto_one_sub_keyRingDisjointProb_div hS.1.1 hsq0
  let β : ℝ := lam * ((R : ℝ) + 1) / 2 - 1
  have hβ : 0 < β := by dsimp only [β]; linarith
  let c : ℝ := lam * ((R : ℝ) + 1) / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hp1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hcore := tendsto_rpow_neg_mul_log_add_keyDeviationSeq_decay hα hβ hc hp1
  let aSeq : ℕ → ℝ := fun n ↦
    2 * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) *
      (Real.log (n : ℝ) + keyDeviationSeq K P n)
  have ha_zero : Tendsto aSeq atTop (nhds 0) := by
    have hsum_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) + keyDeviationSeq K P n) atTop atTop :=
      Filter.tendsto_atTop.mpr fun B ↦ by
        filter_upwards [eventually_ge_atTop 1, hα.eventually (eventually_ge_atTop B)] with n hn1 hB
        have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
        linarith
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (lam / 2) (by positivity)).comp
      hsum_top
    have h2 : Tendsto (fun n : ℕ ↦
        (2 * Real.exp 1) *
          ((Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (1 : ℝ) *
            Real.exp (-(lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * Real.exp 1)).mul h1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hα.eventually (eventually_ge_atTop 0)] with n hn1 hα0
    dsimp only [aSeq, Function.comp_def]
    rw [Real.rpow_one, show 1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n) =
      1 + (-(lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) by ring, Real.exp_add]
    ring
  let Cconst : ℝ := 2 * (Real.exp 1) ^ (R + 1) * (2 : ℝ) ^ R
  have hupper : Tendsto (fun n : ℕ ↦
      Cconst * ((n : ℝ) ^ (-β) *
        (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (R : ℝ) *
        Real.exp (-c * keyDeviationSeq K P n))) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Cconst)).mul hcore
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards with n
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2,
      hα.eventually (eventually_ge_atTop 0),
      hdiv_1q.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      ha_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn2 hα0 h1q_lt2 ha_lt
    obtain ⟨hK1, hKP⟩ := hS.1.1 n (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hP_pos : (0 : ℝ) < (P n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogα_nn : 0 ≤ Real.log (n : ℝ) + keyDeviationSeq K P n :=
      add_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) hα0
    have ha_nn : 0 ≤ aSeq n := by dsimp only [aSeq]; positivity
    have h1q_le : 1 - keyRingDisjointProb (K n) (P n) ≤
        2 * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) := by
      have ht_pos : 0 < (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) :=
        div_pos (pow_pos (Nat.cast_pos.mpr hK1) 2) hP_pos
      have := (div_lt_iff₀ ht_pos).mp h1q_lt2
      rw [sq_div_eq_log_add_keyDeviationSeq (by omega)] at this
      linarith
    have hterm_le : ∀ r ∈ Finset.Icc (R + 1) (n / 2),
        (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
            Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
              ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1)) ≤
          ((n : ℝ) * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) *
            (aSeq n) ^ (r - 1) := fun r hr ↦ by
      obtain ⟨hR1, hr_half⟩ := Finset.mem_Icc.mp hr
      exact medium_cut_connected_term_le hn2 (by omega) hr_half hK1 hKP hlam0 hα0 h1q_le
    have hshift : (∑ r ∈ Finset.Icc (R + 1) (n / 2), (aSeq n) ^ (r - 1)) ≤
        (aSeq n) ^ R / (1 - aSeq n) := by
      by_cases hne : R + 1 ≤ n / 2
      · refine (Finset.sum_bij (fun r _ ↦ r - 1)
          (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega,
            by have := (Finset.mem_Icc.mp hr).2; omega⟩)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
            by have := (Finset.mem_Icc.mp hm).2; omega⟩, by omega⟩)
          fun _ _ ↦ rfl).trans_le (sum_Icc_pow_le_div ha_nn (by linarith) R (n / 2 - 1))
      · rw [Finset.Icc_eq_empty hne, Finset.sum_empty]
        exact div_nonneg (pow_nonneg ha_nn R) (by linarith)
    have hinv_le2 : 1 / (1 - aSeq n) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    calc (∑ r ∈ Finset.Icc (R + 1) (n / 2),
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
                ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1)))
        ≤ ∑ r ∈ Finset.Icc (R + 1) (n / 2),
            ((n : ℝ) * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) *
              (aSeq n) ^ (r - 1) :=
          Finset.sum_le_sum hterm_le
      _ = ((n : ℝ) * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) *
            ∑ r ∈ Finset.Icc (R + 1) (n / 2), (aSeq n) ^ (r - 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((n : ℝ) * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) *
            (2 * (aSeq n) ^ R) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∑ r ∈ Finset.Icc (R + 1) (n / 2), (aSeq n) ^ (r - 1))
              ≤ (aSeq n) ^ R * (1 / (1 - aSeq n)) := by
                rw [← div_eq_mul_one_div]
                exact hshift
            _ ≤ (aSeq n) ^ R * 2 := mul_le_mul_of_nonneg_left hinv_le2 (pow_nonneg ha_nn R)
            _ = 2 * (aSeq n) ^ R := mul_comm _ _
      _ = Cconst * ((n : ℝ) ^ (-β) *
            (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ (R : ℝ) *
            Real.exp (-c * keyDeviationSeq K P n)) := by
          dsimp only [Cconst, aSeq, β, c]
          rw [mul_pow, mul_pow, Real.rpow_natCast]
          have hexp_id : (n : ℝ) *
              Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) *
              (Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) ^ R =
              (Real.exp 1) ^ (R + 1) * (n : ℝ) ^ (-(lam * ((R : ℝ) + 1) / 2 - 1)) *
                Real.exp (-(lam * ((R : ℝ) + 1) / 2) * keyDeviationSeq K P n) := by
            have hn_exp : (n : ℝ) *
                Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) =
                Real.exp (Real.log (n : ℝ) +
                  (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n))) := by
              rw [Real.exp_add, Real.exp_log hn_pos]
            rw [hn_exp, Real.rpow_def_of_pos hn_pos,
              ← Real.exp_nat_mul, ← Real.exp_nat_mul,
              ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            push_cast
            ring
          calc (n : ℝ) * Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) *
                  (2 * ((2 : ℝ) ^ R *
                    (Real.exp (1 - (lam / 2) *
                      (Real.log (n : ℝ) + keyDeviationSeq K P n))) ^ R *
                    (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ R))
              = 2 * (2 : ℝ) ^ R *
                  ((n : ℝ) *
                    Real.exp (1 - (lam / 2) * (Real.log (n : ℝ) + keyDeviationSeq K P n)) *
                    (Real.exp (1 - (lam / 2) *
                      (Real.log (n : ℝ) + keyDeviationSeq K P n))) ^ R) *
                  (Real.log (n : ℝ) + keyDeviationSeq K P n) ^ R := by ring
            _ = _ := by rw [hexp_id]; ring

/-- Under `keyDeviationSeq K P → +∞` and linear key-pool growth `∀ᶠ n, σ * n ≤ P_n` (`σ > 0`),
the key-ring size diverges: `(K n : ℝ) → +∞`. -/
theorem tendsto_keySize_atTop_of_linear_pool {K P : ℕ → ℕ}
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (K n : ℝ)) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  let Bsq : ℝ := (max 0 B) ^ (2 : ℕ) / σ + 1
  filter_upwards [eventually_ge_atTop 1, hP_lin,
    hα.eventually (eventually_ge_atTop Bsq)] with n hn1 hPn hαB
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hsq_ge : (max 0 B) ^ (2 : ℕ) ≤ (K n : ℝ) ^ (2 : ℕ) := by
    have h1 := sq_div_eq_log_add_keyDeviationSeq (K := K) (P := P) hn1
    have hP_pos : (0 : ℝ) < (P n : ℝ) := lt_of_lt_of_le (mul_pos hσ hn_pos) hPn
    have h2 : σ * Bsq ≤ (P n : ℝ) * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) := by
      calc σ * Bsq = (σ * (n : ℝ)) * (Bsq / (n : ℝ)) := by field_simp [hn_pos.ne']
        _ ≤ (P n : ℝ) * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) :=
            mul_le_mul hPn
              (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
              (div_nonneg (by dsimp only [Bsq]; positivity) hn_pos.le) hP_pos.le
    have h3 : (K n : ℝ) ^ (2 : ℕ) =
        (P n : ℝ) * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) := by
      rw [← h1, mul_div_cancel₀ _ hP_pos.ne']
    have h4 : σ * Bsq = (max 0 B) ^ (2 : ℕ) + σ := by
      dsimp only [Bsq]; field_simp [hσ.ne']
    linarith
  have habs := Real.sqrt_le_sqrt hsq_ge
  rw [Real.sqrt_sq (le_max_left 0 B), Real.sqrt_sq (Nat.cast_nonneg _)] at habs
  exact (le_max_right 0 B).trans habs

/-- **Medium-Cut Key-Union Sum Vanishing**: for any strongly admissible scaling `(K, P)` with
`keyDeviationSeq K P → +∞`, `σ > 0` with `∀ᶠ n, σ * n ≤ P_n`, and `λ ∈ (0, 1 / 2)` satisfying
`max (max (2 * λ * σ) (λ ^ (1 - 2 * λ))) (λ * mediumCutConstC λ σ) < 1`,
`∑ r ∈ Finset.Icc 1 (keyCutCutoff n K_n P_n), n.choose r *
ℙ[|keyUnion (prefixVertFinset n r)| ≤ ⌊λ * r * K_n⌋₊] * exp (-(n - r) * K_n^2 / P_n) → 0`. -/
theorem tendsto_medium_cut_keyUnion_sum_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ))
    {lam : ℝ} (hlam0 : 0 < lam) (hlam_half : lam < 1 / 2)
    (hcond : max (max (2 * lam * σ) (lam ^ (1 - 2 * lam))) (lam * mediumCutConstC lam σ) < 1) :
    Tendsto (fun n : ℕ ↦
      ∑ r ∈ Finset.Icc 1 (keyCutCutoff n (K n) (P n)),
        (n.choose r : ℝ) *
          (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
            {ω | (keyUnion (prefixVertFinset n r) ω).card ≤
              Nat.floor (lam * (r : ℝ) * (K n : ℝ))} *
          Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))))
      atTop (nhds 0) := by
  have h2lamσ : 2 * lam * σ < 1 :=
    (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hcond)
  have hlam_pow : lam ^ (1 - 2 * lam) < 1 :=
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hcond)
  have hlamC : lam * mediumCutConstC lam σ < 1 := (le_max_right _ _).trans_lt hcond
  have hlam_e2_lt1 : lam ^ (1 - 2 * lam) * (Real.exp 2 / σ) ^ lam < 1 := by
    have heq : lam ^ (1 - 2 * lam) * (Real.exp 2 / σ) ^ lam =
        (lam * mediumCutConstC lam σ) ^ (1 - 2 * lam) := by
      rw [mediumCutConstC_def, Real.mul_rpow hlam0.le (by positivity),
        ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
    have hC_pos : 0 < mediumCutConstC lam σ := by
      rw [mediumCutConstC_def]
      positivity
    rw [heq]
    exact Real.rpow_lt_one (mul_nonneg hlam0.le hC_pos.le) hlamC (by linarith)
  have hK_top := tendsto_keySize_atTop_of_linear_pool hα hσ hP_lin
  let b0 : ℝ := max (lam ^ (1 - 2 * lam)) (lam ^ (1 - 2 * lam) * (Real.exp 2 / σ) ^ lam)
  let b1 : ℝ := (1 + b0) / 2
  have hb0_lt1 : b0 < 1 := max_lt hlam_pow hlam_e2_lt1
  have hb1_lt1 : b1 < 1 := by dsimp only [b1]; linarith
  have hb1_gt_b0 : b0 < b1 := by dsimp only [b1]; linarith
  have hb1_pos : 0 < b1 := lt_trans (lt_of_lt_of_le (Real.rpow_pos_of_pos hlam0 _)
    (le_max_left _ _)) hb1_gt_b0
  have hB_lt_b1 : ∀ᶠ n : ℕ in atTop, mediumCutConstB lam σ (K n) ≤ b1 := by
    filter_upwards [hK_top.eventually (eventually_gt_atTop (max 3 (Real.exp 2 / (σ * b1))))]
      with n hKn_gt
    have hKn3 : 3 ≤ K n := by
      have : (3 : ℝ) < (K n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hKn_gt
      exact_mod_cast this.le
    have hKn_eb : Real.exp 2 / (σ * b1) < (K n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hKn_gt
    have hpow_ge : (K n : ℝ) ≤ (K n : ℝ) ^ (K n - 2) := by
      conv_lhs => rw [← pow_one (K n : ℝ)]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K n by omega)) (by omega)
    have h3rd : Real.exp 2 / (σ * (K n : ℝ) ^ (K n - 2)) ≤ b1 := by
      have hden_pos : 0 < σ * (K n : ℝ) ^ (K n - 2) := by
        have : (0 : ℝ) < (K n : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      rw [div_le_iff₀ hden_pos]
      have h1 : Real.exp 2 < b1 * (σ * (K n : ℝ)) := by
        have := (div_lt_iff₀ (mul_pos hσ hb1_pos)).mp hKn_eb
        linarith
      have h2 : b1 * (σ * (K n : ℝ)) ≤ b1 * (σ * (K n : ℝ) ^ (K n - 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ge hσ.le) hb1_pos.le
      linarith
    rw [mediumCutConstB_def]
    exact max_le hb1_gt_b0.le h3rd
  have hexp_decay : Tendsto (fun n : ℕ ↦
      (b1 / (1 - b1)) * Real.exp (-keyDeviationSeq K P n / 2)) atTop (nhds 0) := by
    have he0 : Tendsto (fun n : ℕ ↦ Real.exp (-keyDeviationSeq K P n / 2)) atTop (nhds 0) := by
      rw [Real.tendsto_exp_comp_nhds_zero]
      exact (tendsto_neg_atTop_atBot.comp hα).atBot_div_const two_pos
    simpa using (tendsto_const_nhds (x := b1 / (1 - b1))).mul he0
  refine squeeze_zero' ?_ ?_ hexp_decay
  · filter_upwards with n
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2, hS.1.2, hP_lin, hB_lt_b1] with n hn2 hK2 hPn hBle
    obtain ⟨_, hKP⟩ := hS.1.1 n (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_nn : 0 ≤ mediumCutConstB lam σ (K n) := by
      rw [mediumCutConstB_def]
      exact le_max_of_le_left (le_max_of_le_left (Real.rpow_nonneg hlam0.le _))
    have hterm : ∀ r ∈ Finset.Icc 1 (keyCutCutoff n (K n) (P n)),
        (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              {ω | (keyUnion (prefixVertFinset n r) ω).card ≤
                Nat.floor (lam * (r : ℝ) * (K n : ℝ))} *
            Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) ≤
          Real.exp (-((n : ℝ) / 2) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) * b1 ^ r := by
      intro r hr
      obtain ⟨hr1, hr_cut⟩ := Finset.mem_Icc.mp hr
      have hr_half : r ≤ n / 2 := hr_cut.trans (min_le_right _ _)
      have hgeom := medium_cut_keyUnion_le_pow hK2 hKP hσ hPn hlam0 hlam_half
        (max_lt h2lamσ hlamC) hr1 hr_cut
      have hpow_b1 : (mediumCutConstB lam σ (K n)) ^ r ≤ b1 ^ r :=
        pow_le_pow_left₀ hB_nn hBle r
      have hexp_half : Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) ≤
          Real.exp (-((n : ℝ) / 2) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [Nat.cast_sub (by omega : r ≤ n)]
        have hnr : (n : ℝ) / 2 ≤ (n : ℝ) - (r : ℝ) := by
          have : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * r ≤ n by omega)
          linarith
        have hnn : 0 ≤ (K n : ℝ) ^ (2 : ℕ) / (P n : ℝ) := by positivity
        nlinarith
      calc (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                {ω | (keyUnion (prefixVertFinset n r) ω).card ≤
                  Nat.floor (lam * (r : ℝ) * (K n : ℝ))} *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))
          ≤ b1 ^ r * Real.exp (-((n : ℝ) / 2) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) :=
            mul_le_mul (hgeom.trans hpow_b1) hexp_half (Real.exp_pos _).le (by positivity)
        _ = Real.exp (-((n : ℝ) / 2) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) * b1 ^ r :=
            mul_comm _ _
    have hexp_α : Real.exp (-((n : ℝ) / 2) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) ≤
        Real.exp (-keyDeviationSeq K P n / 2) := by
      apply Real.exp_le_exp.mpr
      rw [sq_div_eq_log_add_keyDeviationSeq (by omega)]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hrw : -((n : ℝ) / 2) * ((Real.log (n : ℝ) + keyDeviationSeq K P n) / (n : ℝ)) =
          -(Real.log (n : ℝ) / 2) - keyDeviationSeq K P n / 2 := by
        field_simp [hn_pos.ne']
        ring
      linarith
    calc (∑ r ∈ Finset.Icc 1 (keyCutCutoff n (K n) (P n)),
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                {ω | (keyUnion (prefixVertFinset n r) ω).card ≤
                  Nat.floor (lam * (r : ℝ) * (K n : ℝ))} *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))))
        ≤ ∑ r ∈ Finset.Icc 1 (keyCutCutoff n (K n) (P n)),
            Real.exp (-((n : ℝ) / 2) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) * b1 ^ r :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-((n : ℝ) / 2) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) *
            ∑ r ∈ Finset.Icc 1 (keyCutCutoff n (K n) (P n)), b1 ^ r :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (-keyDeviationSeq K P n / 2) * (b1 ^ 1 / (1 - b1)) :=
          mul_le_mul hexp_α (sum_Icc_pow_le_div hb1_pos.le hb1_lt1 1 _)
            (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hb1_pos.le _) (Real.exp_pos _).le
      _ = (b1 / (1 - b1)) * Real.exp (-keyDeviationSeq K P n / 2) := by
          rw [pow_one, mul_comm]

/-- **Combined Small- and Medium-Cut Vanishing (`2 ≤ r ≤ keyCutCutoff n K_n P_n`)**: under any
strongly admissible scaling `(K, P)` with `keyDeviationSeq K P → +∞` and `∀ᶠ n, σ * n ≤ P_n`
(`σ > 0`), there exists `R ≥ 2` such that both the small-cut sum (`Icc 2 R`) and the medium-cut
sum (`Icc (R + 1) (keyCutCutoff n K_n P_n)`) converge to `0`. -/
theorem tendsto_medium_cuts_sum_zero {K P : ℕ → ℕ}
    (hS : IsStronglyAdmissibleKeyScaling K P)
    (hα : Tendsto (keyDeviationSeq K P) atTop atTop)
    {σ : ℝ} (hσ : 0 < σ) (hP_lin : ∀ᶠ (n : ℕ) in atTop, σ * (n : ℝ) ≤ (P n : ℝ)) :
    ∃ R : ℕ, 2 ≤ R ∧
      Tendsto (fun n : ℕ ↦
        ∑ r ∈ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)),
          (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)))
        atTop (nhds 0) := by
  obtain ⟨lam, R, hlam0, hlam_half, hR2, hAcond, hBcond⟩ := exists_mediumCut_param hσ
  refine ⟨R, hR2, ?_⟩
  have hpA := tendsto_medium_cut_connected_sum_zero hS hα hlam0 hR2 hAcond
  have hpB := tendsto_medium_cut_keyUnion_sum_zero hS hα hσ hP_lin hlam0 hlam_half hBcond
  have hsum := hpB.add hpA
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards with n
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    obtain ⟨hK1, hKP⟩ := hS.1.1 n (by omega)
    have hsub1 : Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)) ⊆
        Finset.Icc 1 (keyCutCutoff n (K n) (P n)) :=
      Finset.Icc_subset_Icc_left (by omega)
    have hsub2 : Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)) ⊆
        Finset.Icc (R + 1) (n / 2) :=
      Finset.Icc_subset_Icc_right (min_le_right _ _)
    have hpt : ∀ r ∈ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)),
        (n.choose r : ℝ) *
            (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
              (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)) ≤
          (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                {ω | (keyUnion (prefixVertFinset n r) ω).card ≤
                  Nat.floor (lam * (r : ℝ) * (K n : ℝ))} *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) +
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
              Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
                ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1)) := by
      intro r hr
      have hrn : r ≤ n := ((Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)).trans
        (Nat.div_le_self n 2)
      have hpref_ne : (prefixVertFinset n r).Nonempty := by
        rw [← Finset.card_pos, card_prefixVertFinset hrn]
        have := (Finset.mem_Icc.mp hr).1
        omega
      have htwo := keyRingAssignmentMeasure_real_isolatedComponentEvent_le_two_piece
        (V := Fin n) (W := Fin (P n)) (K := K n)
        (by simpa using (show 1 ≤ P n by omega)) (by simpa using hKP)
        hpref_ne (Nat.floor (lam * (r : ℝ) * (K n : ℝ)))
      rw [Fintype.card_fin, Fintype.card_fin, card_prefixVertFinset hrn] at htwo
      have hm := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (n.choose r))
      linarith
    calc (∑ r ∈ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)),
            (n.choose r : ℝ) *
              (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                (isolatedComponentEvent (Fin (P n)) (prefixVertFinset n r)))
        ≤ ∑ r ∈ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)),
            ((n.choose r : ℝ) *
                (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                  {ω | (keyUnion (prefixVertFinset n r) ω).card ≤
                    Nat.floor (lam * (r : ℝ) * (K n : ℝ))} *
                Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ))) +
              (n.choose r : ℝ) *
                (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                  (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
                Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
                  ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1))) :=
          Finset.sum_le_sum hpt
      _ = (∑ r ∈ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)),
              (n.choose r : ℝ) *
                (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                  {ω | (keyUnion (prefixVertFinset n r) ω).card ≤
                    Nat.floor (lam * (r : ℝ) * (K n : ℝ))} *
                Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))) +
            ∑ r ∈ Finset.Icc (R + 1) (keyCutCutoff n (K n) (P n)),
              (n.choose r : ℝ) *
                (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                  (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
                Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
                  ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1)) :=
          Finset.sum_add_distrib
      _ ≤ (∑ r ∈ Finset.Icc 1 (keyCutCutoff n (K n) (P n)),
              (n.choose r : ℝ) *
                (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                  {ω | (keyUnion (prefixVertFinset n r) ω).card ≤
                    Nat.floor (lam * (r : ℝ) * (K n : ℝ))} *
                Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) ^ (2 : ℕ) / (P n : ℝ)))) +
            ∑ r ∈ Finset.Icc (R + 1) (n / 2),
              (n.choose r : ℝ) *
                (keyRingAssignmentMeasure (Fin n) (Fin (P n)) (K n)).real
                  (inducedConnectedEvent (Fin (P n)) (prefixVertFinset n r)) *
                Real.exp (-((n - r : ℕ) : ℝ) * ((K n : ℝ) / (P n : ℝ)) *
                  ((Nat.floor (lam * (r : ℝ) * (K n : ℝ)) : ℝ) + 1)) :=
          add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by positivity)

end MediumCuts

end SimpleGraph
