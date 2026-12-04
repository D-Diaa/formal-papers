module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.BufferSynchronization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Rate Zero-Buffered Binary Deletion Codes Approaching Capacity `1`

This file combines the zero-buffer synchronization framework of
`PaperLib.InformationTheory.ListDecodableDeletionCode.BufferSynchronization` with outer
Reed–Solomon codes over finite field extensions of size `q ^ ⌈1 / ε⌉₊` and greedy window-dense
binary `(40 * √ε)`-deletion inner codes to construct binary `ε`-deletion codes of rate
`1 - O(√ε log₂(1 / ε))`:

* `TauCeti.exists_binary_highRate_bufferConcat_fracDeletionCode`: for every `ε ∈ (0, 1 / 10 ^ 8]`,
  every `q : ℕ` with `1 / √ε ≤ q`, and every finite field `F` of cardinality `q ^ ⌈1 / ε⌉₊`,
  constructs a nonempty zero-buffered binary `ε`-deletion code of rate at least
  `1 - 250 * √ε * log₂(1 / ε)` equipped with exact unique two-stage decoding via
  `TauCeti.bufferConcatDecode`.
-/

@[expose] public section

namespace TauCeti

private lemma logb_add_three_le_half_sqrt_mul {m : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 10 ^ 8) (hm_ge : 13 / ε ≤ (m : ℝ)) :
    Real.logb 2 (m : ℝ) + 3 ≤ (1 / 2) * Real.sqrt ε * (m : ℝ) := by
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_le : Real.sqrt ε ≤ 1 / 10000 := by
    have h1 : (1 / 10 ^ 8 : ℝ) = (1 / 10000 : ℝ) ^ 2 := by norm_num
    rw [h1] at hε_hi
    exact (Real.sqrt_le_sqrt hε_hi).trans_eq (Real.sqrt_sq (by positivity))
  have hsq_eps : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
  have hsqm_ge : 13 / Real.sqrt ε ≤ Real.sqrt ε * (m : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hm_ge hsq_pos.le
    have hrew : Real.sqrt ε * (13 / ε) = 13 / Real.sqrt ε := by
      rw [eq_div_iff hsq_pos.ne']
      calc
        Real.sqrt ε * (13 / ε) * Real.sqrt ε
          = (Real.sqrt ε * Real.sqrt ε) * (13 / ε) := by ring
        _ = ε * (13 / ε) := by rw [hsq_eps]
        _ = 13 := by field_simp
    linarith
  have hsqm_inv : 13 * (1 / Real.sqrt ε) ≤ Real.sqrt ε * (m : ℝ) := by
    rw [← div_eq_mul_one_div]; exact hsqm_ge
  have hsqm_num : (130000 : ℝ) ≤ Real.sqrt ε * (m : ℝ) := by
    have hinv : (10000 : ℝ) ≤ 1 / Real.sqrt ε := (le_div_iff₀ hsq_pos).mpr (by linarith)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  have hlog_split : Real.log (m : ℝ) =
      Real.log ((m : ℝ) * (Real.sqrt ε / 8)) + Real.log (8 / Real.sqrt ε) := by
    have hprod : (m : ℝ) * (Real.sqrt ε / 8) * (8 / Real.sqrt ε) = (m : ℝ) := by field_simp
    rw [← Real.log_mul (by positivity) (by positivity), hprod]
  have hlog1 : Real.log ((m : ℝ) * (Real.sqrt ε / 8)) ≤ (1 / 8) * Real.sqrt ε * (m : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) * (Real.sqrt ε / 8) by positivity)
    linarith
  have hlog2 : Real.log (8 / Real.sqrt ε) ≤ (1 / 65) * Real.sqrt ε * (m : ℝ) := by
    have hrt_le : Real.sqrt (8 / Real.sqrt ε) ≤ (1 / 10) * (1 / Real.sqrt ε) := by
      have hsq1 : 8 / Real.sqrt ε ≤ ((1 / 10) * (1 / Real.sqrt ε)) ^ 2 := by
        have hinv : (10000 : ℝ) ≤ 1 / Real.sqrt ε := (le_div_iff₀ hsq_pos).mpr (by linarith)
        have hexp : 8 / Real.sqrt ε = 8 * (1 / Real.sqrt ε) := by ring
        have hrhs : ((1 / 10) * (1 / Real.sqrt ε)) ^ 2 =
            (1 / 100) * (1 / Real.sqrt ε) * (1 / Real.sqrt ε) := by ring
        rw [hexp, hrhs]
        nlinarith
      exact (Real.sqrt_le_sqrt hsq1).trans_eq (Real.sqrt_sq (by positivity))
    have hlog_rt : Real.log (8 / Real.sqrt ε) = 2 * Real.log (Real.sqrt (8 / Real.sqrt ε)) := by
      have h := Real.log_sqrt (show (0 : ℝ) ≤ 8 / Real.sqrt ε by positivity)
      linarith
    have hsub := Real.log_le_sub_one_of_pos
      (show 0 < Real.sqrt (8 / Real.sqrt ε) by positivity)
    linarith
  have hlog_m : Real.log (m : ℝ) ≤ (1 / 6) * Real.sqrt ε * (m : ℝ) := by linarith
  have hlogb_m : Real.logb 2 (m : ℝ) ≤ (1 / 3) * Real.sqrt ε * (m : ℝ) := by
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [Real.logb, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

private lemma inner_windowDense_for_highRate {q : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 10 ^ 8) (hq_ge : 1 / Real.sqrt ε ≤ (q : ℝ))
    {F : Type*} [Fintype F] (hF_card : Fintype.card F = q ^ ⌈1 / ε⌉₊) :
    let δ := 40 * Real.sqrt ε
    let h := ⌈1 / ε⌉₊
    let ρ_in := 1 - 2 * Real.qaryEntropyBase 2 δ - Real.sqrt ε
    let m := ⌈((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in⌉₊
    3 / 4 ≤ ρ_in ∧ ρ_in ≤ 1 ∧ 2 ≤ m ∧ 2 / Real.sqrt ε ≤ (m : ℝ) ∧ 13 / ε ≤ (m : ℝ) ∧
    ∃ Ein : Fin q × F → Fin m → Bool,
      Function.Injective Ein ∧
      (∀ p : Fin q × F, IsWindowDenseWord ⌊10 * Real.sqrt ε * (m : ℝ)⌋₊
        ⌈(⌊10 * Real.sqrt ε * (m : ℝ)⌋₊ : ℝ) / 10⌉₊ (Ein p)) ∧
      IsFracDeletionCode δ
        ((Finset.univ.image Ein : Finset (Fin m → Bool)) : Set (Fin m → Bool)) := by
  classical
  intro δ h ρ_in m
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_le : Real.sqrt ε ≤ 1 / 10000 := by
    have h1 : (1 / 10 ^ 8 : ℝ) = (1 / 10000 : ℝ) ^ 2 := by norm_num
    rw [h1] at hε_hi
    exact (Real.sqrt_le_sqrt hε_hi).trans_eq (Real.sqrt_sq (by positivity))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_128 : δ ≤ 1 / 128 := by dsimp [δ]; linarith
  have hh_δ : Real.qaryEntropyBase 2 δ ≤ 9 / 128 := by
    have hmono : Real.qaryEntropyBase 2 δ ≤ Real.qaryEntropyBase 2 (1 / 128) := by
      rcases eq_or_lt_of_le hδ_le_128 with heq | hlt
      · rw [heq]
      · exact (Real.qaryEntropyBase_strictMonoOn (by norm_num)
          ⟨hδ_pos.le, by norm_num; linarith⟩ ⟨by positivity, by norm_num⟩ hlt).le
    have h128 := qaryEntropyBase_two_le (δ := 1 / 128) (by positivity) (by norm_num)
    have hlog128 : Real.logb 2 (1 / (1 / 128 : ℝ)) = 7 := by
      have : (1 / (1 / 128 : ℝ)) = (2 : ℝ) ^ (7 : ℝ) := by norm_num
      rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlog128] at h128; linarith
  have hρ_ge : 3 / 4 ≤ ρ_in := by dsimp [ρ_in]; linarith
  have hρ_le1 : ρ_in ≤ 1 := by
    have hnn := Real.qaryEntropyBase_nonneg 2 hδ_pos.le (by linarith)
    dsimp [ρ_in]; linarith
  have hq_10000 : (10000 : ℝ) ≤ (q : ℝ) := by
    have hinv : (10000 : ℝ) ≤ 1 / Real.sqrt ε := (le_div_iff₀ hsq_pos).mpr (by linarith)
    linarith
  have hlogq_ge13 : (13 : ℝ) ≤ Real.logb 2 (q : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    linarith [show (2 : ℝ) ^ (13 : ℝ) = 8192 by norm_num]
  have hm_ge_13 : 13 / ε ≤ (m : ℝ) := by
    have hh_ge : 1 / ε ≤ ((h + 1 : ℕ) : ℝ) := by
      have hc : 1 / ε ≤ (h : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have h1 : 13 / ε ≤ ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in := by
      rw [le_div_iff₀ (by linarith)]
      have hm1 := mul_le_mul hh_ge hlogq_ge13 (by norm_num) (Nat.cast_nonneg _)
      have hrew : (1 / ε) * 13 = 13 / ε := by ring
      nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hm_ge2 : 2 ≤ m := by
    have h1 : (10 ^ 8 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    have h13 : 13 * (1 / ε) ≤ (m : ℝ) := by rw [← div_eq_mul_one_div]; exact hm_ge_13
    exact Nat.cast_le.mp (show ((2 : ℕ) : ℝ) ≤ (m : ℝ) by push_cast; linarith)
  have hm_ge_2sq : 2 / Real.sqrt ε ≤ (m : ℝ) := by
    have h1 : 2 / Real.sqrt ε ≤ 13 / ε := by
      rw [div_le_div_iff₀ hsq_pos hε0]
      have hsq_eps : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
      nlinarith
    exact h1.trans hm_ge_13
  let w_len := ⌊10 * Real.sqrt ε * (m : ℝ)⌋₊
  have hw_gt : 9 * Real.sqrt ε * (m : ℝ) ≤ (w_len : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (10 * Real.sqrt ε * (m : ℝ))
    have hsqm : (2 : ℝ) ≤ Real.sqrt ε * (m : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hm_ge_2sq hsq_pos.le
      have hr : Real.sqrt ε * (2 / Real.sqrt ε) = 2 := by field_simp
      linarith
    dsimp [w_len]; linarith
  have hw_pos : 1 ≤ w_len := by
    have hsqm : (2 : ℝ) ≤ Real.sqrt ε * (m : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hm_ge_2sq hsq_pos.le
      have hr : Real.sqrt ε * (2 / Real.sqrt ε) = 2 := by field_simp
      linarith
    exact Nat.cast_le.mp (show ((1 : ℕ) : ℝ) ≤ (w_len : ℝ) by push_cast; linarith)
  have hw_le_m : w_len ≤ m := by
    have hfl := Nat.floor_le (show (0 : ℝ) ≤ 10 * Real.sqrt ε * (m : ℝ) by positivity)
    exact Nat.cast_le.mp (hfl.trans (by nlinarith))
  have hlog3 := logb_add_three_le_half_sqrt_mul hε0 hε_hi hm_ge_13
  have hprob : (m : ℝ) * (2 : ℝ) ^ (-(w_len : ℝ) / 2) ≤ 1 / 8 := by
    have hexp_le : Real.logb 2 (m : ℝ) + 3 ≤ (w_len : ℝ) / 2 := by linarith
    have hrpow := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hexp_le
    rw [Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num)
        (by exact_mod_cast (lt_of_lt_of_le zero_lt_two hm_ge2)),
      show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] at hrpow
    have hpos_w : 0 < (2 : ℝ) ^ ((w_len : ℝ) / 2) := by positivity
    have hrew : (2 : ℝ) ^ (-(w_len : ℝ) / 2) = 1 / (2 : ℝ) ^ ((w_len : ℝ) / 2) := by
      rw [show -(w_len : ℝ) / 2 = -((w_len : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), one_div]
    rw [hrew, mul_one_div, div_le_div_iff₀ hpos_w (by norm_num)]
    linarith
  rcases exists_windowDense_fracDeletionCode hm_ge2 hw_pos hw_le_m hδ_pos (by linarith) hprob with
    ⟨hCin_ne, hCin_wd, hCin_del, hCin_rate⟩
  let Cin := greedyFracDeletionCode ⌈(1 - δ) * (m : ℝ)⌉₊
    (windowDenseFinset m w_len ⌈(w_len : ℝ) / 10⌉₊)
  have hcard_ge : q * q ^ h ≤ Cin.card := by
    rw [blockCodeRate_of_card_two Fintype.card_bool] at hCin_rate
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hm_ge2)
    have hpen_le : (Real.logb 2 (δ * (m : ℝ) + 1) + 3) / (m : ℝ) ≤ Real.sqrt ε := by
      rw [div_le_iff₀ hm_pos]
      have hd_m : δ * (m : ℝ) + 1 ≤ (m : ℝ) := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        nlinarith
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hd_m
      nlinarith
    have hlog_ge : Real.logb 2 ((q * q ^ h : ℕ) : ℝ) ≤ Real.logb 2 (Cin.card : ℝ) := by
      have h1 : ρ_in * (m : ℝ) ≤ Real.logb 2 (Cin.card : ℝ) := by
        have hr := (le_div_iff₀ hm_pos).mp hCin_rate
        dsimp [ρ_in]; nlinarith
      have h2 : ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) ≤ ρ_in * (m : ℝ) := by
        have hc : ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in ≤ (m : ℝ) := Nat.le_ceil _
        have hm2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ ρ_in by linarith)
        have hrew : ρ_in * (((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in) =
            ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) := by
          have : ρ_in ≠ 0 := by linarith
          field_simp
        linarith
      have h3 : Real.logb 2 ((q * q ^ h : ℕ) : ℝ) =
          ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) := by
        have hqp : q * q ^ h = q ^ (h + 1) := (pow_succ' q h).symm
        rw [hqp, Nat.cast_pow, ← Real.rpow_natCast,
          Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
      linarith
    have hCin_pos : (0 : ℝ) < (Cin.card : ℝ) := by exact_mod_cast hCin_ne.card_pos
    have hqq_pos : (0 : ℝ) < ((q * q ^ h : ℕ) : ℝ) := by
      have hq_pos : 1 ≤ q := Nat.cast_le.mp (show ((1 : ℕ) : ℝ) ≤ q by push_cast; linarith)
      exact_mod_cast Nat.mul_pos hq_pos (Nat.one_le_pow h q hq_pos)
    have hr := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hlog_ge
    rw [Real.rpow_logb (by norm_num) (by norm_num) hqq_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hCin_pos] at hr
    exact Nat.cast_le.mp hr
  have hdom_card : Fintype.card (Fin q × F) ≤ Fintype.card Cin := by
    rw [Fintype.card_prod, Fintype.card_fin, hF_card, Fintype.card_coe]
    exact hcard_ge
  let embSub : Fin q × F → Cin :=
    (Fintype.equivFin Cin).symm ∘ Fin.castLE hdom_card ∘ Fintype.equivFin (Fin q × F)
  let Ein : Fin q × F → Fin m → Bool := Subtype.val ∘ embSub
  have hEin_inj : Function.Injective Ein :=
    Subtype.val_injective.comp ((Fintype.equivFin Cin).symm.injective.comp
      ((Fin.castLE_injective hdom_card).comp (Fintype.equivFin _).injective))
  have hsub_Cin : (Finset.univ.image Ein : Set (Fin m → Bool)) ⊆ (Cin : Set (Fin m → Bool)) := by
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨p, _, rfl⟩
    exact (embSub p).2
  exact ⟨hρ_ge, hρ_le1, hm_ge2, hm_ge_2sq, hm_ge_13, Ein, hEin_inj,
    fun p ↦ hCin_wd (Ein p) (embSub p).2, hCin_del.subset hsub_Cin⟩

private lemma highRate_poly_factor {s L ρ_in : ℝ}
    (hs0 : 0 < s) (hs_le : s ≤ 1 / 10000) (hL : 26 < L)
    (hρ_pos : 0 < ρ_in) (hρ_tight : 1 - 91 * s * L ≤ ρ_in) :
    (1 - 250 * s * L) * ((1 + 41 * s) * (1 + s)) ≤
      (1 - 24 * s) * (1 - s) * ρ_in := by
  by_cases hpos_lhs : 1 - 250 * s * L ≤ 0
  · have hrhs_nn : 0 ≤ (1 - 24 * s) * (1 - s) * ρ_in :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hρ_pos.le
    exact (mul_nonpos_of_nonpos_of_nonneg hpos_lhs (by positivity)).trans hrhs_nn
  · set u := s * L
    have hu_pos : 0 < u := mul_pos hs0 (by linarith)
    have hs_u : 26 * s ≤ u := by dsimp [u]; nlinarith
    have hpos : 0 < 1 - 250 * u := by dsimp [u]; linarith [lt_of_not_ge hpos_lhs]
    have hlhs_le : (1 - 250 * s * L) * ((1 + 41 * s) * (1 + s)) ≤
        (1 - 250 * u) * (1 + 2 * u) := by
      have h1 : (1 + 41 * s) * (1 + s) ≤ 1 + 2 * u := by nlinarith
      have heq : 1 - 250 * s * L = 1 - 250 * u := by dsimp [u]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left h1 hpos.le
    have h1 : 1 - 25 * s ≤ (1 - 24 * s) * (1 - s) := by nlinarith
    have h91_nn : 0 ≤ 1 - 91 * u := by linarith
    have hρ_u : 1 - 91 * u ≤ ρ_in := by dsimp [u]; linarith
    have h2 : (1 - 25 * s) * (1 - 91 * u) ≤ (1 - 24 * s) * (1 - s) * ρ_in :=
      mul_le_mul h1 hρ_u h91_nn (by linarith)
    nlinarith

private lemma highRate_bufferConcat_rate_calc {q : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 10 ^ 8)
    (hsq_pos : 0 < Real.sqrt ε) (hsq_le : Real.sqrt ε ≤ 1 / 10000)
    (hq_10000 : (10000 : ℝ) ≤ (q : ℝ))
    (hρ_ge : 3 / 4 ≤ 1 - 2 * Real.qaryEntropyBase 2 (40 * Real.sqrt ε) - Real.sqrt ε)
    (hρ_le1 : 1 - 2 * Real.qaryEntropyBase 2 (40 * Real.sqrt ε) - Real.sqrt ε ≤ 1)
    (hm_ge_2sq : 2 / Real.sqrt ε ≤
      (⌈((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) /
        (1 - 2 * Real.qaryEntropyBase 2 (40 * Real.sqrt ε) - Real.sqrt ε)⌉₊ : ℝ))
    (hN_pos : 1 ≤ q * ⌈((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) /
        (1 - 2 * Real.qaryEntropyBase 2 (40 * Real.sqrt ε) - Real.sqrt ε)⌉₊ +
      (q - 1) * ⌈40 * Real.sqrt ε *
        (⌈((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) /
          (1 - 2 * Real.qaryEntropyBase 2 (40 * Real.sqrt ε) - Real.sqrt ε)⌉₊ : ℝ)⌉₊) :
    let δ := 40 * Real.sqrt ε
    let h := ⌈1 / ε⌉₊
    let ρ_in := 1 - 2 * Real.qaryEntropyBase 2 δ - Real.sqrt ε
    let m := ⌈((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in⌉₊
    let B := ⌈δ * (m : ℝ)⌉₊
    let k := ⌈(1 - 24 * Real.sqrt ε) * (q : ℝ)⌉₊
    1 - 250 * Real.sqrt ε * Real.logb 2 (1 / ε) ≤
      Real.logb 2 ((q ^ (h * k) : ℕ) : ℝ) / ((q * m + (q - 1) * B : ℕ) : ℝ) := by
  intro δ h ρ_in m B k
  set L := Real.logb 2 (1 / ε)
  have hρ_pos : 0 < ρ_in := by change 0 < 1 - _ - _; linarith
  have hL_gt26 : (26 : ℝ) < L := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    have h1 : (10 ^ 8 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    linarith [show (2 : ℝ) ^ (26 : ℝ) = 67108864 by norm_num]
  have hρ_tight : 1 - 91 * Real.sqrt ε * L ≤ ρ_in := by
    have hh2 := qaryEntropyBase_two_le (δ := 40 * Real.sqrt ε) (by positivity) (by linarith)
    have hlog_δ : Real.logb 2 (1 / (40 * Real.sqrt ε)) ≤ L := by
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) hε0]
      have hsq_eps : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
      nlinarith
    have hm1 := mul_le_mul_of_nonneg_left hlog_δ (show (0 : ℝ) ≤ 40 * Real.sqrt ε by positivity)
    have hsqL : Real.sqrt ε * 26 ≤ Real.sqrt ε * L :=
      mul_le_mul_of_nonneg_left hL_gt26.le hsq_pos.le
    change 1 - 91 * Real.sqrt ε * L ≤
      1 - 2 * Real.qaryEntropyBase 2 (40 * Real.sqrt ε) - Real.sqrt ε
    linarith
  have hlogq_ge13 : (13 : ℝ) ≤ Real.logb 2 (q : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    linarith [show (2 : ℝ) ^ (13 : ℝ) = 8192 by norm_num]
  have hlog_card : Real.logb 2 ((q ^ (h * k) : ℕ) : ℝ) =
      (h : ℝ) * (k : ℝ) * Real.logb 2 (q : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
    push_cast; ring
  have hk_ge : (1 - 24 * Real.sqrt ε) * (q : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hh_ratio : (1 - Real.sqrt ε) * ((h + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by
    have hc : 1 / ε ≤ (h : ℝ) := Nat.le_ceil _
    have h1 : 1 ≤ (h : ℝ) * ε := (div_le_iff₀ hε0).mp hc
    have hsq_eps : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
    push_cast; nlinarith
  have hm_ub : (m : ℝ) * ρ_in ≤
      ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) * (1 + Real.sqrt ε) := by
    have hlt := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in by positivity)
    have hm1 := mul_le_mul_of_nonneg_right hlt.le hρ_pos.le
    have hrew : (((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in + 1) * ρ_in =
        ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) + ρ_in := by
      have : ρ_in ≠ 0 := hρ_pos.ne'
      field_simp
    have h1_le : ρ_in ≤ ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) * Real.sqrt ε := by
      have hh_ge : 1 / ε ≤ ((h + 1 : ℕ) : ℝ) := by
        have hc : 1 / ε ≤ (h : ℝ) := Nat.le_ceil _
        push_cast; linarith
      have hsq_eps : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε0.le
      have hp : 1 / Real.sqrt ε ≤ ((h + 1 : ℕ) : ℝ) * Real.sqrt ε := by
        have hm2 := mul_le_mul_of_nonneg_right hh_ge hsq_pos.le
        have hr : (1 / ε) * Real.sqrt ε = 1 / Real.sqrt ε := by
          rw [eq_div_iff hsq_pos.ne']
          calc
            1 / ε * Real.sqrt ε * Real.sqrt ε
              = (1 / ε) * (Real.sqrt ε * Real.sqrt ε) := by ring
            _ = (1 / ε) * ε := by rw [hsq_eps]
            _ = 1 := by field_simp
        linarith
      have hinv : (10000 : ℝ) ≤ 1 / Real.sqrt ε := (le_div_iff₀ hsq_pos).mpr (by linarith)
      have hmul_ge := mul_le_mul hlogq_ge13 hp (by positivity) (by linarith)
      have hassoc : Real.logb 2 (q : ℝ) * (((h + 1 : ℕ) : ℝ) * Real.sqrt ε) =
          ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) * Real.sqrt ε := by ring
      have hρ_le1' : ρ_in ≤ 1 := hρ_le1
      linarith
    change (⌈((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in⌉₊ : ℝ) * ρ_in ≤ _
    linarith
  have hB_ub : (B : ℝ) ≤ 41 * Real.sqrt ε * (m : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 40 * Real.sqrt ε * (m : ℝ) by positivity)
    have hsqm : (2 : ℝ) ≤ Real.sqrt ε * (m : ℝ) := by
      have hm2 := mul_le_mul_of_nonneg_left hm_ge_2sq hsq_pos.le
      have hr : Real.sqrt ε * (2 / Real.sqrt ε) = 2 := by field_simp
      change Real.sqrt ε * (2 / Real.sqrt ε) ≤ Real.sqrt ε * (m : ℝ) at hm2
      linarith
    change (⌈40 * Real.sqrt ε * (m : ℝ)⌉₊ : ℝ) ≤ 41 * Real.sqrt ε * (m : ℝ)
    linarith
  have hN_ub : ((q * m + (q - 1) * B : ℕ) : ℝ) * ρ_in ≤
      (q : ℝ) * ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) *
        ((1 + 41 * Real.sqrt ε) * (1 + Real.sqrt ε)) := by
    have hnat : q * m + (q - 1) * B ≤ q * (m + B) := by
      have : (q - 1) * B ≤ q * B := Nat.mul_le_mul_right B (Nat.sub_le q 1)
      linarith [Nat.left_distrib q m B]
    have hr1 : ((q * m + (q - 1) * B : ℕ) : ℝ) ≤
        (q : ℝ) * (m : ℝ) * (1 + 41 * Real.sqrt ε) := by
      have hc : ((q * m + (q - 1) * B : ℕ) : ℝ) ≤ (q : ℝ) * ((m : ℝ) + (B : ℝ)) := by
        exact_mod_cast hnat
      have hm1 := mul_le_mul_of_nonneg_left hB_ub (Nat.cast_nonneg q)
      linarith
    calc
      ((q * m + (q - 1) * B : ℕ) : ℝ) * ρ_in
        ≤ ((q : ℝ) * (m : ℝ) * (1 + 41 * Real.sqrt ε)) * ρ_in :=
          mul_le_mul_of_nonneg_right hr1 hρ_pos.le
      _ = (q : ℝ) * (1 + 41 * Real.sqrt ε) * ((m : ℝ) * ρ_in) := by ring
      _ ≤ (q : ℝ) * (1 + 41 * Real.sqrt ε) *
            (((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) * (1 + Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_left hm_ub (by positivity)
      _ = (q : ℝ) * ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) *
            ((1 + 41 * Real.sqrt ε) * (1 + Real.sqrt ε)) := by ring
  have hnum_lb : (q : ℝ) * ((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) *
      ((1 - 24 * Real.sqrt ε) * (1 - Real.sqrt ε) * ρ_in) ≤
      (h : ℝ) * (k : ℝ) * Real.logb 2 (q : ℝ) * ρ_in := by
    have h1 : ((h + 1 : ℕ) : ℝ) * (1 - Real.sqrt ε) ≤ (h : ℝ) := by linarith
    have h2 : (q : ℝ) * (1 - 24 * Real.sqrt ε) ≤ (k : ℝ) := by linarith
    have hhk : ((h + 1 : ℕ) : ℝ) * (1 - Real.sqrt ε) *
        ((q : ℝ) * (1 - 24 * Real.sqrt ε)) ≤ (h : ℝ) * (k : ℝ) :=
      mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (by linarith))
        (Nat.cast_nonneg (α := ℝ) h)
    have hlogq_nn : (0 : ℝ) ≤ Real.logb 2 (q : ℝ) := by linarith
    have hm1 := mul_le_mul_of_nonneg_right hhk (mul_nonneg hlogq_nn hρ_pos.le)
    linarith
  have hpoly := highRate_poly_factor hsq_pos hsq_le hL_gt26 hρ_pos hρ_tight
  rw [hlog_card, le_div_iff₀ (by exact_mod_cast hN_pos)]
  by_cases hneg : 1 - 250 * Real.sqrt ε * L ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg
      (Nat.cast_nonneg (α := ℝ) (q * m + (q - 1) * B))).trans (by positivity)
  · have hpos : 0 < 1 - 250 * Real.sqrt ε * L := lt_of_not_ge hneg
    have hstep := mul_le_mul_of_nonneg_left hN_ub hpos.le
    have hlogq_nn : (0 : ℝ) ≤ Real.logb 2 (q : ℝ) := by linarith
    have hstep2 := mul_le_mul_of_nonneg_left hpoly
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) q)
        (Nat.cast_nonneg (α := ℝ) (h + 1))) hlogq_nn)
    have hchain : (1 - 250 * Real.sqrt ε * L) *
        (((q * m + (q - 1) * B : ℕ) : ℝ) * ρ_in) ≤
        ((h : ℝ) * (k : ℝ) * Real.logb 2 (q : ℝ)) * ρ_in := by linarith
    exact le_of_mul_le_mul_right (by linarith) hρ_pos

/-- Concatenating an outer Reed–Solomon code over a finite field `F` of size `q ^ ⌈1 / ε⌉₊`
(`1 / √ε ≤ q`, `ε ∈ (0, 1 / 10 ^ 8]`) with a greedy window-dense `(40 * √ε)`-deletion inner code
and `⌈40 * √ε * m⌉₊`-bit `false` buffers produces a nonempty binary `ε`-deletion code of rate at
least `1 - 250 * √ε * log₂(1 / ε)`, equipped with exact unique two-stage decoding via
`bufferConcatDecode`. -/
theorem exists_binary_highRate_bufferConcat_fracDeletionCode (F : Type*) [Field F] [Fintype F]
    {q : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 10 ^ 8)
    (hq_ge : 1 / Real.sqrt ε ≤ (q : ℝ)) (hF_card : Fintype.card F = q ^ ⌈1 / ε⌉₊) :
    let δ := 40 * Real.sqrt ε
    let h := ⌈1 / ε⌉₊
    let ρ_in := 1 - 2 * Real.qaryEntropyBase 2 δ - Real.sqrt ε
    let m := ⌈((h + 1 : ℕ) : ℝ) * Real.logb 2 (q : ℝ) / ρ_in⌉₊
    let B := ⌈δ * (m : ℝ)⌉₊
    let k := ⌈(1 - 24 * Real.sqrt ε) * (q : ℝ)⌉₊
    ∃ (α_loc : Fin q → F)
      (Ein : Fin q × F → Fin m → Bool) (Cout : Finset (Fin q → F)),
      let C := zeroBufferedFinset B Cout Ein
      Function.Injective α_loc ∧
      (Cout : Set (Fin q → F)) ⊆ reedSolomonCode α_loc k ∧
      C.Nonempty ∧
      1 ≤ q * m + (q - 1) * B ∧
      IsFracDeletionCode ε
        (C : Set (Fin (q * m + (q - 1) * B) → Bool)) ∧
      1 - 250 * Real.sqrt ε * Real.logb 2 (1 / ε) ≤ blockCodeRate C ∧
      ∀ c ∈ Cout, ∀ y ∈ fracDeletionOutputs ε (zeroBufferedWord B fun i ↦ Ein (i, c i)),
        bufferConcatDecode ⌈20 * Real.sqrt ε * (m : ℝ)⌉₊ α_loc k Ein y = some c := by
  classical
  intro δ h ρ_in m B k
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_le : Real.sqrt ε ≤ 1 / 10000 := by
    have h1 : (1 / 10 ^ 8 : ℝ) = (1 / 10000 : ℝ) ^ 2 := by norm_num
    rw [h1] at hε_hi
    exact (Real.sqrt_le_sqrt hε_hi).trans_eq (Real.sqrt_sq (by positivity))
  have hδ_half : 40 * Real.sqrt ε < 1 / 2 := by linarith
  rcases inner_windowDense_for_highRate hε0 hε_hi hq_ge hF_card with
    ⟨hρ_ge, hρ_le1, hm_ge2, hm_ge_2sq, hm_ge_13, Ein, hEin_inj, hwd, hCin⟩
  have hq_10000 : (10000 : ℝ) ≤ (q : ℝ) := by
    have hinv : (10000 : ℝ) ≤ 1 / Real.sqrt ε := (le_div_iff₀ hsq_pos).mpr (by linarith)
    linarith
  have hq_pos : 1 ≤ q := Nat.cast_le.mp (show ((1 : ℕ) : ℝ) ≤ q by push_cast; linarith)
  have hh_pos : 1 ≤ h := Nat.ceil_pos.mpr (by positivity)
  have hq_le_F : q ≤ Fintype.card F := by
    rw [hF_card]
    calc
      q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ h := Nat.pow_le_pow_right hq_pos hh_pos
  let α_loc : Fin q → F := (Fintype.equivFin F).symm ∘ Fin.castLE hq_le_F
  have hα_inj : Function.Injective α_loc :=
    (Fintype.equivFin F).symm.injective.comp (Fin.castLE_injective hq_le_F)
  have h1_le_sqq : 1 ≤ Real.sqrt ε * (q : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hq_ge hsq_pos.le
    have hr : Real.sqrt ε * (1 / Real.sqrt ε) = 1 := by field_simp
    linarith
  have hk_5sq : (k : ℝ) + 5 * Real.sqrt ε * (q : ℝ) ≤ (q : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 - 24 * Real.sqrt ε) * (q : ℝ) by nlinarith)
    dsimp [k]; linarith
  have hk_le_q : k ≤ q := Nat.cast_le.mp (by nlinarith : (k : ℝ) ≤ (q : ℝ))
  let rsEnc : (Fin k → F) → (Fin q → F) :=
    fun g ↦ grsEvalLinearMap α_loc 1 k ((Polynomial.degreeLTEquiv F k).symm g)
  have hrs_inj : Function.Injective rsEnc :=
    (injective_grsEvalLinearMap hα_inj 1 (by simpa [Fintype.card_fin] using hk_le_q)).comp
      (Polynomial.degreeLTEquiv F k).symm.injective
  let Cout : Finset (Fin q → F) := Finset.univ.image rsEnc
  have hCout_card : Cout.card = (Fintype.card F) ^ k := by
    rw [Finset.card_image_of_injective _ hrs_inj, Finset.card_univ, Fintype.card_pi]
    simp
  have hCout_sub : (Cout : Set (Fin q → F)) ⊆ reedSolomonCode α_loc k := by
    intro c hc
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨g, _, rfl⟩
    rw [reedSolomonCode_def, grsCode_def]
    exact LinearMap.mem_range_self _ _
  let C := zeroBufferedFinset B Cout Ein
  have hC_card : C.card = q ^ (h * k) := by
    rw [card_zeroBufferedFinset_eq B Cout hEin_inj, hCout_card, hF_card, ← pow_mul]
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by
    rw [hC_card]; exact Nat.one_le_pow (h * k) q hq_pos)
  have hN_pos : 1 ≤ q * m + (q - 1) * B :=
    le_trans (Nat.mul_pos hq_pos (lt_of_lt_of_le zero_lt_two hm_ge2)) (Nat.le_add_right _ _)
  have hdel : IsFracDeletionCode ε (C : Set (Fin (q * m + (q - 1) * B) → Bool)) :=
    isFracDeletionCode_zeroBufferedFinset hε0 hδ_half hm_ge_2sq hα_inj hk_5sq
      hEin_inj hwd hCin hCout_sub
  refine ⟨α_loc, Ein, Cout, hα_inj, hCout_sub, hC_ne, hN_pos, hdel, ?_, fun c hc y hy ↦
    bufferConcatDecode_eq_some hε0 hδ_half hm_ge_2sq hα_inj hk_5sq hEin_inj hwd hCin
      (hCout_sub hc) hy⟩
  rw [blockCodeRate_of_card_two Fintype.card_bool, hC_card]
  exact highRate_bufferConcat_rate_calc hε0 hε_hi hsq_pos hsq_le hq_10000 hρ_ge hρ_le1
    hm_ge_2sq hN_pos

end TauCeti
