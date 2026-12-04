module

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinConcentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinHaar
import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinSeries

/-!
# Small-Deviation Empirical $W_1$ Tail Concentration under Light Tails

This module proves the small-deviation regime `0 < x ≤ 1` of the Fournier–Guillin empirical
$1$-Wasserstein concentration theorem
(`PaperLib.MeasureTheory.fournierGuillin_small_deviation_prob_le`).
-/

public section

noncomputable section

open MeasureTheory Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib.MeasureTheory

section SmallHeadDimensions

private lemma min_sq_div_four_left {t q : ℝ} (hq : 0 < q) (ht0 : 0 ≤ t) (ht : t ≤ 2 * q) :
    min (t ^ 2 / (4 * q)) (t / 2) = t ^ 2 / (4 * q) :=
  min_eq_left (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hq, ht0, ht])

private lemma min_sq_div_four_right {t q : ℝ} (hq : 0 < q) (ht : 2 * q ≤ t) :
    min (t ^ 2 / (4 * q)) (t / 2) = t / 2 :=
  min_eq_right (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hq, ht])

private lemma fg_sum_range_pow_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (sub_pos.2 hr1).le

private lemma small_head_dimOne_bounds {x q_k B_k C_K0 Cq25 : ℝ}
    (hx0 : 0 < x) (hq_pos : 0 < q_k) (hBk_pos : 0 < B_k)
    (hC_K0_pos : 0 < C_K0) (hCq25_pos : 0 < Cq25)
    {k K ℓ L_k : ℕ} (hk_le : k ≤ K) (hℓ_le : ℓ ≤ L_k)
    (hBk_eq : B_k = x / (4 * ((k : ℝ) + 1) ^ 2))
    (h2Lk_ub : (2 : ℝ) ^ L_k < 8 * 1 * (2 : ℝ) ^ k * q_k / B_k)
    (hprod_K2_x : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 2 * x ≤ C_K0 ^ 3 * 18)
    (hprod_K3_x : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 * x ≤ C_K0 ^ 4 * 72)
    (hq_bd : (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 5 * q_k ≤ Cq25) :
    let t_h : ℝ := (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ * (B_k / 2) / (1 * (2 : ℝ) ^ k)
    (1 / (128 * C_K0 ^ 4 * 72)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 ≤ t_h / 2 ∧
    (1 / (4096 * Cq25)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 ≤ t_h ^ 2 / (4 * q_k) ∧
    min (1 / (8192 * Cq25)) (1 / (128 * C_K0 ^ 3 * 18)) * x ^ 2 * (2 : ℝ) ^ (1 * (ℓ + 1)) ≤
      min (t_h ^ 2 / (4 * q_k)) (t_h / 2) := by
  intro t_h
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ one_le_two hk_le
  have hk_r : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_le
  have ht_eq : t_h = (3 / 2 : ℝ) ^ ℓ * x / (32 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2) := by
    dsimp [t_h]; rw [hBk_eq]
    have h32 : (3 / 4 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (3 / 2 : ℝ) ^ ℓ := by
      rw [← mul_pow]; norm_num
    field_simp; rw [← h32]; ring
  have h1 : (1 / (128 * C_K0 ^ 4 * 72)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 ≤ t_h / 2 := by
    have h32 := fgNatAddOneLeDivTwoMulRpow ℓ
    have hk_prod : (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 :=
      mul_le_mul h2k_le (pow_le_pow_left₀ (by positivity) hk_r 3) (by positivity) (by positivity)
    have hk3x : (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 3 * x ≤ C_K0 ^ 4 * 72 :=
      (mul_le_mul_of_nonneg_right hk_prod hx0.le).trans hprod_K3_x
    rw [ht_eq, div_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((1 : ℝ) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2) *
          (32 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * 2)
        = (((ℓ : ℝ) + 1) / 2) * (128 * x * ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 3 * x)) := by ring
      _ ≤ (3 / 2 : ℝ) ^ ℓ * (128 * x * (C_K0 ^ 4 * 72)) := by gcongr
      _ = ((3 / 2 : ℝ) ^ ℓ * x) * (128 * C_K0 ^ 4 * 72) := by ring
  have htsq_eq : t_h ^ 2 / (4 * q_k) =
      (9 / 4 : ℝ) ^ ℓ * x ^ 2 / (4096 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k)) := by
    rw [ht_eq]
    have h94 : ((3 / 2 : ℝ) ^ ℓ) ^ 2 = (9 / 4 : ℝ) ^ ℓ := by
      rw [← pow_mul, mul_comm, pow_mul]; congr 1; norm_num
    have h2k_sq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have h4k : (((k : ℝ) + 1) ^ 2) ^ 2 = ((k : ℝ) + 1) ^ 4 := by rw [← pow_mul]
    rw [div_pow, mul_pow, mul_pow, mul_pow, h94, h2k_sq, h4k]
    field_simp [hq_pos.ne']; ring
  have h2 : (1 / (4096 * Cq25)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 ≤ t_h ^ 2 / (4 * q_k) := by
    have h94 := fgNatAddOneLePow (by norm_num : (2 : ℝ) ≤ 9 / 4) ℓ
    rw [htsq_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 *
          (4096 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k))
        = ((ℓ : ℝ) + 1) * x ^ 2 * (4096 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 5 * q_k)) := by
          ring
      _ ≤ (9 / 4 : ℝ) ^ ℓ * x ^ 2 * (4096 * Cq25) := by gcongr
  refine ⟨h1, h2, ?_⟩
  have hq4_bd : (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k ≤ Cq25 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k
        ≤ (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 5 * q_k := by
          nlinarith only [hk1, show 0 ≤ (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k by positivity]
      _ ≤ Cq25 := hq_bd
  have ht_nn : 0 ≤ t_h := by dsimp [t_h]; positivity
  by_cases ht2 : t_h ≤ 2 * q_k
  · have hmin_eq : min (t_h ^ 2 / (4 * q_k)) (t_h / 2) = t_h ^ 2 / (4 * q_k) :=
      min_sq_div_four_left hq_pos ht_nn ht2
    rw [hmin_eq]
    have hrat_eq : t_h ^ 2 / (4 * q_k) =
        (9 / 8 : ℝ) ^ ℓ * (2 : ℝ) ^ (1 * (ℓ + 1)) * x ^ 2 /
          (8192 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k)) := by
      have h2pow : (2 : ℝ) ^ (1 * (ℓ + 1)) = 2 * (2 : ℝ) ^ ℓ := by rw [one_mul, pow_succ']
      have h98 : (9 / 4 : ℝ) ^ ℓ = (9 / 8 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := by
        calc (9 / 4 : ℝ) ^ ℓ = (9 / 8 * 2 : ℝ) ^ ℓ := by congr 1; norm_num
          _ = (9 / 8 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := mul_pow _ _ ℓ
      rw [htsq_eq, h98, h2pow]
      field_simp [hq_pos.ne']; ring
    have h98 : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
    calc min (1 / (8192 * Cq25)) (1 / (128 * C_K0 ^ 3 * 18)) * x ^ 2 * (2 : ℝ) ^ (1 * (ℓ + 1))
        ≤ (1 / (8192 * Cq25)) * x ^ 2 * (2 : ℝ) ^ (1 * (ℓ + 1)) := by
          gcongr; exact min_le_left _ _
      _ = (1 : ℝ) * (2 : ℝ) ^ (1 * (ℓ + 1)) * x ^ 2 / (8192 * Cq25) := by ring
      _ ≤ (1 : ℝ) * (2 : ℝ) ^ (1 * (ℓ + 1)) * x ^ 2 /
            (8192 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          gcongr
      _ ≤ (9 / 8 : ℝ) ^ ℓ * (2 : ℝ) ^ (1 * (ℓ + 1)) * x ^ 2 /
            (8192 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k)) := by gcongr
      _ = t_h ^ 2 / (4 * q_k) := hrat_eq.symm
  · push Not at ht2
    have hmin_eq : min (t_h ^ 2 / (4 * q_k)) (t_h / 2) = t_h / 2 :=
      min_sq_div_four_right hq_pos ht2.le
    rw [hmin_eq]
    have h2l : (2 : ℝ) ^ (1 * (ℓ + 1)) < 64 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * q_k / x := by
      have h2ℓ_le : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ L_k := pow_le_pow_right₀ one_le_two hℓ_le
      calc (2 : ℝ) ^ (1 * (ℓ + 1)) = 2 * (2 : ℝ) ^ ℓ := by rw [one_mul, pow_succ']
        _ ≤ 2 * (2 : ℝ) ^ L_k := by gcongr
        _ < 2 * (8 * 1 * (2 : ℝ) ^ k * q_k / B_k) := by gcongr
        _ = 64 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * q_k / x := by
            rw [hBk_eq]; field_simp; ring
    have hqx : (2 : ℝ) ^ (1 * (ℓ + 1)) * x ^ 2 < 64 * C_K0 ^ 3 * 18 * q_k := by
      have hk2x : (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * x ≤ C_K0 ^ 3 * 18 :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul h2k_le (pow_le_pow_left₀ (by positivity) hk_r 2) (by positivity)
            (by positivity))
          hx0.le).trans hprod_K2_x
      calc (2 : ℝ) ^ (1 * (ℓ + 1)) * x ^ 2
          < (64 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * q_k / x) * x ^ 2 := by gcongr
        _ = 64 * ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * x) * q_k := by
            field_simp [hx0.ne']
        _ ≤ 64 * (C_K0 ^ 3 * 18) * q_k := by gcongr
        _ = 64 * C_K0 ^ 3 * 18 * q_k := by ring
    calc min (1 / (8192 * Cq25)) (1 / (128 * C_K0 ^ 3 * 18)) * x ^ 2 * (2 : ℝ) ^ (1 * (ℓ + 1))
        ≤ (1 / (128 * C_K0 ^ 3 * 18)) * ((2 : ℝ) ^ (1 * (ℓ + 1)) * x ^ 2) := by
          rw [mul_assoc, mul_comm (x ^ 2)]
          gcongr; exact min_le_right _ _
      _ ≤ (1 / (128 * C_K0 ^ 3 * 18)) * (64 * C_K0 ^ 3 * 18 * q_k) := by gcongr
      _ = q_k / 2 := by field_simp [hC_K0_pos.ne']; ring
      _ ≤ q_k := by linarith [hq_pos]
      _ ≤ t_h / 2 := by linarith

private lemma small_head_dimTwo_bounds {x q_k B_k C_K0 C_L Cq25 : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hq_pos : 0 < q_k) (hBk_pos : 0 < B_k)
    (hC_K0_pos : 0 < C_K0) (hC_L_pos : 0 < C_L) (hCq25_pos : 0 < Cq25) {k K ℓ L_k : ℕ}
    (hk_le : k ≤ K) (hℓ_le : ℓ ≤ L_k)
    (hBk_eq : B_k = x / (4 * ((k : ℝ) + 1) ^ 2))
    (hLk_log : (L_k : ℝ) + 1 ≤ C_L * Real.log (2 + 1 / x))
    (h2Lk_ub : (2 : ℝ) ^ L_k < 8 * Real.sqrt 2 * (2 : ℝ) ^ k * q_k / B_k)
    (_hprod_K : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 ≤ C_K0 ^ 4 * (Real.log (2 + 1 / x)) ^ 4)
    (hx_div_K : x / ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3) ≥ x ^ 2 / (C_K0 ^ 4 * 72))
    (hq_bd : (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 5 * q_k ≤ Cq25) :
    let t_h : ℝ := (1 / ((L_k : ℝ) + 1)) * (2 : ℝ) ^ ℓ * (B_k / 2) / (Real.sqrt 2 * (2 : ℝ) ^ k)
    let r2 : ℝ := (x / Real.log (2 + 1 / x)) ^ 2
    (1 / (512 * C_L ^ 2 * Cq25)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * r2 ≤ t_h ^ 2 / (4 * q_k) ∧
    (1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * r2 ≤
      t_h / 2 ∧
    min (1 / (2048 * C_L ^ 2 * Cq25)) (1 / (8192 * Cq25)) * r2 * (2 : ℝ) ^ (2 * (ℓ + 1)) ≤
      min (t_h ^ 2 / (4 * q_k)) (t_h / 2) := by
  intro t_h r2
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ one_le_two hk_le
  have hk_r : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_le
  have hlog_ge : 1 ≤ Real.log (2 + 1 / x) := fgOneLeLogTwoAddInv hx0 hx1
  have hlog_pos : 0 < Real.log (2 + 1 / x) := zero_lt_one.trans_le hlog_ge
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have ht_eq : t_h = (2 : ℝ) ^ ℓ * x /
      (8 * ((L_k : ℝ) + 1) * Real.sqrt 2 * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2) := by
    dsimp [t_h]; rw [hBk_eq]; field_simp [hsqrt2_pos.ne']; ring
  have htsq_eq : t_h ^ 2 / (4 * q_k) =
      (4 : ℝ) ^ ℓ * x ^ 2 /
        (512 * ((L_k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k)) := by
    rw [ht_eq, div_pow]
    have h4ℓ : ((2 : ℝ) ^ ℓ) ^ 2 = (4 : ℝ) ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2k_sq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have h4k : (((k : ℝ) + 1) ^ 2) ^ 2 = ((k : ℝ) + 1) ^ 4 := by rw [← pow_mul]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, h4ℓ, hsqrt2, h2k_sq, h4k, div_div]; ring
  have hq4_bd : (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k ≤ Cq25 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k
        ≤ (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 5 * q_k := by
          nlinarith [show 0 ≤ (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k by positivity]
      _ ≤ Cq25 := hq_bd
  have h4ℓ_ge : ((ℓ : ℝ) + 1) ≤ (4 : ℝ) ^ ℓ := fgNatAddOneLePow (by norm_num) ℓ
  have h1 : (1 / (512 * C_L ^ 2 * Cq25)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * r2 ≤
      t_h ^ 2 / (4 * q_k) := by
    rw [htsq_eq]; dsimp [r2]
    have hL2 : ((L_k : ℝ) + 1) ^ 2 ≤ C_L ^ 2 * (Real.log (2 + 1 / x)) ^ 2 := by
      calc ((L_k : ℝ) + 1) ^ 2 ≤ (C_L * Real.log (2 + 1 / x)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hLk_log 2
        _ = C_L ^ 2 * (Real.log (2 + 1 / x)) ^ 2 := mul_pow _ _ 2
    have h1_eq : (1 / (512 * C_L ^ 2 * Cq25)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) *
          (x / Real.log (2 + 1 / x)) ^ 2 =
        ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 /
          (512 * C_L ^ 2 * Cq25 * (Real.log (2 + 1 / x)) ^ 2) := by ring
    rw [h1_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 *
          (512 * ((L_k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k))
        = ((ℓ : ℝ) + 1) * x ^ 2 * 512 * ((L_k : ℝ) + 1) ^ 2 *
            ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 5 * q_k) := by ring
      _ ≤ (4 : ℝ) ^ ℓ * x ^ 2 * 512 * (C_L ^ 2 * (Real.log (2 + 1 / x)) ^ 2) * Cq25 := by gcongr
      _ = (4 : ℝ) ^ ℓ * x ^ 2 * (512 * C_L ^ 2 * Cq25 * (Real.log (2 + 1 / x)) ^ 2) := by ring
  have h2 : (1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * r2 ≤
      t_h / 2 := by
    have h2ℓ_ge : ((ℓ : ℝ) + 1) ≤ (2 : ℝ) ^ ℓ := fgNatAddOneLePow le_rfl ℓ
    have hden : ((k : ℝ) + 1) * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 ≤
        (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 := by
      calc ((k : ℝ) + 1) * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2
          = (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 3 := by ring
        _ ≤ (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 :=
            mul_le_mul h2k_le (pow_le_pow_left₀ (by positivity) hk_r 3) (by positivity)
              (by positivity)
    have hr2_le : r2 ≤ x ^ 2 / Real.log (2 + 1 / x) := by
      dsimp [r2]; rw [div_pow]
      have : Real.log (2 + 1 / x) ≤ (Real.log (2 + 1 / x)) ^ 2 := by nlinarith only [hlog_ge]
      exact div_le_div_of_nonneg_left (sq_nonneg x) hlog_pos this
    have hx_num : x ^ 2 * ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3) ≤ x * (C_K0 ^ 4 * 72) := by
      have h1 := (div_le_div_iff₀ (by positivity) (by positivity)).1 hx_div_K.le
      nlinarith only [h1]
    have hlhs_eq : (1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72)) * ((k : ℝ) + 1) *
          ((ℓ : ℝ) + 1) * (x ^ 2 / Real.log (2 + 1 / x)) =
        ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 /
          (16 * Real.sqrt 2 * (C_L * Real.log (2 + 1 / x)) * (C_K0 ^ 4 * 72)) := by
      field_simp [hsqrt2_pos.ne', hC_L_pos.ne', hC_K0_pos.ne', hlog_pos.ne']
    have hrhs_eq : t_h / 2 = (2 : ℝ) ^ ℓ * x /
        (16 * Real.sqrt 2 * ((L_k : ℝ) + 1) * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2) := by
      rw [ht_eq]; field_simp [hsqrt2_pos.ne']; ring
    have hfront : (1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72)) *
          ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * r2 ≤
        (1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) *
          (x ^ 2 / Real.log (2 + 1 / x)) := by gcongr
    refine hfront.trans ?_
    rw [hlhs_eq, hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ 2 *
          (16 * Real.sqrt 2 * ((L_k : ℝ) + 1) * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2)
        = (16 * Real.sqrt 2) * ((ℓ : ℝ) + 1) * ((L_k : ℝ) + 1) *
            (x ^ 2 * (((k : ℝ) + 1) * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2)) := by ring
      _ ≤ (16 * Real.sqrt 2) * (2 : ℝ) ^ ℓ * (C_L * Real.log (2 + 1 / x)) *
            (x ^ 2 * ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3)) := by gcongr
      _ ≤ (16 * Real.sqrt 2) * (2 : ℝ) ^ ℓ * (C_L * Real.log (2 + 1 / x)) *
            (x * (C_K0 ^ 4 * 72)) := by gcongr
      _ = (2 : ℝ) ^ ℓ * x *
            (16 * Real.sqrt 2 * (C_L * Real.log (2 + 1 / x)) * (C_K0 ^ 4 * 72)) := by ring
  refine ⟨h1, h2, ?_⟩
  have ht_nn : 0 ≤ t_h := by dsimp [t_h]; positivity
  by_cases ht2 : t_h ≤ 2 * q_k
  · have hmin_eq : min (t_h ^ 2 / (4 * q_k)) (t_h / 2) = t_h ^ 2 / (4 * q_k) :=
      min_sq_div_four_left hq_pos ht_nn ht2
    rw [hmin_eq, htsq_eq]
    have h4_eq : (2 : ℝ) ^ (2 * (ℓ + 1)) = 4 * (4 : ℝ) ^ ℓ := by
      rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ']
    rw [h4_eq]
    have hL2 : ((L_k : ℝ) + 1) ^ 2 ≤ C_L ^ 2 * (Real.log (2 + 1 / x)) ^ 2 := by
      calc ((L_k : ℝ) + 1) ^ 2 ≤ (C_L * Real.log (2 + 1 / x)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hLk_log 2
        _ = C_L ^ 2 * (Real.log (2 + 1 / x)) ^ 2 := mul_pow _ _ 2
    calc min (1 / (2048 * C_L ^ 2 * Cq25)) (1 / (8192 * Cq25)) * r2 * (4 * (4 : ℝ) ^ ℓ)
        ≤ (1 / (2048 * C_L ^ 2 * Cq25)) * r2 * (4 * (4 : ℝ) ^ ℓ) := by
          gcongr; exact min_le_left _ _
      _ = (4 : ℝ) ^ ℓ * x ^ 2 /
            (512 * (C_L ^ 2 * (Real.log (2 + 1 / x)) ^ 2) * Cq25) := by
          dsimp [r2]; rw [div_pow]; field_simp [hlog_pos.ne', hC_L_pos.ne', hCq25_pos.ne']; ring
      _ ≤ (4 : ℝ) ^ ℓ * x ^ 2 /
            (512 * ((L_k : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k)) := by
          gcongr
  · push Not at ht2
    have hmin_eq : min (t_h ^ 2 / (4 * q_k)) (t_h / 2) = t_h / 2 :=
      min_sq_div_four_right hq_pos ht2.le
    rw [hmin_eq]
    have h4_le : (2 : ℝ) ^ (2 * (ℓ + 1)) ≤ 4 * ((2 : ℝ) ^ L_k) ^ 2 := by
      have h4L : ((2 : ℝ) ^ L_k) ^ 2 = (4 : ℝ) ^ L_k := by
        rw [← pow_mul, mul_comm, pow_mul]; congr 1; norm_num
      rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ', h4L]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hℓ_le) (by positivity)
    have h4_ub : (2 : ℝ) ^ (2 * (ℓ + 1)) < 8192 * Cq25 * q_k / x ^ 2 := by
      have hsq_lt : ((2 : ℝ) ^ L_k) ^ 2 < (8 * Real.sqrt 2 * (2 : ℝ) ^ k * q_k / B_k) ^ 2 :=
        pow_lt_pow_left₀ h2Lk_ub (by positivity) (by norm_num)
      have hrhs : (8 * Real.sqrt 2 * (2 : ℝ) ^ k * q_k / B_k) ^ 2 =
          2048 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k) * q_k / x ^ 2 := by
        rw [hBk_eq, div_pow, mul_pow, mul_pow, mul_pow, hsqrt2]
        have h2k_sq : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
        rw [h2k_sq]; field_simp [hx0.ne']; ring
      calc (2 : ℝ) ^ (2 * (ℓ + 1)) ≤ 4 * ((2 : ℝ) ^ L_k) ^ 2 := h4_le
        _ < 4 * (2048 * ((2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 4 * q_k) * q_k / x ^ 2) := by
            rw [← hrhs]; exact mul_lt_mul_of_pos_left hsq_lt (by norm_num)
        _ ≤ 4 * (2048 * Cq25 * q_k / x ^ 2) := by gcongr
        _ = 8192 * Cq25 * q_k / x ^ 2 := by ring
    have hr2_le_sq : r2 ≤ x ^ 2 := by
      dsimp [r2]
      have hdiv : x / Real.log (2 + 1 / x) ≤ x := div_le_self hx0.le hlog_ge
      exact pow_le_pow_left₀ (div_nonneg hx0.le hlog_pos.le) hdiv 2
    have h1_le : min (1 / (2048 * C_L ^ 2 * Cq25)) (1 / (8192 * Cq25)) ≤ 1 / (8192 * Cq25) :=
      min_le_right _ _
    calc min (1 / (2048 * C_L ^ 2 * Cq25)) (1 / (8192 * Cq25)) * r2 * (2 : ℝ) ^ (2 * (ℓ + 1))
        ≤ (1 / (8192 * Cq25)) * x ^ 2 * (8192 * Cq25 * q_k / x ^ 2) :=
          mul_le_mul (mul_le_mul h1_le hr2_le_sq (by positivity) (by positivity)) h4_ub.le
            (by positivity) (by positivity)
      _ = q_k := by field_simp [hCq25_pos.ne', hx0.ne']
      _ ≤ t_h / 2 := by linarith only [ht2]

private lemma small_head_dimHigh_bounds {d : ℕ} (hd3 : 3 ≤ d) {x q_k B_k Cq3 Cqd : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hq_pos : 0 < q_k) (hBk_pos : 0 < B_k)
    (hCq3_pos : 0 < Cq3) (hCqd_pos : 0 < Cqd) {k ℓ L_k : ℕ} (hℓ_le : ℓ ≤ L_k)
    (hBk_eq : B_k = x / (4 * ((k : ℝ) + 1) ^ 2))
    (h2Lk_lb : 4 * Real.sqrt d * (2 : ℝ) ^ k * q_k / B_k ≤ (2 : ℝ) ^ L_k)
    (h2Lk_ub : (2 : ℝ) ^ L_k < 8 * Real.sqrt d * (2 : ℝ) ^ k * q_k / B_k)
    (hq3_bd : (2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 7 * q_k ^ 2 ≤ Cq3)
    (hqd_bd : (2 : ℝ) ^ (d * k) * ((k : ℝ) + 1) ^ (2 * d) * q_k ^ ((d : ℝ) - 1) ≤ Cqd) :
    let t_h : ℝ := (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (L_k - ℓ) * (2 : ℝ) ^ ℓ * (B_k / 2) /
      (Real.sqrt d * (2 : ℝ) ^ k)
    (1 / (1024 * (8 * Real.sqrt d) ^ 3 * Cq3)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ d ≤
      min (t_h ^ 2 / (4 * q_k)) (t_h / 2) ∧
    (1 / (16 * (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd)) * x ^ d * (2 : ℝ) ^ (d * (ℓ + 1)) ≤
      min (t_h ^ 2 / (4 * q_k)) (t_h / 2) := by
  intro t_h
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  let r : ℕ := L_k - ℓ
  have hr_eq : ℓ + r = L_k := Nat.add_sub_of_le hℓ_le
  have ht_lb_r : (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ r * q_k ≤ t_h := by
    have hpow2 : (2 : ℝ) ^ L_k = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ r := by rw [← pow_add, hr_eq]
    have h38 : (3 / 4 : ℝ) ^ r * (2 : ℝ) ^ ℓ = (3 / 8 : ℝ) ^ r * (2 : ℝ) ^ L_k := by
      rw [hpow2]
      have : (3 / 4 : ℝ) ^ r = (3 / 8 : ℝ) ^ r * (2 : ℝ) ^ r := by
        rw [← mul_pow]; norm_num
      rw [this]; ring
    have h1 : t_h = (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ r *
        ((2 : ℝ) ^ L_k * B_k / (Real.sqrt d * (2 : ℝ) ^ k)) := by
      dsimp [t_h, r]
      calc (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (L_k - ℓ) * (2 : ℝ) ^ ℓ * (B_k / 2) /
            (Real.sqrt d * (2 : ℝ) ^ k)
          = (1 / 8 : ℝ) * ((3 / 4 : ℝ) ^ r * (2 : ℝ) ^ ℓ) * B_k /
              (Real.sqrt d * (2 : ℝ) ^ k) := by ring
        _ = _ := by rw [h38]; ring
    rw [h1]
    have hBk_mul : 4 * Real.sqrt d * (2 : ℝ) ^ k * q_k ≤ (2 : ℝ) ^ L_k * B_k :=
      (div_le_iff₀ hBk_pos).1 h2Lk_lb
    calc (1 / 2 : ℝ) * (3 / 8 : ℝ) ^ r * q_k
        = (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ r *
            ((4 * Real.sqrt d * (2 : ℝ) ^ k * q_k) / (Real.sqrt d * (2 : ℝ) ^ k)) := by
          field_simp [hd_pos.ne']; ring
      _ ≤ (1 / 8 : ℝ) * (3 / 8 : ℝ) ^ r * ((2 : ℝ) ^ L_k * B_k / (Real.sqrt d * (2 : ℝ) ^ k)) := by
          gcongr
  have hmin_lb : (1 / 16 : ℝ) * (9 / 64 : ℝ) ^ r * q_k ≤ min (t_h ^ 2 / (4 * q_k)) (t_h / 2) := by
    have h964_le : (9 / 64 : ℝ) ^ r ≤ (3 / 8 : ℝ) ^ r :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) r
    have hsq_eq : ((1 / 2 : ℝ) * (3 / 8 : ℝ) ^ r * q_k) ^ 2 / (4 * q_k) =
        (1 / 16 : ℝ) * (9 / 64 : ℝ) ^ r * q_k := by
      have h964 : ((3 / 8 : ℝ) ^ r) ^ 2 = (9 / 64 : ℝ) ^ r := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, mul_pow, h964]; field_simp [hq_pos.ne']; ring
    rw [le_min_iff]; constructor
    · calc (1 / 16 : ℝ) * (9 / 64 : ℝ) ^ r * q_k =
            ((1 / 2 : ℝ) * (3 / 8 : ℝ) ^ r * q_k) ^ 2 / (4 * q_k) := hsq_eq.symm
        _ ≤ t_h ^ 2 / (4 * q_k) := by gcongr
    · calc (1 / 16 : ℝ) * (9 / 64 : ℝ) ^ r * q_k ≤
            (1 / 4 : ℝ) * (3 / 8 : ℝ) ^ r * q_k := by gcongr; norm_num
        _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (3 / 8 : ℝ) ^ r * q_k) := by ring
        _ ≤ t_h / 2 := by linarith only [ht_lb_r]
  constructor
  · have hr_pow : ((ℓ : ℝ) + 1) * (1 / 8 : ℝ) ^ L_k ≤ (9 / 64 : ℝ) ^ r := by
      have h64 := fgNatAddOneLePow (by norm_num : (2 : ℝ) ≤ 64 / 9) ℓ
      have hprod_pow : (64 / 9 : ℝ) ^ ℓ * (9 / 64 : ℝ) ^ L_k = (9 / 64 : ℝ) ^ r := by
        have h64' : (64 / 9 : ℝ) ^ ℓ = ((9 / 64 : ℝ) ^ ℓ)⁻¹ := by
          rw [← inv_pow]; norm_num
        rw [← hr_eq, pow_add, h64']; field_simp
      calc ((ℓ : ℝ) + 1) * (1 / 8 : ℝ) ^ L_k
          ≤ (64 / 9 : ℝ) ^ ℓ * (9 / 64 : ℝ) ^ L_k :=
            mul_le_mul h64 (pow_le_pow_left₀ (by norm_num) (by norm_num) L_k)
              (by positivity) (by positivity)
        _ = (9 / 64 : ℝ) ^ r := hprod_pow
    have h8_lb : x ^ 3 / (64 * (8 * Real.sqrt d) ^ 3 *
          ((2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 6 * q_k ^ 3)) ≤ (1 / 8 : ℝ) ^ L_k := by
      have h2_3 : ((2 : ℝ) ^ L_k) ^ 3 < (8 * Real.sqrt d * (2 : ℝ) ^ k * q_k / B_k) ^ 3 :=
        pow_lt_pow_left₀ h2Lk_ub (by positivity) (by norm_num)
      have h18 : (1 / 8 : ℝ) ^ L_k = (((2 : ℝ) ^ L_k) ^ 3)⁻¹ := by
        rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]; norm_num
      rw [h18]
      refine le_of_lt (lt_of_eq_of_lt ?_ (inv_strictAnti₀ (by positivity) h2_3))
      have h2k3 : ((2 : ℝ) ^ k) ^ 3 = (2 : ℝ) ^ (3 * k) := by rw [← pow_mul, mul_comm]
      have h3k6 : (((k : ℝ) + 1) ^ 2) ^ 3 = ((k : ℝ) + 1) ^ 6 := by rw [← pow_mul]
      rw [hBk_eq, div_pow, inv_div, div_pow]
      calc x ^ 3 / (64 * (8 * Real.sqrt d) ^ 3 *
              ((2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 6 * q_k ^ 3))
          = (x ^ 3 / (4 * ((k : ℝ) + 1) ^ 2) ^ 3) /
              (8 * Real.sqrt d * (2 : ℝ) ^ k * q_k) ^ 3 := by
            rw [← h2k3, ← h3k6]; field_simp [hd_pos.ne', hq_pos.ne']; ring
        _ = _ := rfl
    have hxd : x ^ d ≤ x ^ 3 := pow_le_pow_of_le_one hx0.le hx1 hd3
    calc (1 / (1024 * (8 * Real.sqrt d) ^ 3 * Cq3)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ d
        ≤ (1 / 16 : ℝ) * (((ℓ : ℝ) + 1) *
            (x ^ 3 / (64 * (8 * Real.sqrt d) ^ 3 *
              ((2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 6 * q_k ^ 3)))) * q_k := by
          calc (1 / (1024 * (8 * Real.sqrt d) ^ 3 * Cq3)) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * x ^ d
              ≤ (1 / (1024 * (8 * Real.sqrt d) ^ 3 * Cq3)) * ((k : ℝ) + 1) * ((ℓ : ℝ) +
                1) * x ^ 3 := by
                gcongr
            _ = (1 / 16 : ℝ) * (((ℓ : ℝ) + 1) *
                  (x ^ 3 / (64 * (8 * Real.sqrt d) ^ 3 * (Cq3 / ((k : ℝ) + 1))))) := by
                field_simp [hd_pos.ne', hCq3_pos.ne']; ring
            _ ≤ (1 / 16 : ℝ) * (((ℓ : ℝ) + 1) *
                  (x ^ 3 / (64 * (8 * Real.sqrt d) ^ 3 *
                    ((2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 6 * q_k ^ 2)))) := by
                have hk_div : (2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 6 * q_k ^ 2 ≤
                    Cq3 / ((k : ℝ) + 1) := by
                  rw [le_div_iff₀ (by positivity)]; linarith only [hq3_bd]
                gcongr
            _ = (1 / 16 : ℝ) * (((ℓ : ℝ) + 1) *
                  (x ^ 3 / (64 * (8 * Real.sqrt d) ^ 3 *
                    ((2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 6 * q_k ^ 3)))) * q_k := by
                field_simp [hd_pos.ne', hq_pos.ne']
      _ ≤ (1 / 16 : ℝ) * (((ℓ : ℝ) + 1) * (1 / 8 : ℝ) ^ L_k) * q_k := by gcongr
      _ ≤ (1 / 16 : ℝ) * (9 / 64 : ℝ) ^ r * q_k := by gcongr
      _ ≤ min (t_h ^ 2 / (4 * q_k)) (t_h / 2) := hmin_lb
  · have hd2_pow : (2 : ℝ) ^ (d * (ℓ + 1)) ≤
        (2 : ℝ) ^ d * ((2 : ℝ) ^ L_k) ^ d * (1 / 8 : ℝ) ^ r := by
      have hpow_d : (2 : ℝ) ^ (d * ℓ) * (2 : ℝ) ^ (d * r) = ((2 : ℝ) ^ L_k) ^ d := by
        rw [← pow_add, ← mul_add, hr_eq, ← pow_mul, mul_comm]
      have h8_le : (1 / 8 : ℝ) ^ r = ((2 : ℝ) ^ (3 * r))⁻¹ := by
        calc (1 / 8 : ℝ) ^ r = ((2 ^ 3 : ℝ)⁻¹) ^ r := by norm_num
          _ = ((2 ^ 3 : ℝ) ^ r)⁻¹ := inv_pow _ r
          _ = ((2 : ℝ) ^ (3 * r))⁻¹ := by rw [← pow_mul]
      have h3d : (2 : ℝ) ^ (3 * r) ≤ (2 : ℝ) ^ (d * r) :=
        pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right r hd3)
      have hinv : ((2 : ℝ) ^ (d * r))⁻¹ ≤ (1 / 8 : ℝ) ^ r := by
        rw [h8_le]; exact inv_anti₀ (by positivity) h3d
      have hdiv_r : (2 : ℝ) ^ (d * ℓ) = ((2 : ℝ) ^ L_k) ^ d * ((2 : ℝ) ^ (d * r))⁻¹ := by
        rw [← hpow_d, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      calc (2 : ℝ) ^ (d * (ℓ + 1)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (d * ℓ) := by
            rw [mul_add, mul_one, pow_add, mul_comm ((2 : ℝ) ^ d)]
        _ = (2 : ℝ) ^ d * ((2 : ℝ) ^ L_k) ^ d * ((2 : ℝ) ^ (d * r))⁻¹ := by
            rw [hdiv_r]; ring
        _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ L_k) ^ d * (1 / 8 : ℝ) ^ r := by
            gcongr
    have h2Lkd : ((2 : ℝ) ^ L_k) ^ d <
        (32 * Real.sqrt d) ^ d * ((2 : ℝ) ^ (d * k) * ((k : ℝ) +
          1) ^ (2 * d) * q_k ^ d) / x ^ d := by
      have hlt := pow_lt_pow_left₀ h2Lk_ub (by positivity) (by omega : d ≠ 0)
      refine hlt.trans_eq ?_
      rw [hBk_eq]
      have heq_in : 8 * Real.sqrt d * (2 : ℝ) ^ k * q_k / (x / (4 * ((k : ℝ) + 1) ^ 2)) =
          (32 * Real.sqrt d * ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * q_k)) / x := by
        field_simp [hx0.ne']; ring
      calc (8 * Real.sqrt d * (2 : ℝ) ^ k * q_k / (x / (4 * ((k : ℝ) + 1) ^ 2))) ^ d
          = ((32 * Real.sqrt d * ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * q_k)) / x) ^ d := by
            rw [heq_in]
        _ = (32 * Real.sqrt d) ^ d * (((2 : ℝ) ^ k) ^ d * (((k : ℝ) + 1) ^ 2) ^ d * q_k ^ d) /
              x ^ d := by
            rw [div_pow]; simp only [mul_pow]
        _ = (32 * Real.sqrt d) ^ d * ((2 : ℝ) ^ (d * k) * ((k : ℝ) + 1) ^ (2 * d) * q_k ^ d) /
              x ^ d := by
            rw [← pow_mul, ← pow_mul, mul_comm k d, mul_comm 2 d]
    have hqd_eq : q_k ^ d = q_k ^ ((d : ℝ) - 1) * q_k := by
      have hqd : q_k ^ ((d : ℝ) - 1) * q_k = q_k ^ d := by
        rw [← Real.rpow_natCast q_k d]
        nth_rw 2 [← Real.rpow_one q_k]
        rw [← Real.rpow_add hq_pos]
        congr 1; ring
      exact hqd.symm
    have h98_ge : (1 / 8 : ℝ) ^ r ≤ (9 / 64 : ℝ) ^ r :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) r
    have h18_mul : x ^ d * (2 : ℝ) ^ (d * (ℓ + 1)) ≤
        (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd * q_k * (9 / 64 : ℝ) ^ r := by
      calc x ^ d * (2 : ℝ) ^ (d * (ℓ + 1))
          ≤ x ^ d * ((2 : ℝ) ^ d * ((2 : ℝ) ^ L_k) ^ d * (1 / 8 : ℝ) ^ r) := by gcongr
        _ ≤ x ^ d * ((2 : ℝ) ^ d *
              ((32 * Real.sqrt d) ^ d * ((2 : ℝ) ^ (d * k) * ((k : ℝ) + 1) ^ (2 * d) * q_k ^ d) /
                x ^ d) * (1 / 8 : ℝ) ^ r) := by gcongr
        _ = (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d *
              ((2 : ℝ) ^ (d * k) * ((k : ℝ) + 1) ^ (2 * d) * q_k ^ ((d : ℝ) - 1)) * q_k *
              (1 / 8 : ℝ) ^ r := by
            rw [hqd_eq]; field_simp [hx0.ne']
        _ ≤ (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd * q_k * (9 / 64 : ℝ) ^ r := by
            gcongr
    calc (1 / (16 * (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd)) * x ^ d * (2 : ℝ) ^ (d * (ℓ + 1))
        = (1 / (16 * (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd)) *
            (x ^ d * (2 : ℝ) ^ (d * (ℓ + 1))) := by ring
      _ ≤ (1 / (16 * (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd)) *
            ((2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd * q_k * (9 / 64 : ℝ) ^ r) := by gcongr
      _ = (1 / 16 : ℝ) * (9 / 64 : ℝ) ^ r * q_k := by
          field_simp [hd_pos.ne', hCqd_pos.ne']
      _ ≤ min (t_h ^ 2 / (4 * q_k)) (t_h / 2) := hmin_lb

end SmallHeadDimensions

section SmallDeviationHelpers

private noncomputable def fgSmallBudget (x : ℝ) (k : ℕ) : ℝ :=
  (x / 2) * ((1 / 2 : ℝ) * (((k : ℝ) + 1) ^ (-2 : ℝ)))

private lemma fgSmallBudget_pos {x : ℝ} (hx0 : 0 < x) (k : ℕ) : 0 < fgSmallBudget x k := by
  dsimp [fgSmallBudget]; positivity

private lemma fgSmallBudget_eq {x : ℝ} (k : ℕ) :
    fgSmallBudget x k = x / (4 * ((k : ℝ) + 1) ^ 2) := by
  dsimp [fgSmallBudget]
  rw [Real.rpow_neg (by positivity), Real.rpow_two]
  field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]; ring

private noncomputable def fgSmallTerm (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d)))
    {N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin d)) (k ℓ : ℕ) : ℝ :=
  Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (ℓ + 1) *
    ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
      |P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
        (uniformProbMeasure ξ).real
          (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)|

private def fgSmallOuterEv (d K N : ℕ) (x : ℝ) : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
  {ξ | x / 8 ≤ 2 * Real.sqrt d * ((N : ℝ)⁻¹ * ∑ i : Fin N,
    if (2 : ℝ) ^ K ≤ ‖ξ i‖ then ‖ξ i‖ else 0)}

private def fgSmallAnnulusEv (d N : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d)))
    (x : ℝ) (k : ℕ) : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
  {ξ | ENNReal.ofReal (fgSmallBudget x k) ≤ ∑' ℓ : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k ℓ)}

private noncomputable def fgHeadWeight (d L_k ℓ : ℕ) : ℝ :=
  if d ≤ 1 then (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ℓ
  else if d = 2 then 1 / ((L_k : ℝ) + 1)
  else (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (L_k - ℓ)

private lemma fgHeadWeight_nonneg (d L_k ℓ : ℕ) : 0 ≤ fgHeadWeight d L_k ℓ := by
  dsimp [fgHeadWeight]; split_ifs <;> positivity

private lemma fgHeadWeight_sum_le_one (d L_k : ℕ) :
    ∑ ℓ ∈ Finset.range (L_k + 1), fgHeadWeight d L_k ℓ ≤ 1 := by
  by_cases hd1 : d ≤ 1
  · have hfn : ∀ ℓ, fgHeadWeight d L_k ℓ = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ℓ := fun ℓ ↦ by
      dsimp [fgHeadWeight]; split_ifs; rfl
    simp_rw [hfn, ← Finset.mul_sum]
    have hsum_geo := fg_sum_range_pow_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1) (L_k + 1)
    linarith only [hsum_geo]
  · by_cases hd2 : d = 2
    · have hfn : ∀ ℓ, fgHeadWeight d L_k ℓ = 1 / ((L_k : ℝ) + 1) := fun ℓ ↦ by
        dsimp [fgHeadWeight]; split_ifs; rfl
      simp_rw [hfn, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_one_div_cancel (by positivity)]
    · have hfn : ∀ ℓ, fgHeadWeight d L_k ℓ = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (L_k - ℓ) := fun ℓ ↦ by
        dsimp [fgHeadWeight]; split_ifs; rfl
      simp_rw [hfn, ← Finset.mul_sum]
      have hrev : ∑ ℓ ∈ Finset.range (L_k + 1), (3 / 4 : ℝ) ^ (L_k - ℓ) =
          ∑ r ∈ Finset.range (L_k + 1), (3 / 4 : ℝ) ^ r :=
        Finset.sum_range_reflect (fun r ↦ (3 / 4 : ℝ) ^ r) (L_k + 1)
      rw [hrev]
      have hsum_geo := fg_sum_range_pow_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1) (L_k + 1)
      linarith only [hsum_geo]

private noncomputable def fgHeadThresh (d k L_k : ℕ) (x : ℝ) (ℓ : ℕ) : ℝ :=
  fgHeadWeight d L_k ℓ * (2 : ℝ) ^ ℓ * (fgSmallBudget x k / 2) / (Real.sqrt d * (2 : ℝ) ^ k)

private lemma fg_small_sub_ev {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {a γ A M_poly : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A)
    (hP1 : TauCeti.HasFiniteMoment 1 P)
    (hM_poly_pos : 0 < M_poly)
    (hM_poly : ∀ r : ℝ, 1 ≤ r → r ^ 2 * Real.exp (-(γ / 4) * r ^ a) ≤ M_poly)
    {N K : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 < x)
    (houter_det_cut : 4 * Real.sqrt d * A * M_poly * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) ≤
      x / 8) :
    {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
        ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ⊆
      fgSmallOuterEv d K N x ∪ ⋃ k ∈ Finset.range (K + 1), fgSmallAnnulusEv d N P x k := by
  intro ξ hξ
  by_contra hnot
  rw [Set.mem_union, Set.mem_iUnion₂] at hnot
  push Not at hnot
  obtain ⟨hout_lt, hk_lt⟩ := hnot
  have hnot_out : 2 * Real.sqrt d * ((N : ℝ)⁻¹ * ∑ i : Fin N,
      if (2 : ℝ) ^ K ≤ ‖ξ i‖ then ‖ξ i‖ else 0) < x / 8 := lt_of_not_ge hout_lt
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := isProbabilityMeasure_uniformProbMeasure ξ
  have hν1 := hasFiniteMoment_finiteProbMeasure (x := ξ)
    (w := fun _ : Fin N ↦ (Fintype.card (Fin N) : ℝ)⁻¹) (p := 1)
  have hW := wassersteinEDist_one_le_fournierGuillin_haar_tsum (d := d) P
    (uniformProbMeasure ξ) hP1 hν1
  rw [← fgSumAddTsumNatAdd (K + 1)] at hW
  have hhead : (∑ k ∈ Finset.range (K + 1), ∑' ℓ : ℕ,
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (ℓ + 1)) *
          ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ENNReal.ofReal |P.real (fournierGuillinCell d k (ℓ + 1) F ∩
                fournierGuillinAnnulus d k) -
              (uniformProbMeasure ξ).real (fournierGuillinCell d k (ℓ + 1) F ∩
                fournierGuillinAnnulus d k)|) <
      ENNReal.ofReal (x / 2) := by
    have heach : ∀ k ∈ Finset.range (K + 1),
        (∑' ℓ : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k ℓ)) < ENNReal.ofReal (fgSmallBudget x k) :=
      fun k hk ↦ lt_of_not_ge (hk_lt k hk)
    have hrewrite : ∀ k : ℕ,
        (∑' ℓ : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (ℓ + 1)) *
          ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ENNReal.ofReal |P.real (fournierGuillinCell d k (ℓ + 1) F ∩
                fournierGuillinAnnulus d k) -
              (uniformProbMeasure ξ).real (fournierGuillinCell d k (ℓ + 1) F ∩
                fournierGuillinAnnulus d k)|) =
          ∑' ℓ : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k ℓ) := fun k ↦
      tsum_congr fun ℓ ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        rfl
    simp_rw [hrewrite]
    have hfin : (∑ k ∈ Finset.range (K + 1), ∑' ℓ : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k ℓ)) ≤
        ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (fgSmallBudget x k) :=
      Finset.sum_le_sum fun k hk ↦ (heach k hk).le
    have hsum_budget : ∑ k ∈ Finset.range (K + 1), fgSmallBudget x k < x / 2 := by
      have : ∑ k ∈ Finset.range (K + 1), fgSmallBudget x k =
          (x / 2) * ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) * (((k : ℝ) + 1) ^ (-2 : ℝ)) := by
        dsimp [fgSmallBudget]; rw [← Finset.mul_sum]
      rw [this]
      nlinarith only [fgInnerBudgetAlphaSumLtOne K, hx0]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (fgSmallBudget_pos hx0 k).le)] at hfin
    exact hfin.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hsum_budget)
  have htail : (∑' m : ℕ, ∑' ℓ : ℕ,
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (K + 1 + m) * (2⁻¹ : ℝ) ^ (ℓ + 1)) *
          ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ENNReal.ofReal |P.real (fournierGuillinCell d (K + 1 + m) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (K + 1 + m)) -
              (uniformProbMeasure ξ).real (fournierGuillinCell d (K + 1 + m) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (K + 1 + m))|) ≤
      ENNReal.ofReal (x / 4) := by
    refine (fgOuterHaarTailLe ha hγ hA hlight hM_poly_pos
      (fun r hr ↦ Real.rpow_two r ▸ hM_poly r hr) K N hN ξ).trans
      (ENNReal.ofReal_le_ofReal ?_)
    linarith only [houter_det_cut, hnot_out]
  have hsum_lt : ENNReal.ofReal (x / 2) + ENNReal.ofReal (x / 4) < ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hx0).2 (by linarith only [hx0])
  have htail' : (∑' m : ℕ, ∑' ℓ : ℕ,
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ (m + (K + 1)) * (2⁻¹ : ℝ) ^ (ℓ + 1)) *
          ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ENNReal.ofReal |P.real (fournierGuillinCell d (m + (K + 1)) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (m + (K + 1))) -
              (uniformProbMeasure ξ).real (fournierGuillinCell d (m + (K + 1)) (ℓ + 1) F ∩
                fournierGuillinAnnulus d (m + (K + 1)))|) ≤ ENNReal.ofReal (x / 4) := by
    simpa only [Nat.add_comm (K + 1)] using htail
  have h1 : (∑ k ∈ Finset.range (K + 1), ∑' ℓ : ℕ,
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (ℓ + 1)) *
          ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
            ENNReal.ofReal |P.real (fournierGuillinCell d k (ℓ + 1) F ∩
                fournierGuillinAnnulus d k) -
              (uniformProbMeasure ξ).real (fournierGuillinCell d k (ℓ + 1) F ∩
                fournierGuillinAnnulus d k)|) + ENNReal.ofReal (x / 4) <
      ENNReal.ofReal x :=
    (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hhead).trans hsum_lt
  exact (hW.trans_lt ((add_le_add le_rfl htail').trans_lt h1)).not_ge hξ

private lemma fg_small_Ehd_prob_le {d : ℕ} (hd : 1 ≤ d)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {a γ A : ℝ} (hA : 0 < A) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {k K L_k ℓ : ℕ} (hk_le : k ≤ K) (hℓ_le : ℓ ≤ L_k)
    (hP_Bk : P.real (fournierGuillinAnnulus d k) ≤ fgAnnulusBound γ A a k)
    {C_K0 Cq25 Cq3 Cqd C_raw_L C_L c_head c_raw c_G2 : ℝ}
    (hC_K0_pos : 0 < C_K0) (hCq25_pos : 0 < Cq25) (hCq3_pos : 0 < Cq3) (hCqd_pos : 0 < Cqd)
    (hCq25 : ∀ j : ℕ, (2 : ℝ) ^ ((7 : ℝ) * (j : ℝ)) * (fgAnnulusBound γ A a j) ^ (1 : ℝ) ≤ Cq25)
    (hCq3 : ∀ j : ℕ, (2 : ℝ) ^ ((10 : ℝ) * (j : ℝ)) * (fgAnnulusBound γ A a j) ^ (2 : ℝ) ≤ Cq3)
    (hCqd : ∀ j, 3 ≤ d →
      (2 : ℝ) ^ (d * j) * ((j : ℝ) + 1) ^ (2 * d) *
        (fgAnnulusBound γ A a j) ^ ((d : ℝ) - 1) ≤ Cqd)
    (hC_raw_L_ge1 : 1 ≤ C_raw_L)
    (hC_raw_L_eq : C_raw_L = 32 * Real.sqrt d * C_K0 ^ 3 * 18)
    (hC_L_pos : 0 < C_L) (hC_L_eq : C_L = (Real.log C_raw_L + 2) / Real.log 2 + 1)
    (hlog_ge : 1 ≤ Real.log (2 + 1 / x))
    (hprod_K : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 ≤ C_K0 ^ 4 * (Real.log (2 + 1 / x)) ^ 4)
    (hprod_K2_x : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 2 * x ≤ C_K0 ^ 3 * 18)
    (hprod_K3_x : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 * x ≤ C_K0 ^ 4 * 72)
    (hx_div_K : x / ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3) ≥ x ^ 2 / (C_K0 ^ 4 * 72))
    (h2Lk_lb : 4 * Real.sqrt d * (2 : ℝ) ^ k * fgAnnulusBound γ A a k / fgSmallBudget x k ≤
      (2 : ℝ) ^ L_k)
    (h2Lk_ub : (2 : ℝ) ^ L_k <
      8 * Real.sqrt d * (2 : ℝ) ^ k * fgAnnulusBound γ A a k / fgSmallBudget x k)
    (hc_head_nn : 0 ≤ c_head) (_hc_G2_nn : 0 ≤ c_G2) (_hc_raw_nn : 0 ≤ c_raw)
    (hc_head_le : c_head ≤ 1 / (128 * C_K0 ^ 4 * 72) ∧ c_head ≤ 1 / (4096 * Cq25) ∧
      c_head ≤ 1 / (512 * C_L ^ 2 * Cq25) ∧
      c_head ≤ 1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72) ∧
      c_head ≤ 1 / (1024 * (8 * Real.sqrt d) ^ 3 * Cq3))
    (hc_G2_le : c_G2 ≤ 1 / (8192 * Cq25) ∧ c_G2 ≤ 1 / (128 * C_K0 ^ 3 * 18) ∧
      c_G2 ≤ 1 / (2048 * C_L ^ 2 * Cq25) ∧ c_G2 ≤ 1 / (8192 * Cq25) ∧
      c_G2 ≤ 1 / (16 * (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd))
    (hc_raw_le : c_raw ≤ c_head / 2)
    (hN_G2 : 2 * Real.log 2 ≤ (N : ℝ) * (c_G2 * fgOneRate d x)) :
    (Measure.pi fun _ : Fin N ↦ P)
        {ξ | fgHeadThresh d k L_k x ℓ ≤ ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
          |(uniformProbMeasure ξ).real
              (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
            P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)|} ≤
      ENNReal.ofReal ((Real.exp (-c_raw * (N : ℝ) * fgOneRate d x)) ^ (k + 1 + ℓ)) := by
  let q_k : ℝ := fgAnnulusBound γ A a k
  have hq_pos : 0 < q_k := fgAnnulusBound_pos hA k
  let B_k : ℝ := fgSmallBudget x k
  have hBk_pos : 0 < B_k := fgSmallBudget_pos hx0 k
  have hBk_eq : B_k = x / (4 * ((k : ℝ) + 1) ^ 2) := fgSmallBudget_eq k
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ one_le_two hk_le
  have hBm : MeasurableSet (fournierGuillinAnnulus d k) := measurableSet_fournierGuillinAnnulus d k
  have hq25_bd : (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 5 * q_k ≤ Cq25 := by
    have hk5 : ((k : ℝ) + 1) ^ 5 ≤ ((2 : ℝ) ^ k) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (fgNatAddOneLePow le_rfl k) 5
    calc (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 5 * q_k
        ≤ (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ k) ^ 5 * q_k := by gcongr
      _ = (2 : ℝ) ^ ((7 : ℝ) * (k : ℝ)) * q_k ^ (1 : ℝ) := by
          rw [← pow_mul, ← pow_add, ← Real.rpow_natCast, Real.rpow_one]
          congr 2; push_cast; ring
      _ ≤ Cq25 := hCq25 k
  have hQ_meas : ∀ F : Fin d → Fin (2 ^ (ℓ + 1)), MeasurableSet
      (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) := fun F ↦
    (measurableSet_fournierGuillinCell d k (ℓ + 1) F).inter hBm
  have hQ_disj : Pairwise (Disjoint on fun F : Fin d → Fin (2 ^ (ℓ + 1)) ↦
      fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) := fun F G hFG ↦
    (pairwise_disjoint_fournierGuillinCell d k (ℓ + 1) hFG).mono
      inter_subset_left inter_subset_left
  have hQ_sub : ∀ F : Fin d → Fin (2 ^ (ℓ + 1)),
      fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k ⊆
        fournierGuillinAnnulus d k := fun _ ↦ inter_subset_right
  have hben := fgDisjointL1TailLe P hQ_meas hQ_disj hQ_sub hq_pos hP_Bk hN
    (t := fgHeadThresh d k L_k x ℓ)
    (by dsimp [fgHeadThresh]; have := fgHeadWeight_nonneg d L_k ℓ; positivity)
  have hcard : (Fintype.card (Fin d → Fin (2 ^ (ℓ + 1))) : ℝ) = (2 : ℝ) ^ (d * (ℓ + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
    push_cast; rfl
  let rate : ℝ := fgOneRate d x
  have hhead_exp : c_G2 * rate * (2 : ℝ) ^ (d * (ℓ + 1)) ≤
        min ((fgHeadThresh d k L_k x ℓ) ^ 2 / (4 * q_k)) (fgHeadThresh d k L_k x ℓ / 2) ∧
      c_head * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * rate ≤
        min ((fgHeadThresh d k L_k x ℓ) ^ 2 / (4 * q_k)) (fgHeadThresh d k L_k x ℓ / 2) := by
    by_cases hd1 : d ≤ 1
    · have hd_eq1 : d = 1 := by omega
      have hrate1 : rate = x ^ 2 := by
        dsimp [rate]; exact fgOneRate_of_le_one hd1 x
      have ht_h_eq : fgHeadThresh d k L_k x ℓ =
          (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ * (B_k / 2) / (1 * (2 : ℝ) ^ k) := by
        dsimp [fgHeadThresh, fgHeadWeight, B_k]
        split_ifs; rw [hd_eq1, Nat.cast_one, Real.sqrt_one]
      have h2Lk_ub1 : (2 : ℝ) ^ L_k < 8 * 1 * (2 : ℝ) ^ k * q_k / B_k := by
        simpa [hd_eq1] using h2Lk_ub
      obtain ⟨ha, hb, hc⟩ := small_head_dimOne_bounds hx0 hq_pos hBk_pos
        hC_K0_pos hCq25_pos hk_le hℓ_le hBk_eq h2Lk_ub1 hprod_K2_x hprod_K3_x hq25_bd
      rw [← ht_h_eq] at ha hb hc
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [hd_eq1, hrate1]
        refine hc.trans' ?_; gcongr; exact le_min hc_G2_le.1 hc_G2_le.2.1
      · rw [hrate1, le_min_iff]; constructor
        · refine hb.trans' ?_; gcongr; exact hc_head_le.2.1
        · refine ha.trans' ?_; gcongr; exact hc_head_le.1
    · by_cases hd2 : d = 2
      · have hrate2 : rate = (x / Real.log (2 + 1 / x)) ^ 2 := by
          dsimp [rate]; rw [hd2]; exact fgOneRate_two x
        have hq_le1 : q_k ≤ 1 := fgAnnulusBound_le_one γ A a k
        have hLk_log : (L_k : ℝ) + 1 ≤ C_L * Real.log (2 + 1 / x) := by
          have h2Lk_pow : (2 : ℝ) ^ L_k ≤ C_raw_L / x ^ 2 := by
            calc (2 : ℝ) ^ L_k ≤ 8 * Real.sqrt d * (2 : ℝ) ^ k * q_k / B_k := h2Lk_ub.le
              _ ≤ 8 * Real.sqrt d * (2 : ℝ) ^ K * 1 / (x / (4 * ((K : ℝ) + 1) ^ 2)) := by
                  rw [hBk_eq]
                  have h4k : 4 * ((k : ℝ) + 1) ^ 2 ≤ 4 * ((K : ℝ) + 1) ^ 2 := by gcongr
                  have hden_pos : 0 < x / (4 * ((K : ℝ) + 1) ^ 2) := by positivity
                  refine div_le_div₀ (by positivity) (by gcongr) hden_pos ?_
                  exact div_le_div_of_nonneg_left hx0.le (by positivity) h4k
              _ = 32 * Real.sqrt d * ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 2 * x) / x ^ 2 := by
                  field_simp [hx0.ne']; ring
              _ ≤ 32 * Real.sqrt d * (C_K0 ^ 3 * 18) / x ^ 2 := by gcongr
              _ = C_raw_L / x ^ 2 := by rw [hC_raw_L_eq]; ring
          have hlog_Lk : (L_k : ℝ) * Real.log 2 ≤ Real.log (C_raw_L / x ^ 2) := by
            rw [← Real.log_pow]
            exact Real.log_le_log (by positivity) h2Lk_pow
          have hlog_rhs : Real.log (C_raw_L / x ^ 2) ≤
              (Real.log C_raw_L + 2) * Real.log (2 + 1 / x) := by
            rw [div_eq_mul_inv, Real.log_mul (by linarith only [hC_raw_L_ge1]) (by positivity),
              Real.log_inv, Real.log_pow, Nat.cast_ofNat]
            have h1x : -Real.log x = Real.log (1 / x) := by
              rw [Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub]
            have hle_log : Real.log (1 / x) ≤ Real.log (2 + 1 / x) :=
              Real.log_le_log (by positivity) (by linarith only [hx0])
            nlinarith only [Real.log_nonneg hC_raw_L_ge1, hlog_ge, h1x, hle_log]
          have hL_div : (L_k : ℝ) ≤
              ((Real.log C_raw_L + 2) / Real.log 2) * Real.log (2 + 1 / x) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
            linarith only [hlog_Lk, hlog_rhs]
          rw [hC_L_eq, add_mul, one_mul]; linarith only [hL_div, hlog_ge]
        have ht_h_eq : fgHeadThresh d k L_k x ℓ =
            (1 / ((L_k : ℝ) + 1)) * (2 : ℝ) ^ ℓ * (B_k / 2) / (Real.sqrt 2 * (2 : ℝ) ^ k) := by
          dsimp [fgHeadThresh, fgHeadWeight, B_k]
          split_ifs; rw [hd2, Nat.cast_ofNat]
        have h2Lk_ub2 : (2 : ℝ) ^ L_k < 8 * Real.sqrt 2 * (2 : ℝ) ^ k * q_k / B_k := by
          simpa [hd2] using h2Lk_ub
        obtain ⟨ha, hb, hc⟩ := small_head_dimTwo_bounds hx0 hx1 hq_pos hBk_pos
          hC_K0_pos hC_L_pos hCq25_pos hk_le hℓ_le hBk_eq hLk_log h2Lk_ub2 hprod_K hx_div_K hq25_bd
        rw [← ht_h_eq] at ha hb hc
        refine ⟨?_, ?_⟩
        · conv_lhs => rw [hd2, hrate2]
          refine hc.trans' ?_; gcongr; exact le_min hc_G2_le.2.2.1 hc_G2_le.2.2.2.1
        · rw [hrate2, le_min_iff]; constructor
          · refine ha.trans' ?_; gcongr; exact hc_head_le.2.2.1
          · refine hb.trans' ?_; gcongr; exact hc_head_le.2.2.2.1
      · have hd3 : 3 ≤ d := by omega
        have hrate3 : rate = x ^ d := by
          dsimp [rate]; exact fgOneRate_of_three_le hd3 x
        have hq3_bd : (2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 7 * q_k ^ 2 ≤ Cq3 := by
          have hk7 : ((k : ℝ) + 1) ^ 7 ≤ ((2 : ℝ) ^ k) ^ 7 :=
            pow_le_pow_left₀ (by positivity) (fgNatAddOneLePow le_rfl k) 7
          have hexp : ((3 * k + k * 7 : ℕ) : ℝ) = (10 : ℝ) * (k : ℝ) := by push_cast; ring
          calc (2 : ℝ) ^ (3 * k) * ((k : ℝ) + 1) ^ 7 * q_k ^ 2
              ≤ (2 : ℝ) ^ (3 * k) * ((2 : ℝ) ^ k) ^ 7 * q_k ^ 2 := by gcongr
            _ = (2 : ℝ) ^ ((10 : ℝ) * (k : ℝ)) * q_k ^ (2 : ℝ) := by
                rw [← pow_mul, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_two q_k, hexp]
            _ ≤ Cq3 := hCq3 k
        have hqd_bd : (2 : ℝ) ^ (d * k) * ((k : ℝ) + 1) ^ (2 * d) * q_k ^ ((d : ℝ) - 1) ≤ Cqd :=
          hCqd k hd3
        have ht_h_eq : fgHeadThresh d k L_k x ℓ =
            (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (L_k - ℓ) * (2 : ℝ) ^ ℓ * (B_k / 2) /
              (Real.sqrt d * (2 : ℝ) ^ k) := by
          dsimp [fgHeadThresh, fgHeadWeight, B_k]; split_ifs; rfl
        obtain ⟨ha, hb⟩ := small_head_dimHigh_bounds hd3 hx0 hx1 hq_pos hBk_pos
          hCq3_pos hCqd_pos hℓ_le hBk_eq h2Lk_lb h2Lk_ub hq3_bd hqd_bd
        rw [← ht_h_eq] at ha hb
        refine ⟨?_, ?_⟩
        · rw [hrate3]; refine hb.trans' ?_; gcongr; exact hc_G2_le.2.2.2.2
        · rw [hrate3]; refine ha.trans' ?_; gcongr; exact hc_head_le.2.2.2.2
  have hG2_sat : (2 : ℝ) ^ (d * (ℓ + 1)) * Real.log 2 ≤
      (1 / 2) * (N : ℝ) *
        min ((fgHeadThresh d k L_k x ℓ) ^ 2 / (4 * q_k)) (fgHeadThresh d k L_k x ℓ / 2) := by
    calc (2 : ℝ) ^ (d * (ℓ + 1)) * Real.log 2
        ≤ (2 : ℝ) ^ (d * (ℓ + 1)) * ((1 / 2) * (N : ℝ) * (c_G2 * rate)) := by
          gcongr; linarith only [hN_G2]
      _ = (1 / 2) * (N : ℝ) * (c_G2 * rate * (2 : ℝ) ^ (d * (ℓ + 1))) := by ring
      _ ≤ (1 / 2) * (N : ℝ) *
            min ((fgHeadThresh d k L_k x ℓ) ^ 2 / (4 * q_k)) (fgHeadThresh d k L_k x ℓ / 2) := by
          gcongr; exact hhead_exp.1
  rw [hcard] at hben
  rw [← Real.exp_nat_mul]
  refine hben.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have hkl_le : (k : ℝ) + 1 + (ℓ : ℝ) ≤ ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) := by
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hℓ0 : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
    nlinarith only [hk0, hℓ0]
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrate_nn : 0 ≤ rate := (fgOneRate_pos hx0).le
  have hexp_eq : ((k + 1 + ℓ : ℕ) : ℝ) * (-c_raw * (N : ℝ) * rate) =
      -c_raw * ((k : ℝ) + 1 + (ℓ : ℝ)) * (N : ℝ) * rate := by push_cast; ring
  have h_half : (2 : ℝ) ^ (d * (ℓ + 1)) * Real.log 2 -
      (N : ℝ) * min ((fgHeadThresh d k L_k x ℓ) ^ 2 / (4 * q_k)) (fgHeadThresh d k L_k x ℓ / 2) ≤
      -((1 / 2) * (N : ℝ) *
        min ((fgHeadThresh d k L_k x ℓ) ^ 2 / (4 * q_k)) (fgHeadThresh d k L_k x ℓ / 2)) := by
    linarith only [hG2_sat]
  have h_rest : -((1 / 2) * (N : ℝ) *
        min ((fgHeadThresh d k L_k x ℓ) ^ 2 / (4 * q_k)) (fgHeadThresh d k L_k x ℓ / 2)) ≤
      -(c_head / 2) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * (N : ℝ) * rate := by
    have h1 := mul_le_mul_of_nonneg_left hhead_exp.2 (by positivity : 0 ≤ (1 / 2) * (N : ℝ))
    linarith only [h1]
  have h_final : -(c_head / 2) * ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * (N : ℝ) * rate ≤
      -c_raw * ((k : ℝ) + 1 + (ℓ : ℝ)) * (N : ℝ) * rate := by
    have hklN : ((k : ℝ) + 1 + (ℓ : ℝ)) * (N : ℝ) * rate ≤
        ((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * (N : ℝ) * rate := by gcongr
    have hc1 : c_raw * (((k : ℝ) + 1 + (ℓ : ℝ)) * (N : ℝ) * rate) ≤
        (c_head / 2) * (((k : ℝ) + 1) * ((ℓ : ℝ) + 1) * (N : ℝ) * rate) :=
      mul_le_mul hc_raw_le hklN (by positivity) (by positivity)
    linarith only [hc1]
  exact (h_half.trans (h_rest.trans h_final)).trans_eq hexp_eq.symm

private lemma fg_small_Ek_prob_le {d : ℕ} (hd : 1 ≤ d)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    {a γ A : ℝ} (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A)
    {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {k K : ℕ} (hk_le : k ≤ K)
    {C_K0 Cq25 Cq3 Cqd C_raw_L C_L c_k1 c_head c_raw c_G2 : ℝ}
    (hC_K0_pos : 0 < C_K0) (hCq25_pos : 0 < Cq25) (hCq3_pos : 0 < Cq3) (hCqd_pos : 0 < Cqd)
    (hCq25 : ∀ j : ℕ, (2 : ℝ) ^ ((7 : ℝ) * (j : ℝ)) * (fgAnnulusBound γ A a j) ^ (1 : ℝ) ≤ Cq25)
    (hCq3 : ∀ j : ℕ, (2 : ℝ) ^ ((10 : ℝ) * (j : ℝ)) * (fgAnnulusBound γ A a j) ^ (2 : ℝ) ≤ Cq3)
    (hCqd : ∀ j, 3 ≤ d →
      (2 : ℝ) ^ (d * j) * ((j : ℝ) + 1) ^ (2 * d) *
        (fgAnnulusBound γ A a j) ^ ((d : ℝ) - 1) ≤ Cqd)
    (hC_raw_L_ge1 : 1 ≤ C_raw_L)
    (hC_raw_L_eq : C_raw_L = 32 * Real.sqrt d * C_K0 ^ 3 * 18)
    (hC_L_pos : 0 < C_L) (hC_L_eq : C_L = (Real.log C_raw_L + 2) / Real.log 2 + 1)
    (hlog_ge : 1 ≤ Real.log (2 + 1 / x))
    (hprod_K : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 ≤ C_K0 ^ 4 * (Real.log (2 + 1 / x)) ^ 4)
    (hprod_K2_x : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 2 * x ≤ C_K0 ^ 3 * 18)
    (hprod_K3_x : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 * x ≤ C_K0 ^ 4 * 72)
    (hx_div_K : x / ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3) ≥ x ^ 2 / (C_K0 ^ 4 * 72))
    (hc_k1_eq : c_k1 = 1 / (16 * Real.sqrt d * C_K0 ^ 4 * 72))
    (hc_head_nn : 0 ≤ c_head) (hc_G2_nn : 0 ≤ c_G2) (hc_raw_nn : 0 ≤ c_raw)
    (hc_head_le : c_head ≤ 1 / (128 * C_K0 ^ 4 * 72) ∧ c_head ≤ 1 / (4096 * Cq25) ∧
      c_head ≤ 1 / (512 * C_L ^ 2 * Cq25) ∧
      c_head ≤ 1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72) ∧
      c_head ≤ 1 / (1024 * (8 * Real.sqrt d) ^ 3 * Cq3))
    (hc_G2_le : c_G2 ≤ 1 / (8192 * Cq25) ∧ c_G2 ≤ 1 / (128 * C_K0 ^ 3 * 18) ∧
      c_G2 ≤ 1 / (2048 * C_L ^ 2 * Cq25) ∧ c_G2 ≤ 1 / (8192 * Cq25) ∧
      c_G2 ≤ 1 / (16 * (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd))
    (hc_raw_le_k1 : c_raw ≤ c_k1 / 2) (hc_raw_le_head : c_raw ≤ c_head / 2)
    (hrate_le_sq : fgOneRate d x ≤ x ^ 2)
    (hr_le_half : Real.exp (-c_raw * (N : ℝ) * fgOneRate d x) ≤ 1 / 2)
    (hN_G2 : 2 * Real.log 2 ≤ (N : ℝ) * (c_G2 * fgOneRate d x)) :
    (Measure.pi fun _ : Fin N ↦ P) (fgSmallAnnulusEv d N P x k) ≤
      ENNReal.ofReal (3 * (Real.exp (-c_raw * (N : ℝ) * fgOneRate d x)) ^ (k + 1)) := by
  let μN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let rate : ℝ := fgOneRate d x
  have hrate_pos : 0 < rate := fgOneRate_pos hx0
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hk_r : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_le
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ one_le_two hk_le
  let q_k : ℝ := fgAnnulusBound γ A a k
  have hq_pos : 0 < q_k := fgAnnulusBound_pos hA k
  have hP_Bk : P.real (fournierGuillinAnnulus d k) ≤ q_k :=
    fgMeasureRealAnnulusLe (zero_lt_one.trans ha).le hγ.le hA hlight k
  have hBm : MeasurableSet (fournierGuillinAnnulus d k) := measurableSet_fournierGuillinAnnulus d k
  let B_k : ℝ := fgSmallBudget x k
  have hBk_pos : 0 < B_k := fgSmallBudget_pos hx0 k
  have hBk_eq : B_k = x / (4 * ((k : ℝ) + 1) ^ 2) := fgSmallBudget_eq k
  let t_k : ℝ := B_k / (2 * Real.sqrt d * (2 : ℝ) ^ k)
  have htk_eq : t_k = x / (8 * Real.sqrt d * (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2) := by
    dsimp [t_k]; rw [hBk_eq]; field_simp [hd_pos.ne']; ring
  have htk_lb : c_k1 * ((k : ℝ) + 1) * rate ≤ t_k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : t_k = (x / ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 3)) * ((k : ℝ) + 1) /
        (8 * Real.sqrt d) := by
      rw [htk_eq]
      have hpow3 : ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) := by ring
      rw [hpow3]
      field_simp [hd_pos.ne', hk_pos.ne']
    have hden : (2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 :=
      mul_le_mul h2k_le (pow_le_pow_left₀ (by positivity) hk_r 3) (by positivity) (by positivity)
    have hdiv : x / ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3) ≤
        x / ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 3) :=
      div_le_div_of_nonneg_left hx0.le (by positivity) hden
    have hc_k1_nn : 0 ≤ c_k1 := by rw [hc_k1_eq]; positivity
    calc c_k1 * ((k : ℝ) + 1) * rate
        ≤ c_k1 * ((k : ℝ) + 1) * x ^ 2 := mul_le_mul_of_nonneg_left hrate_le_sq (by positivity)
      _ = (x ^ 2 / (C_K0 ^ 4 * 72)) * ((k : ℝ) + 1) / (16 * Real.sqrt d) := by
          rw [hc_k1_eq]; field_simp [hd_pos.ne', hC_K0_pos.ne']
      _ ≤ (x / ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3)) * ((k : ℝ) + 1) / (16 * Real.sqrt d) := by
          gcongr
      _ ≤ (x / ((2 : ℝ) ^ k * ((k : ℝ) + 1) ^ 3)) * ((k : ℝ) + 1) / (8 * Real.sqrt d) := by
          gcongr; linarith only [hd_pos]
      _ = t_k := h1.symm
  have hsingle_t : ∀ t : ℝ, t_k ≤ t → 2 * q_k ≤ t →
      μN {ξ | t ≤ (uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
          P.real (fournierGuillinAnnulus d k)} ≤
        ENNReal.ofReal ((Real.exp (-c_raw * (N : ℝ) * rate)) ^ (k + 1)) := by
    intro t htt ht2q
    refine (fgSingleSetUpperTailLe P hBm hP_Bk hN ht2q).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
    have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 : (k + 1 : ℕ) * (-c_raw * (N : ℝ) * rate) =
        -c_raw * ((k : ℝ) + 1) * (N : ℝ) * rate := by push_cast; ring
    rw [h1]
    have hstep1 : c_raw * ((k : ℝ) + 1) * rate ≤ (c_k1 / 2) * ((k : ℝ) + 1) * rate := by gcongr
    have hstep2 : (c_k1 / 2) * ((k : ℝ) + 1) * rate ≤ t_k / 2 :=
      calc (c_k1 / 2) * ((k : ℝ) + 1) * rate
          = (c_k1 * ((k : ℝ) + 1) * rate) / 2 := by ring
        _ ≤ t_k / 2 := div_le_div_of_nonneg_right htk_lb zero_le_two
    have hstep3 : c_raw * ((k : ℝ) + 1) * rate ≤ t / 2 :=
      (hstep1.trans hstep2).trans (div_le_div_of_nonneg_right htt zero_le_two)
    have hmul := mul_le_mul_of_nonneg_left hstep3 hN0
    linarith only [hmul]
  have hsum_k_le_ofReal : ∀ (ξ : Fin N → EuclideanSpace ℝ (Fin d)),
      (∑' ℓ : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k ℓ)) ≤
        ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * (2 * q_k +
          max 0 ((uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
            P.real (fournierGuillinAnnulus d k)))) := fun ξ ↦ by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have := isProbabilityMeasure_uniformProbMeasure ξ
    have hl : ∀ ℓ : ℕ,
        fgSmallTerm d P ξ k ℓ ≤ Real.sqrt d * (2 : ℝ) ^ k * (2 * q_k +
          max 0 ((uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
            P.real (fournierGuillinAnnulus d k))) * (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ ℓ := fun ℓ ↦ by
      dsimp [fgSmallTerm]
      have hc := fgCellRealL1Le P (uniformProbMeasure ξ) k ℓ
      have hc' : ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
          |P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
            (uniformProbMeasure ξ).real
              (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| ≤
          2 * q_k + max 0 ((uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
            P.real (fournierGuillinAnnulus d k)) :=
        hc.trans (add_le_add (mul_le_mul_of_nonneg_left hP_Bk two_pos.le) (le_max_right (0 : ℝ) _))
      calc Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (ℓ + 1) * _
          ≤ Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (ℓ + 1) *
              (2 * q_k + max 0 ((uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
                P.real (fournierGuillinAnnulus d k))) :=
            mul_le_mul_of_nonneg_left hc' (by positivity)
        _ = _ := by rw [pow_succ]; ring
    calc ∑' ℓ : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k ℓ)
        ≤ ∑' ℓ : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * (2 * q_k +
            max 0 ((uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
              P.real (fournierGuillinAnnulus d k))) * (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ ℓ) :=
          tsum_le_tsum (fun ℓ ↦ ENNReal.ofReal_le_ofReal (hl ℓ))
      _ = ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * (2 * q_k +
            max 0 ((uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
              P.real (fournierGuillinAnnulus d k))) * (2⁻¹ : ℝ) / (1 - 2⁻¹)) :=
          fgTsumOfRealMulPow (by positivity) (by norm_num) (by norm_num)
      _ = _ := by congr 1; ring
  by_cases hsmall_k : 2 * Real.sqrt d * (2 : ℝ) ^ k * q_k ≤ B_k / 2
  · have hsub_k : fgSmallAnnulusEv d N P x k ⊆ {ξ | t_k ≤
        (uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
          P.real (fournierGuillinAnnulus d k)} := fun ξ hξ ↦ by
      have hle_sum := hξ.trans (hsum_k_le_ofReal ξ)
      have hr_le : B_k ≤ Real.sqrt d * (2 : ℝ) ^ k * (2 * q_k +
          max 0 ((uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
            P.real (fournierGuillinAnnulus d k))) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_sum
      have hdiff_pos : 0 < (uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
          P.real (fournierGuillinAnnulus d k) := by
        by_contra hno
        rw [max_eq_left (not_lt.1 hno), add_zero] at hr_le
        linarith only [hr_le, hsmall_k, hBk_pos]
      rw [max_eq_right hdiff_pos.le] at hr_le
      dsimp [t_k]; rw [div_le_iff₀ (by positivity)]; linarith only [hr_le, hsmall_k]
    have ht_2q : 2 * q_k ≤ t_k := by
      dsimp [t_k]; rw [le_div_iff₀ (by positivity)]; linarith only [hsmall_k]
    refine (measure_mono hsub_k).trans ((hsingle_t t_k le_rfl ht_2q).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    linarith only [show 0 ≤ (Real.exp (-c_raw * (N : ℝ) * rate)) ^ (k + 1) by positivity]
  · push Not at hsmall_k
    have hexL : ∃ L : ℕ, 2 * Real.sqrt d * (2 : ℝ) ^ k * q_k * (2⁻¹ : ℝ) ^ (L + 1) ≤ B_k / 4 := by
      have ht_z : Tendsto (fun L : ℕ ↦ 2 * Real.sqrt d * (2 : ℝ) ^ k * q_k *
          (2⁻¹ : ℝ) ^ (L + 1)) atTop (𝓝 0) := by
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2⁻¹ : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
        simpa using h0.const_mul (2 * Real.sqrt d * (2 : ℝ) ^ k * q_k)
      obtain ⟨L, hL⟩ :=
        ((tendsto_order.1 ht_z).2 (B_k / 4) (div_pos hBk_pos (by norm_num))).exists
      exact ⟨L, hL.le⟩
    let L_k : ℕ := Nat.find hexL
    have hLk_stop : 2 * Real.sqrt d * (2 : ℝ) ^ k * q_k * (2⁻¹ : ℝ) ^ (L_k + 1) ≤ B_k / 4 :=
      Nat.find_spec hexL
    have hLk_pos : 1 ≤ L_k := by
      by_contra h0
      have hL0 : L_k = 0 := by omega
      have hstop0 := hLk_stop; rw [hL0] at hstop0; norm_num at hstop0
      linarith only [hstop0, hsmall_k]
    have hLk_min : B_k / 4 < 2 * Real.sqrt d * (2 : ℝ) ^ k * q_k * (2⁻¹ : ℝ) ^ L_k := by
      have := Nat.find_min hexL (Nat.sub_lt hLk_pos zero_lt_one)
      rwa [Nat.sub_add_cancel hLk_pos, not_le] at this
    have h2Lk_lb : 4 * Real.sqrt d * (2 : ℝ) ^ k * q_k / B_k ≤ (2 : ℝ) ^ L_k := by
      rw [div_le_iff₀ hBk_pos]
      have hst : (2 * Real.sqrt d * (2 : ℝ) ^ k * q_k / 2) / (2 : ℝ) ^ L_k ≤ B_k / 4 := by
        calc (2 * Real.sqrt d * (2 : ℝ) ^ k * q_k / 2) / (2 : ℝ) ^ L_k
            = 2 * Real.sqrt d * (2 : ℝ) ^ k * q_k * (2⁻¹ : ℝ) ^ (L_k + 1) := by
              rw [pow_succ', inv_pow]; ring
          _ ≤ B_k / 4 := hLk_stop
      have hst' := (div_le_iff₀ (by positivity)).1 hst
      calc 4 * Real.sqrt d * (2 : ℝ) ^ k * q_k
          = 4 * (2 * Real.sqrt d * (2 : ℝ) ^ k * q_k / 2) := by ring
        _ ≤ 4 * ((B_k / 4) * (2 : ℝ) ^ L_k) := by gcongr
        _ = (2 : ℝ) ^ L_k * B_k := by ring
    have h2Lk_ub : (2 : ℝ) ^ L_k < 8 * Real.sqrt d * (2 : ℝ) ^ k * q_k / B_k := by
      rw [lt_div_iff₀ hBk_pos]
      have hmn := hLk_min
      rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at hmn
      linarith only [hmn]
    let t_tail : ℝ := B_k / (4 * Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (L_k + 1))
    let E_tail : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
      {ξ | t_tail ≤ (uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
        P.real (fournierGuillinAnnulus d k)}
    let E_hd : ℕ → Set (Fin N → EuclideanSpace ℝ (Fin d)) := fun ℓ ↦
      {ξ | fgHeadThresh d k L_k x ℓ ≤ ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
        |(uniformProbMeasure ξ).real
            (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
          P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)|}
    have hsub_split :
        fgSmallAnnulusEv d N P x k ⊆ E_tail ∪ ⋃ ℓ ∈ Finset.range (L_k + 1), E_hd ℓ := by
      intro ξ hξ
      by_contra hnot
      rw [Set.mem_union, Set.mem_iUnion₂] at hnot
      push Not at hnot
      obtain ⟨hntail, hnhd⟩ := hnot
      have hhd_le : ∑ ℓ ∈ Finset.range (L_k + 1), ENNReal.ofReal (fgSmallTerm d P ξ k ℓ) ≤
          ENNReal.ofReal (B_k / 4) := by
        have hpt_ℓ : ∀ ℓ ∈ Finset.range (L_k + 1),
            fgSmallTerm d P ξ k ℓ ≤ fgHeadWeight d L_k ℓ * (B_k / 4) := by
          intro ℓ hℓ
          have hlt : ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
              |(uniformProbMeasure ξ).real
                  (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| <
              fgHeadThresh d k L_k x ℓ := lt_of_not_ge (hnhd ℓ hℓ)
          have heq_abs : ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
              |P.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                (uniformProbMeasure ξ).real
                  (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| <
              fgHeadThresh d k L_k x ℓ := by simpa only [abs_sub_comm] using hlt
          dsimp [fgSmallTerm]
          calc Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (ℓ + 1) * _
              ≤ Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (ℓ + 1) * fgHeadThresh d k L_k x ℓ :=
                mul_le_mul_of_nonneg_left heq_abs.le (by positivity)
            _ = fgHeadWeight d L_k ℓ * (B_k / 4) := by
                dsimp [fgHeadThresh, B_k]; rw [pow_succ', inv_pow]; field_simp [hd_pos.ne']; ring
        calc ∑ ℓ ∈ Finset.range (L_k + 1), ENNReal.ofReal (fgSmallTerm d P ξ k ℓ)
            ≤ ∑ ℓ ∈ Finset.range (L_k + 1), ENNReal.ofReal (fgHeadWeight d L_k ℓ * (B_k / 4)) :=
              Finset.sum_le_sum fun ℓ hℓ ↦ ENNReal.ofReal_le_ofReal (hpt_ℓ ℓ hℓ)
          _ = ENNReal.ofReal (∑ ℓ ∈ Finset.range (L_k + 1), fgHeadWeight d L_k ℓ * (B_k / 4)) :=
              (ENNReal.ofReal_sum_of_nonneg fun ℓ _ ↦
                mul_nonneg (fgHeadWeight_nonneg d L_k ℓ) (by positivity)).symm
          _ ≤ ENNReal.ofReal (B_k / 4) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← Finset.sum_mul]
              exact (mul_le_mul_of_nonneg_right (fgHeadWeight_sum_le_one d L_k)
                (by positivity)).trans_eq (one_mul _)
      have htail_le : (∑' j : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k (j + (L_k + 1)))) ≤
          ENNReal.ofReal (B_k / 2) := by
        have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
        have := isProbabilityMeasure_uniformProbMeasure ξ
        have hdiff_lt : (uniformProbMeasure ξ).real (fournierGuillinAnnulus d k) -
            P.real (fournierGuillinAnnulus d k) < t_tail := lt_of_not_ge hntail
        have hgeom : ∀ j : ℕ, fgSmallTerm d P ξ k (j + (L_k + 1)) ≤
            Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (L_k + 1) *
              (2 * q_k + t_tail) * (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ j := fun j ↦ by
          dsimp [fgSmallTerm]
          have hc := fgCellRealL1Le P (uniformProbMeasure ξ) k (j + (L_k + 1))
          have hc' : ∑ F : Fin d → Fin (2 ^ (j + (L_k + 1) + 1)),
              |P.real (fournierGuillinCell d k (j + (L_k + 1) + 1) F ∩
                  fournierGuillinAnnulus d k) -
                (uniformProbMeasure ξ).real (fournierGuillinCell d k (j + (L_k + 1) + 1) F ∩
                  fournierGuillinAnnulus d k)| ≤
              2 * q_k + t_tail := by linarith only [hc, hP_Bk, hdiff_lt]
          have hpow : (2⁻¹ : ℝ) ^ (j + (L_k + 1) + 1) =
              (2⁻¹ : ℝ) ^ (L_k + 1) * (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ j := by
            rw [show j + (L_k + 1) + 1 = (L_k + 1) + 1 + j by ring, pow_add, pow_add]; ring
          calc Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (j + (L_k + 1) + 1) * _
              ≤ Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (j + (L_k + 1) + 1) *
                  (2 * q_k + t_tail) := mul_le_mul_of_nonneg_left hc' (by positivity)
            _ = _ := by rw [hpow]; ring
        have hbound_val : Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (L_k + 1) *
            (2 * q_k + t_tail) ≤ B_k / 2 := by
          have h1 : 2 * Real.sqrt d * (2 : ℝ) ^ k * q_k * (2⁻¹ : ℝ) ^ (L_k + 1) ≤ B_k / 4 :=
            hLk_stop
          have h2 : Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (L_k + 1) * t_tail = B_k / 4 := by
            dsimp [t_tail]; field_simp [hd_pos.ne']
          linarith only [h1, h2]
        calc ∑' j : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k (j + (L_k + 1)))
            ≤ ∑' j : ℕ, ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (L_k + 1) *
                (2 * q_k + t_tail) * (2⁻¹ : ℝ) * (2⁻¹ : ℝ) ^ j) :=
              tsum_le_tsum (fun j ↦ ENNReal.ofReal_le_ofReal (hgeom j))
          _ = ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (L_k + 1) *
                (2 * q_k + t_tail) * (2⁻¹ : ℝ) / (1 - 2⁻¹)) :=
              fgTsumOfRealMulPow (by positivity) (by norm_num) (by norm_num)
          _ ≤ ENNReal.ofReal (B_k / 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              calc _ = Real.sqrt d * (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (L_k + 1) *
                      (2 * q_k + t_tail) := by ring
                _ ≤ B_k / 2 := hbound_val
      have htot_k : (∑' ℓ : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k ℓ)) < ENNReal.ofReal B_k := by
        rw [← fgSumAddTsumNatAdd (L_k + 1)]
        have hadd_le : (∑ ℓ ∈ Finset.range (L_k + 1), ENNReal.ofReal (fgSmallTerm d P ξ k ℓ)) +
            (∑' j : ℕ, ENNReal.ofReal (fgSmallTerm d P ξ k (j + (L_k + 1)))) ≤
            ENNReal.ofReal (B_k / 4 + B_k / 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add hhd_le htail_le
        have hlt_B : ENNReal.ofReal (B_k / 4 + B_k / 2) < ENNReal.ofReal B_k :=
          (ENNReal.ofReal_lt_ofReal_iff hBk_pos).2 (by linarith only [hBk_pos])
        exact hadd_le.trans_lt hlt_B
      exact htot_k.not_ge hξ
    have ht_tail_2q : 2 * q_k ≤ t_tail := by
      dsimp [t_tail]; rw [le_div_iff₀ (by positivity)]; linarith only [hLk_stop]
    have ht_tail_ge : t_k ≤ t_tail := by
      dsimp [t_k, t_tail]
      refine div_le_div_of_nonneg_left hBk_pos.le (by positivity) ?_
      have hpow1 : (2⁻¹ : ℝ) ^ (L_k + 1) ≤ (2⁻¹ : ℝ) := by
        calc (2⁻¹ : ℝ) ^ (L_k + 1) ≤ (2⁻¹ : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) ≤ 1)
                (Nat.le_add_left 1 L_k)
          _ = 2⁻¹ := pow_one _
      have hpow2 := mul_le_mul_of_nonneg_left hpow1
        (by positivity : 0 ≤ 4 * Real.sqrt d * (2 : ℝ) ^ k)
      linarith only [hpow2]
    have hE_tail_le : μN E_tail ≤ ENNReal.ofReal ((Real.exp (-c_raw * (N : ℝ) * rate)) ^ (k + 1)) :=
      hsingle_t t_tail ht_tail_ge ht_tail_2q
    have hhd_sum : (∑ ℓ ∈ Finset.range (L_k + 1), μN (E_hd ℓ)) ≤
        ENNReal.ofReal (2 * (Real.exp (-c_raw * (N : ℝ) * rate)) ^ (k + 1)) := by
      let r : ℝ := Real.exp (-c_raw * (N : ℝ) * rate)
      calc ∑ ℓ ∈ Finset.range (L_k + 1), μN (E_hd ℓ)
          ≤ ∑ ℓ ∈ Finset.range (L_k + 1), ENNReal.ofReal (r ^ (k + 1) * r ^ ℓ) := by
            refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
            have hℓ_le : ℓ ≤ L_k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
            exact (fg_small_Ehd_prob_le hd hA hN hx0 hx1 hk_le hℓ_le hP_Bk
              hC_K0_pos hCq25_pos hCq3_pos hCqd_pos hCq25 hCq3 hCqd hC_raw_L_ge1 hC_raw_L_eq
              hC_L_pos hC_L_eq hlog_ge hprod_K hprod_K2_x hprod_K3_x hx_div_K h2Lk_lb h2Lk_ub
              hc_head_nn hc_G2_nn hc_raw_nn hc_head_le hc_G2_le hc_raw_le_head hN_G2).trans_eq
              (by rw [pow_add])
        _ = ENNReal.ofReal (r ^ (k + 1) * ∑ ℓ ∈ Finset.range (L_k + 1), r ^ ℓ) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ by positivity), Finset.mul_sum]
        _ ≤ ENNReal.ofReal (r ^ (k + 1) * 2) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have hgeom := fg_sum_range_pow_le_of_lt_one (Real.exp_pos _).le
              (hr_le_half.trans_lt (by norm_num)) (L_k + 1)
            have h1r : 1 - r ≥ 1 / 2 := by linarith only [hr_le_half]
            calc ∑ ℓ ∈ Finset.range (L_k + 1), r ^ ℓ ≤ 1 / (1 - r) := hgeom
              _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) h1r
              _ = 2 := by norm_num
        _ = _ := by congr 1; ring
    calc μN (fgSmallAnnulusEv d N P x k)
        ≤ μN (E_tail ∪ ⋃ ℓ ∈ Finset.range (L_k + 1), E_hd ℓ) := measure_mono hsub_split
      _ ≤ μN E_tail + μN (⋃ ℓ ∈ Finset.range (L_k + 1), E_hd ℓ) := measure_union_le _ _
      _ ≤ μN E_tail + ∑ ℓ ∈ Finset.range (L_k + 1), μN (E_hd ℓ) :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal ((Real.exp (-c_raw * (N : ℝ) * rate)) ^ (k + 1)) +
          ENNReal.ofReal (2 * (Real.exp (-c_raw * (N : ℝ) * rate)) ^ (k + 1)) :=
          add_le_add hE_tail_le hhd_sum
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end SmallDeviationHelpers

/-- Uniform small-deviation (`0 < x ≤ 1`) empirical `W_1` concentration inequality under light
stretched-exponential tails. -/
theorem fournierGuillin_small_deviation_prob_le {d : ℕ} (hd : 1 ≤ d)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] {a γ A : ℝ}
    (ha : 1 < a) (hγ : 0 < γ) (hA : 0 < A)
    (hlight : ∫⁻ u, ENNReal.ofReal (Real.exp (γ * ‖u‖ ^ a)) ∂P ≤ ENNReal.ofReal A)
    (hP1 : TauCeti.HasFiniteMoment 1 P) :
    ∃ C₂ > (0 : ℝ), ∀ (N : ℕ), 1 ≤ N → ∀ (x : ℝ), 0 < x → x ≤ 1 →
      (Measure.pi fun _ : Fin N ↦ P)
        {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ≤
        ENNReal.ofReal (7 * Real.exp (-C₂ * (N : ℝ) * fgOneRate d x)) := by
  classical
  obtain ⟨M_poly, hM_poly_pos, hM_poly⟩ :=
    fgRpowMulExpNegLe (by norm_num : (0 : ℝ) ≤ 2) (div_pos hγ zero_lt_four : 0 < γ / 4)
      (zero_lt_one.trans ha)
  have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  let M_cut : ℝ := max 1 (max (64 * Real.sqrt d * A / γ) (32 * Real.sqrt d * A * M_poly))
  have hM_cut_ge1 : 1 ≤ M_cut := le_max_left _ _
  let C_K0 : ℝ := 2 * (1 + (4 / γ) * (Real.log M_cut + 1))
  have hC_K0_pos : 0 < C_K0 := by
    have : 0 ≤ Real.log M_cut := Real.log_nonneg hM_cut_ge1
    positivity
  obtain ⟨Cq25, hCq25_pos, hCq25⟩ := fgAnnulusBoundPolyLe (zero_lt_one.trans ha) hγ hA
    7 (by positivity) one_pos
  obtain ⟨Cq3, hCq3_pos, hCq3⟩ := fgAnnulusBoundPolyLe (zero_lt_one.trans ha) hγ hA
    10 (by positivity) two_pos
  have hCq_d_exists : ∃ Cqd : ℝ, 0 < Cqd ∧ ∀ k : ℕ,
      (3 ≤ d → (2 : ℝ) ^ (d * k) * (((k : ℝ) + 1) ^ (2 * d)) *
        (fgAnnulusBound γ A a k) ^ ((d : ℝ) - 1) ≤ Cqd) := by
    by_cases hd3 : 3 ≤ d
    · obtain ⟨C, hC_pos, hC⟩ := fgAnnulusBoundPolyLe (zero_lt_one.trans ha) hγ hA
        ((3 * d : ℕ) : ℝ) (by positivity) (show (0 : ℝ) < (d : ℝ) - 1 by
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
          linarith only [this])
      refine ⟨C, hC_pos, fun k _ ↦ ?_⟩
      have hk1 : ((k : ℝ) + 1) ^ (2 * d) ≤ ((2 : ℝ) ^ k) ^ (2 * d) :=
        pow_le_pow_left₀ (by positivity) (fgNatAddOneLePow le_rfl k) _
      have hq_nn : 0 ≤ fgAnnulusBound γ A a k := (fgAnnulusBound_pos hA k).le
      calc (2 : ℝ) ^ (d * k) * ((k : ℝ) + 1) ^ (2 * d) *
            (fgAnnulusBound γ A a k) ^ ((d : ℝ) - 1)
          ≤ (2 : ℝ) ^ (d * k) * ((2 : ℝ) ^ k) ^ (2 * d) *
              (fgAnnulusBound γ A a k) ^ ((d : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 (by positivity))
              (Real.rpow_nonneg hq_nn _)
        _ = (2 : ℝ) ^ (((3 * d : ℕ) : ℝ) * (k : ℝ)) *
              (fgAnnulusBound γ A a k) ^ ((d : ℝ) - 1) := by
            rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]
            congr 2; push_cast; ring
        _ ≤ C := hC k
    · exact ⟨1, one_pos, fun _ h ↦ absurd h hd3⟩
  obtain ⟨Cqd, hCqd_pos, hCqd⟩ := hCq_d_exists
  let c_out : ℝ := γ / (64 * Real.sqrt d)
  let c_k1 : ℝ := 1 / (16 * Real.sqrt d * C_K0 ^ 4 * 72)
  let c_d1_a : ℝ := 1 / (128 * C_K0 ^ 4 * 72)
  let c_d1_b : ℝ := 1 / (4096 * Cq25)
  let c_d1_G : ℝ := 1 / (8192 * Cq25)
  let c_d1_G2 : ℝ := 1 / (128 * C_K0 ^ 3 * 18)
  let C_raw_L : ℝ := 32 * Real.sqrt d * C_K0 ^ 3 * 18
  have hC_raw_L_ge1 : 1 ≤ C_raw_L := by
    have hck1 : 1 ≤ C_K0 := by
      have : 0 ≤ Real.log M_cut := Real.log_nonneg hM_cut_ge1
      have hdiv_nn : 0 ≤ (4 / γ) * (Real.log M_cut + 1) := by positivity
      dsimp [C_K0]; linarith only [hdiv_nn]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt d := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ d by exact_mod_cast hd)
    have hck3 : (1 : ℝ) ≤ C_K0 ^ 3 := by simpa using pow_le_pow_left₀ zero_le_one hck1 3
    dsimp [C_raw_L]; nlinarith only [hsq1, hck3]
  let C_L : ℝ := (Real.log C_raw_L + 2) / Real.log 2 + 1
  have hC_L_pos : 0 < C_L := by
    have : 0 ≤ Real.log C_raw_L := Real.log_nonneg hC_raw_L_ge1
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let c_d2_a : ℝ := 1 / (512 * (C_L ^ 2) * Cq25)
  let c_d2_b : ℝ := 1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72)
  let c_d2_G : ℝ := 1 / (2048 * (C_L ^ 2) * Cq25)
  let c_d2_G2 : ℝ := 1 / (8192 * Cq25)
  let c_d3_a : ℝ := 1 / (1024 * (8 * Real.sqrt d) ^ 3 * Cq3)
  let c_d3_G : ℝ := 1 / (16 * (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd)
  let c_head : ℝ := min (min c_d1_a c_d1_b) (min (min c_d2_a c_d2_b) c_d3_a)
  let c_raw : ℝ := min c_out (min (c_k1 / 2) (c_head / 2))
  let c_G2 : ℝ := min (min c_d1_G c_d1_G2) (min (min c_d2_G c_d2_G2) c_d3_G)
  let C_by : ℝ := max (Real.log 2 / c_raw) (2 * Real.log 2 / c_G2)
  have hc_raw_pos : 0 < c_raw := by
    dsimp [c_raw, c_out, c_k1, c_head, c_d1_a, c_d1_b, c_d2_a, c_d2_b, c_d3_a]
    positivity
  have hc_G2_pos : 0 < c_G2 := by
    dsimp [c_G2, c_d1_G, c_d1_G2, c_d2_G, c_d2_G2, c_d3_G]
    positivity
  have hC_by_pos : 0 < C_by := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp [C_by]; positivity
  let C₂ : ℝ := min c_raw (Real.log 2 / C_by)
  refine ⟨C₂, lt_min hc_raw_pos (div_pos (Real.log_pos one_lt_two) hC_by_pos),
    fun N hN x hx0 hx1 ↦ ?_⟩
  let μN : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let rate : ℝ := fgOneRate d x
  have hrate_pos : 0 < rate := fgOneRate_pos hx0
  have hrate_le_x : rate ≤ x := fgOneRate_le_self hd hx0 hx1
  have hrate_le_sq : rate ≤ x ^ 2 := fgOneRate_le_sq hd hx0 hx1
  by_cases hby : C_by ≤ (N : ℝ) * rate
  · have hr_le_half : Real.exp (-c_raw * (N : ℝ) * rate) ≤ 1 / 2 := by
      have h1 : Real.log 2 ≤ c_raw * (N : ℝ) * rate := by
        have hby1 : Real.log 2 / c_raw ≤ (N : ℝ) * rate := (le_max_left _ _).trans hby
        have := mul_le_mul_of_nonneg_left hby1 hc_raw_pos.le
        rw [mul_div_cancel₀ _ hc_raw_pos.ne'] at this; linarith only [this]
      calc Real.exp (-c_raw * (N : ℝ) * rate)
          ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith only [h1])
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    have hN_G2 : 2 * Real.log 2 ≤ (N : ℝ) * (c_G2 * rate) := by
      have hby2 : 2 * Real.log 2 / c_G2 ≤ (N : ℝ) * rate := (le_max_right _ _).trans hby
      have := mul_le_mul_of_nonneg_left hby2 hc_G2_pos.le
      rw [mul_div_cancel₀ _ hc_G2_pos.ne'] at this; linarith only [this]
    obtain ⟨K, hK_cut, h2K_le⟩ := fgExistsCutoffScale ha hγ hM_cut_ge1 hx0 hx1
    have hlog_ge : 1 ≤ Real.log (2 + 1 / x) := fgOneLeLogTwoAddInv hx0 hx1
    have hK_p1 : (K : ℝ) + 1 ≤ (2 : ℝ) ^ K := fgNatAddOneLePow le_rfl K
    have h2K_log : (2 : ℝ) ^ K ≤ C_K0 * Real.log (2 + 1 / x) := h2K_le
    have hKp1_log : (K : ℝ) + 1 ≤ C_K0 * Real.log (2 + 1 / x) := hK_p1.trans h2K_log
    have hprod_K : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 ≤ C_K0 ^ 4 * (Real.log (2 + 1 / x)) ^ 4 := by
      have hp1 : ((K : ℝ) + 1) ^ 3 ≤ (C_K0 * Real.log (2 + 1 / x)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hKp1_log 3
      calc (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3
          ≤ (C_K0 * Real.log (2 + 1 / x)) * (C_K0 * Real.log (2 + 1 / x)) ^ 3 :=
            mul_le_mul h2K_log hp1 (by positivity) (by positivity)
        _ = C_K0 ^ 4 * (Real.log (2 + 1 / x)) ^ 4 := by ring
    have hprod_K2 : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 2 ≤ C_K0 ^ 3 * (Real.log (2 + 1 / x)) ^ 3 := by
      have hp1 : ((K : ℝ) + 1) ^ 2 ≤ (C_K0 * Real.log (2 + 1 / x)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hKp1_log 2
      calc (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 2
          ≤ (C_K0 * Real.log (2 + 1 / x)) * (C_K0 * Real.log (2 + 1 / x)) ^ 2 :=
            mul_le_mul h2K_log hp1 (by positivity) (by positivity)
        _ = C_K0 ^ 3 * (Real.log (2 + 1 / x)) ^ 3 := by ring
    have hprod_K2_x : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 2 * x ≤ C_K0 ^ 3 * 18 := by
      calc (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 2 * x
          ≤ (C_K0 ^ 3 * (Real.log (2 + 1 / x)) ^ 3) * x :=
            mul_le_mul_of_nonneg_right hprod_K2 hx0.le
        _ = C_K0 ^ 3 * (x * (Real.log (2 + 1 / x)) ^ 3) := by ring
        _ ≤ C_K0 ^ 3 * (3 * ((Nat.factorial 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (fgMulLogPowLeConst 3 hx0 hx1) (by positivity)
        _ = C_K0 ^ 3 * 18 := by norm_num [Nat.factorial]
    have hprod_K3_x : (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 * x ≤ C_K0 ^ 4 * 72 := by
      have hnum : (Real.log (2 + 1 / x)) ^ 4 * x ≤ 72 := by
        rw [mul_comm]
        exact (fgMulLogPowLeConst 4 hx0 hx1).trans (by norm_num [Nat.factorial])
      calc (2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3 * x
          ≤ C_K0 ^ 4 * ((Real.log (2 + 1 / x)) ^ 4 * x) := by
            nlinarith only [hprod_K, hx0.le]
        _ ≤ C_K0 ^ 4 * 72 := by gcongr
    have hx_div_K : x / ((2 : ℝ) ^ K * ((K : ℝ) + 1) ^ 3) ≥ x ^ 2 / (C_K0 ^ 4 * 72) := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hprod_K3_x, hx0.le]
    have houter_det_cut : 4 * Real.sqrt d * A * M_poly *
        Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) ≤ x / 8 := by
      have hmc : 32 * Real.sqrt d * A * M_poly ≤ M_cut :=
        (le_max_right _ _).trans (le_max_right _ _)
      have : 32 * Real.sqrt d * A * M_poly * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) ≤ x :=
        (mul_le_mul_of_nonneg_right hmc (Real.exp_pos _).le).trans hK_cut
      linarith only [this]
    have houter_mgf_cut : A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a) ≤
        (γ / (64 * Real.sqrt d)) * x := by
      have hmc : 64 * Real.sqrt d * A / γ ≤ M_cut :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h1 : (64 * Real.sqrt d * A / γ) * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) ≤ x :=
        (mul_le_mul_of_nonneg_right hmc (Real.exp_pos _).le).trans hK_cut
      have h2 : Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a) ≤
          Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) :=
        Real.exp_le_exp.2 (by nlinarith only [hγ, show 0 ≤ ((2 : ℝ) ^ K) ^ a by positivity])
      calc A * Real.exp (-(γ / 2) * ((2 : ℝ) ^ K) ^ a)
          ≤ A * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a) := mul_le_mul_of_nonneg_left h2 hA.le
        _ = (γ / (64 * Real.sqrt d)) *
              ((64 * Real.sqrt d * A / γ) * Real.exp (-(γ / 4) * ((2 : ℝ) ^ K) ^ a)) := by
            field_simp [hγ.ne', hd_pos.ne']
        _ ≤ (γ / (64 * Real.sqrt d)) * x := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsub_ev : {ξ : Fin N → EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)} ⊆
        fgSmallOuterEv d K N x ∪ ⋃ k ∈ Finset.range (K + 1), fgSmallAnnulusEv d N P x k :=
      fg_small_sub_ev ha hγ hA hlight hP1 hM_poly_pos
        (fun r hr ↦ Real.rpow_two r ▸ hM_poly r hr) hN hx0 houter_det_cut
    have hE_out_le : μN (fgSmallOuterEv d K N x) ≤
        ENNReal.ofReal (Real.exp (-c_raw * (N : ℝ) * rate)) := by
      refine (fgOuterTailProbLe hd ha hγ hA hlight hx0 houter_mgf_cut N hN).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
      have hrate_x : c_raw * rate ≤ c_out * x :=
        mul_le_mul (min_le_left _ _) hrate_le_x hrate_pos.le (by positivity : 0 ≤ c_out)
      nlinarith only [hN0, hrate_x]
    have hc_head_nn : 0 ≤ c_head := by
      dsimp [c_head, c_d1_a, c_d1_b, c_d2_a, c_d2_b, c_d3_a]; positivity
    have hc_head_bd : c_head ≤ 1 / (128 * C_K0 ^ 4 * 72) ∧ c_head ≤ 1 / (4096 * Cq25) ∧
        c_head ≤ 1 / (512 * C_L ^ 2 * Cq25) ∧
        c_head ≤ 1 / (16 * Real.sqrt 2 * C_L * C_K0 ^ 4 * 72) ∧
        c_head ≤ 1 / (1024 * (8 * Real.sqrt d) ^ 3 * Cq3) :=
      ⟨(min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hc_G2_bd : c_G2 ≤ 1 / (8192 * Cq25) ∧ c_G2 ≤ 1 / (128 * C_K0 ^ 3 * 18) ∧
        c_G2 ≤ 1 / (2048 * C_L ^ 2 * Cq25) ∧ c_G2 ≤ 1 / (8192 * Cq25) ∧
        c_G2 ≤ 1 / (16 * (2 : ℝ) ^ d * (32 * Real.sqrt d) ^ d * Cqd) :=
      ⟨(min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    have hc_raw_k1 : c_raw ≤ c_k1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc_raw_head : c_raw ≤ c_head / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hE_k_le : ∀ k ∈ Finset.range (K + 1),
        μN (fgSmallAnnulusEv d N P x k) ≤
          ENNReal.ofReal (3 * (Real.exp (-c_raw * (N : ℝ) * rate)) ^ (k + 1)) := fun k hk ↦
      fg_small_Ek_prob_le hd ha hγ hA hlight hN hx0 hx1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        hC_K0_pos hCq25_pos hCq3_pos hCqd_pos hCq25 hCq3 hCqd hC_raw_L_ge1 rfl hC_L_pos rfl
        hlog_ge hprod_K hprod_K2_x hprod_K3_x hx_div_K rfl hc_head_nn hc_G2_pos.le hc_raw_pos.le
        hc_head_bd hc_G2_bd hc_raw_k1 hc_raw_head hrate_le_sq hr_le_half hN_G2
    let r : ℝ := Real.exp (-c_raw * (N : ℝ) * rate)
    have hr_nn : 0 ≤ r := (Real.exp_pos _).le
    have hsum_k : (∑ k ∈ Finset.range (K + 1), μN (fgSmallAnnulusEv d N P x k)) ≤
        ENNReal.ofReal (6 * r) := by
      calc ∑ k ∈ Finset.range (K + 1), μN (fgSmallAnnulusEv d N P x k)
          ≤ ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (3 * (r * r ^ k)) := by
            refine Finset.sum_le_sum fun k hk ↦ (hE_k_le k hk).trans_eq (by rw [pow_succ'])
        _ = ENNReal.ofReal (3 * r * ∑ k ∈ Finset.range (K + 1), r ^ k) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity), Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ENNReal.ofReal (3 * r * 2) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have hgeom := fg_sum_range_pow_le_of_lt_one hr_nn
              (hr_le_half.trans_lt (by norm_num)) (K + 1)
            have h1r : 1 - r ≥ 1 / 2 := by linarith only [hr_le_half]
            calc ∑ k ∈ Finset.range (K + 1), r ^ k ≤ 1 / (1 - r) := hgeom
              _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) h1r
              _ = 2 := by norm_num
        _ = ENNReal.ofReal (6 * r) := by congr 1; ring
    have hC2_le : C₂ ≤ c_raw := min_le_left _ _
    calc μN {ξ | ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)}
        ≤ μN (fgSmallOuterEv d K N x ∪ ⋃ k ∈ Finset.range (K + 1), fgSmallAnnulusEv d N P x k) :=
          measure_mono hsub_ev
      _ ≤ μN (fgSmallOuterEv d K N x) +
            μN (⋃ k ∈ Finset.range (K + 1), fgSmallAnnulusEv d N P x k) :=
          measure_union_le _ _
      _ ≤ μN (fgSmallOuterEv d K N x) +
            ∑ k ∈ Finset.range (K + 1), μN (fgSmallAnnulusEv d N P x k) :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal (6 * r) := add_le_add hE_out_le hsum_k
      _ = ENNReal.ofReal (7 * r) := by
          rw [← ENNReal.ofReal_add hr_nn (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (7 * Real.exp (-C₂ * (N : ℝ) * rate)) := by
          refine ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
          nlinarith only [hC2_le, show (0 : ℝ) ≤ (N : ℝ) * rate by positivity]
  · push Not at hby
    have hexp_ge : 1 / 2 ≤ Real.exp (-C₂ * (N : ℝ) * rate) := by
      have hC2_le : C₂ ≤ Real.log 2 / C_by := min_le_right _ _
      have h1 : C₂ * ((N : ℝ) * rate) ≤ Real.log 2 := by
        calc C₂ * ((N : ℝ) * rate) ≤ (Real.log 2 / C_by) * C_by :=
              mul_le_mul hC2_le hby.le (by positivity) (by positivity)
          _ = Real.log 2 := div_mul_cancel₀ _ hC_by_pos.ne'
      calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log two_pos, one_div]
        _ ≤ Real.exp (-C₂ * (N : ℝ) * rate) := Real.exp_le_exp.2 (by linarith only [h1])
    calc (Measure.pi fun _ : Fin N ↦ P)
          {ξ | ENNReal.ofReal x ≤ TauCeti.wassersteinEDist 1 P (uniformProbMeasure ξ)}
        ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (7 * Real.exp (-C₂ * (N : ℝ) * rate)) :=
          ENNReal.ofReal_le_ofReal (by linarith only [hexp_ge])

end PaperLib.MeasureTheory
