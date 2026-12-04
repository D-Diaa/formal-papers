module

public import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillMoments
import PaperLib.NumberTheory.Multiplicative.Pretentious.IterationCore
import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillScales
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Matomäki–Radziwiłł Multi-Scale Prime-Factorization Iteration

This module implements the multi-scale prime-factorization decomposition of Matomäki and Radziwiłł
for `1`-bounded completely multiplicative functions:

1. `PaperLib.Pretentious.integral_primeDirichletPoly_pow_mul_dirichletPoly_sq_le`
   (re-exported from `MatomakiRadziwillMoments`).
2. `PaperLib.Pretentious.card_wellSpaced_primeDirichletPoly_largeValues_le`
   (re-exported from `MatomakiRadziwillMoments`).
3. `PaperLib.Pretentious.exists_dyadicDirichletPoly_integral_le_small_add_wellSpaced`:
   the full multi-scale decomposition `𝒯₁`, `𝒯₂,ⱼ`, leaving a measurable remainder `S_rem`
   whose `1`-well-spaced subsets have cardinality at most `X ^ (11 / 100 : ℝ)`.
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace PaperLib.Pretentious

public section

noncomputable section

private lemma setIntegral_union_le_of_nonneg {g : ℝ → ℝ} {A B : Set ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hAi : IntegrableOn g A volume) (hBi : IntegrableOn g B volume)
    (hg : ∀ x, 0 ≤ g x) :
    (∫ x in A ∪ B, g x) ≤ (∫ x in A, g x) + (∫ x in B, g x) := by
  rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (hBm.diff hAm)
    hAi (hBi.mono_set Set.sdiff_subset)]
  exact add_le_add le_rfl (setIntegral_mono_set hBi (Filter.Eventually.of_forall hg)
    (Filter.Eventually.of_forall Set.sdiff_subset))

/-- Well-spaced cardinality bound on the final bad set `mrBad f T L₁ J`. -/
private lemma mr_BadJ_card_bound
    (f : ArithmeticFunction ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X T L₁ : ℝ} (J : ℕ)
    (hX : Real.exp (10 ^ 6 : ℝ) ≤ X) (hL₁ : Real.exp 160 ≤ L₁)
    (hT0 : 1 ≤ T) (h2T : 2 * T ≤ X)
    (hvJ_le : mrV L₁ J ≤ (1 / 100 : ℝ) * Real.log X)
    (hvJ_ge : (1 / 100 : ℝ) * Real.log X < mrV L₁ (J + 1))
    (𝒯 : Finset ℝ) (h𝒯_sub : ∀ t ∈ 𝒯, t ∈ mrBad f T L₁ J)
    (h𝒯_ws : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) :
    (𝒯.card : ℝ) ≤ X ^ (11 / 100 : ℝ) := by
  classical
  have hL1_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos 160) hL₁
  have hL1_ge1 : 1 ≤ L₁ := by linarith [Real.add_one_le_exp 160]
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX_ge1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (10 ^ 6 : ℝ)]) hX
  have hlogX_big : (10 ^ 6 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
  have hEJ1 : mrE (J + 1) = (6 / 5 : ℝ) * mrE J := mrE_succ J
  have hvJ_lo : ((1 / 100 : ℝ) * Real.log X) ^ (5 / 6 : ℝ) ≤ mrV L₁ J := by
    have h1 : mrV L₁ (J + 1) = (mrV L₁ J) ^ (6 / 5 : ℝ) := by
      rw [mrV_eq, mrV_eq, hEJ1, mul_comm, ← Real.rpow_mul hL1_pos.le]
    have h2 := Real.rpow_le_rpow (by positivity) hvJ_ge.le (show (0 : ℝ) ≤ 5 / 6 by norm_num)
    rw [h1, ← Real.rpow_mul (by linarith [mrV_ge_mrU hL₁ J, mrU_ge hL₁ J])] at h2
    norm_num at h2; exact h2
  have huJ_lo : ((1 / 100 : ℝ) * Real.log X) ^ (55 / 72 : ℝ) ≤ mrU L₁ J := by
    have h1 : mrU L₁ J = (mrV L₁ J) ^ (11 / 12 : ℝ) := by
      rw [mrU_eq, mrV_eq, mul_comm, ← Real.rpow_mul hL1_pos.le]
    rw [h1]
    calc ((1 / 100 : ℝ) * Real.log X) ^ (55 / 72 : ℝ)
        = (((1 / 100 : ℝ) * Real.log X) ^ (5 / 6 : ℝ)) ^ (11 / 12 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (mrV L₁ J) ^ (11 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hvJ_lo (by norm_num)
  have huJ_ge1100 : (1100 : ℝ) ≤ mrU L₁ J := by
    have h1 : (10 ^ 4 : ℝ) ≤ (1 / 100 : ℝ) * Real.log X := by linarith
    have h2 : ((10 ^ 4 : ℝ)) ^ (55 / 72 : ℝ) ≤ mrU L₁ J :=
      le_trans (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) huJ_lo
    have hpow : (1100 : ℝ) ^ 72 ≤ (((10 ^ 4 : ℝ)) ^ (55 / 72 : ℝ)) ^ 72 := by
      rw [← Real.rpow_natCast (((10 ^ 4 : ℝ)) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    have hbase : (1100 : ℝ) ≤ ((10 ^ 4 : ℝ)) ^ (55 / 72 : ℝ) := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 72 ≠ 0)
      linarith
    linarith
  have hlogX_100 : 128 * (Real.log X) ≤
      100 * (((1 / 100 : ℝ) * Real.log X) ^ (55 / 72 : ℝ)) ^ 2 := by
    have hsq : (((1 / 100 : ℝ) * Real.log X) ^ (55 / 72 : ℝ)) ^ 2 =
        (1 / 100 : ℝ) ^ (55 / 36 : ℝ) * (Real.log X) ^ (55 / 36 : ℝ) := by
      rw [← Real.rpow_natCast (((1 / 100 : ℝ) * Real.log X) ^ _),
        ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) (by linarith)]
      norm_num
    rw [hsq]
    have hfactor : (128 : ℝ) ≤
        100 * (1 / 100 : ℝ) ^ (55 / 36 : ℝ) * (Real.log X) ^ (19 / 36 : ℝ) := by
      have hmono : ((10 : ℝ) ^ 6) ^ (19 / 36 : ℝ) ≤ (Real.log X) ^ (19 / 36 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlogX_big (by norm_num)
      have hpow : (128 : ℝ) ^ 36 ≤
          (100 * (1 / 100 : ℝ) ^ (55 / 36 : ℝ) * ((10 : ℝ) ^ 6) ^ (19 / 36 : ℝ)) ^ 36 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 / 100 : ℝ) ^ _),
          ← Real.rpow_natCast (((10 : ℝ) ^ 6) ^ _),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
        norm_num
      have hbase : (128 : ℝ) ≤
          100 * (1 / 100 : ℝ) ^ (55 / 36 : ℝ) * ((10 : ℝ) ^ 6) ^ (19 / 36 : ℝ) := by
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 36 ≠ 0)
        linarith
      have hle : 100 * (1 / 100 : ℝ) ^ (55 / 36 : ℝ) * ((10 : ℝ) ^ 6) ^ (19 / 36 : ℝ) ≤
          100 * (1 / 100 : ℝ) ^ (55 / 36 : ℝ) * (Real.log X) ^ (19 / 36 : ℝ) := by gcongr
      linarith
    have hmul := mul_le_mul_of_nonneg_right hfactor (by linarith : (0 : ℝ) ≤ Real.log X)
    have hrp : (Real.log X) ^ (19 / 36 : ℝ) * Real.log X = (Real.log X) ^ (55 / 36 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (Real.log X)]
      rw [← Real.rpow_add (by linarith)]; norm_num
    linarith [show 100 * (1 / 100 : ℝ) ^ (55 / 36 : ℝ) * (Real.log X) ^ (19 / 36 : ℝ) *
        Real.log X = 100 * ((1 / 100 : ℝ) ^ (55 / 36 : ℝ) * (Real.log X) ^ (55 / 36 : ℝ)) by
      rw [mul_assoc, mul_assoc, hrp]]
  set 𝒯k : ℕ → Finset ℝ := fun k ↦
    𝒯.filter (fun t ↦ (mrA L₁ J k : ℝ) ^ (-mrAlpha J) <
      ‖Pretentious.primeDirichletPoly (mrS L₁ J k) f t‖)
  have hcover_T : 𝒯 ⊆ (mrI L₁ J).biUnion 𝒯k := fun t ht ↦ by
    obtain ⟨_, k, hk, hbig⟩ := (mrBad_mem_iff f T L₁ J t).mp (h𝒯_sub t ht)
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨ht, hbig⟩⟩
  have hcard_sum : (𝒯.card : ℝ) ≤ ∑ k ∈ mrI L₁ J, ((𝒯k k).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcover_T) Finset.card_biUnion_le
  have hk_bound : ∀ k ∈ mrI L₁ J,
      ((𝒯k k).card : ℝ) ≤ 384 * Real.log X * X ^ (63 / 1000 : ℝ) := fun k hk ↦ by
    set R := mrA L₁ J k
    have hR := mrA_bounds hL₁ J hk
    have hR4 : 4 ≤ R := hR.2.2.2.2.1
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogR_lo : mrU L₁ J / 2 ≤ Real.log (R : ℝ) := by linarith [hR.2.2.1, mrU_ge hL₁ J]
    have hlogR_hi : Real.log (R : ℝ) ≤ (1 / 100 : ℝ) * Real.log X := le_trans hR.2.2.2.1 hvJ_le
    have hlogR_550 : (550 : ℝ) ≤ Real.log (R : ℝ) := by linarith
    have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith
    set r : ℕ := ⌈Real.log X / Real.log (R : ℝ)⌉₊
    have hr_lo : Real.log X / Real.log (R : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
    have hr_ge100 : (100 : ℝ) ≤ (r : ℝ) := by
      have : (100 : ℝ) ≤ Real.log X / Real.log (R : ℝ) := by
        rw [le_div_iff₀ hlogR_pos]; linarith
      linarith
    have hr_ge1 : 1 ≤ r := by exact_mod_cast (show (1 : ℝ) ≤ (r : ℝ) by linarith)
    have hr_hi : (r : ℝ) ≤ 101 / 100 * (Real.log X / Real.log (R : ℝ)) := by
      have h1 : (r : ℝ) ≤ Real.log X / Real.log (R : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (by linarith) hlogR_pos.le)).le
      have h2 : 100 ≤ Real.log X / Real.log (R : ℝ) := by
        rw [le_div_iff₀ hlogR_pos]; linarith
      linarith
    have hr_small : (r : ℝ) ≤ (2 / 1000 : ℝ) * Real.log X := by
      have h1 : Real.log X / Real.log (R : ℝ) ≤ Real.log X / 550 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hlogR_550
      linarith
    have hαJ_nn : 0 ≤ mrAlpha J := by
      rw [mrAlpha_eq]
      have : (2 : ℝ) ≤ ((J + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ J + 2 by omega)
      have : 1 / (100 * ((J + 2 : ℕ) : ℝ)) ≤ 1 / 200 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hαJ_le : mrAlpha J ≤ 1 / 50 := by
      rw [mrAlpha_eq]
      linarith [show (0 : ℝ) ≤ 1 / (100 * ((J + 2 : ℕ) : ℝ)) by positivity]
    have hsob := card_wellSpaced_primeDirichletPoly_largeValues_le (mrS L₁ J k) f R r
      (η := (R : ℝ) ^ (-mrAlpha J)) (T := T) (𝒯k k) (by omega) hr_ge1
      (Real.rpow_pos_of_pos hRpos _) hT0
      (fun p hp ↦ ((mrS_mem_iff L₁ J k p).mp hp).2)
      (fun p hp ↦ Finset.mem_Ioc.mpr ⟨((mrS_mem_iff L₁ J k p).mp hp).1.1,
        le_trans ((mrS_mem_iff L₁ J k p).mp hp).1.2 hR.2.2.2.2.2.2⟩)
      (fun p _ ↦ hf p)
      (fun t ht ↦ abs_le.mpr
        ((mrBad_mem_iff f T L₁ J t).mp (h𝒯_sub t (Finset.mem_filter.mp ht).1)).1)
      (fun t₁ h1 t₂ h2 hne ↦ h𝒯_ws t₁ (Finset.mem_filter.mp h1).1
        t₂ (Finset.mem_filter.mp h2).1 hne)
      (fun t ht ↦ (Finset.mem_filter.mp ht).2.le)
    have hη_pow : ((R : ℝ) ^ (-mrAlpha J)) ^ (-(2 * r : ℤ)) ≤ X ^ (41 / 1000 : ℝ) := by
      rw [← Real.rpow_intCast ((R : ℝ) ^ _), ← Real.rpow_mul hRpos.le,
        Real.rpow_def_of_pos hRpos, Real.rpow_def_of_pos hX_pos]
      refine Real.exp_le_exp.mpr ?_
      have hrlog : (r : ℝ) * Real.log (R : ℝ) ≤ 101 / 100 * Real.log X := by
        have := mul_le_mul_of_nonneg_right hr_hi hlogR_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hlogR_pos.ne'] at this
      push_cast
      have hrew : Real.log (R : ℝ) * (-mrAlpha J * -(2 * (r : ℝ))) =
          (2 * mrAlpha J) * ((r : ℝ) * Real.log (R : ℝ)) := by ring
      rw [hrew]
      calc (2 * mrAlpha J) * ((r : ℝ) * Real.log (R : ℝ))
          ≤ (2 * (1 / 50 : ℝ)) * (101 / 100 * Real.log X) :=
            mul_le_mul (by linarith) hrlog (mul_nonneg (Nat.cast_nonneg r) hlogR_pos.le)
              (by norm_num)
        _ ≤ Real.log X * (41 / 1000 : ℝ) := by linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hL_le : 1 + (r : ℝ) * Real.log (2 * (R : ℝ)) ≤ 3 * Real.log X := by
      have hlog2R : Real.log (2 * (R : ℝ)) ≤ 2 * Real.log (R : ℝ) := by
        rw [Real.log_mul two_ne_zero hRpos.ne']; linarith
      have hrlog : (r : ℝ) * Real.log (R : ℝ) ≤ 101 / 100 * Real.log X := by
        have := mul_le_mul_of_nonneg_right hr_hi hlogR_pos.le
        rwa [mul_assoc, div_mul_cancel₀ _ hlogR_pos.ne'] at this
      have hmul : (r : ℝ) * Real.log (2 * (R : ℝ)) ≤ (r : ℝ) * (2 * Real.log (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog2R (Nat.cast_nonneg r)
      linarith
    have h2T_N : 2 * T + (((2 * R) ^ r : ℕ) : ℝ) ≤ 2 * X ^ (1012 / 1000 : ℝ) := by
      have h2R_r : (((2 * R) ^ r : ℕ) : ℝ) ≤ X ^ (1012 / 1000 : ℝ) := by
        have h1 : (((2 * R) ^ r : ℕ) : ℝ) = (2 * (R : ℝ)) ^ (r : ℝ) := by
          push_cast; rw [Real.rpow_natCast]
        rw [h1, Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hX_pos]
        refine Real.exp_le_exp.mpr ?_
        have hlog2R : Real.log (2 * (R : ℝ)) = Real.log 2 + Real.log (R : ℝ) :=
          Real.log_mul two_ne_zero hRpos.ne'
        have hdiv_r : (r : ℝ) ≤ Real.log X / Real.log (R : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (div_nonneg (by linarith) hlogR_pos.le)).le
        have hprod1 : Real.log (R : ℝ) * (r : ℝ) ≤ Real.log X + Real.log (R : ℝ) := by
          have := mul_le_mul_of_nonneg_left hdiv_r hlogR_pos.le
          rwa [mul_add, mul_div_cancel₀ _ hlogR_pos.ne', mul_one] at this
        have hprod2 : Real.log 2 * (r : ℝ) ≤ 1 * (r : ℝ) :=
          mul_le_mul_of_nonneg_right hlog2 (Nat.cast_nonneg r)
        rw [hlog2R, add_mul]; linarith
      have h2T_le1 : 2 * T ≤ X ^ (1012 / 1000 : ℝ) := le_trans h2T (by
        calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
          _ ≤ X ^ (1012 / 1000 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
      linarith
    have hfac_sum : (r.factorial : ℝ) *
        (∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2) ^ r ≤ X ^ (-(990 / 1000 : ℝ)) := by
      have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
      have hsum_sq : ∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2 ≤
          31 / ((R : ℝ) * Real.log (R : ℝ)) := by
        have hsub : mrS L₁ J k ⊆ Finset.Ioc R (2 * R) := fun p hp ↦
          Finset.mem_Ioc.mpr ⟨((mrS_mem_iff L₁ J k p).mp hp).1.1,
            le_trans ((mrS_mem_iff L₁ J k p).mp hp).1.2 hR.2.2.2.2.2.2⟩
        calc ∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ p ∈ mrS L₁ J k, (1 / (R : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hpR : (R : ℝ) ≤ (p : ℝ) :=
                Nat.cast_le.mpr ((mrS_mem_iff L₁ J k p).mp hp).1.1.le
              rw [show (1 : ℝ) / (p : ℝ) ^ 2 = (1 / (p : ℝ)) * (1 / (p : ℝ)) by ring]
              exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hRpos hpR) (by positivity)
          _ = (1 / (R : ℝ)) * ∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / (R : ℝ)) * (31 / Real.log (R : ℝ)) := mul_le_mul_of_nonneg_left
              (sum_inv_primes_Ioc_two_mul_le (by omega)
                (fun p hp ↦ ((mrS_mem_iff L₁ J k p).mp hp).2) hsub) (by positivity)
          _ = 31 / ((R : ℝ) * Real.log (R : ℝ)) := by ring
      have hbase_le : (r : ℝ) * (∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 100 / (R : ℝ) := by
        have h31r : 31 * (r : ℝ) ≤ 100 * Real.log (R : ℝ) := by
          have hlogR_sq : (((1 / 100 : ℝ) * Real.log X) ^ (55 / 72 : ℝ)) ^ 2 ≤
              4 * (Real.log (R : ℝ)) ^ 2 := by
            have hlo : ((1 / 100 : ℝ) * Real.log X) ^ (55 / 72 : ℝ) ≤ 2 * Real.log (R : ℝ) := by
              linarith
            have h2 := pow_le_pow_left₀ (by positivity) hlo 2
            linarith [show (2 * Real.log (R : ℝ)) ^ 2 = 4 * (Real.log (R : ℝ)) ^ 2 by ring]
          have h32 : 32 * Real.log X ≤ 100 * (Real.log (R : ℝ)) ^ 2 := by linarith
          have h32' : 32 * (Real.log X / Real.log (R : ℝ)) ≤ 100 * Real.log (R : ℝ) := by
            rw [mul_div_assoc', div_le_iff₀ hlogR_pos]
            linarith [show 100 * Real.log (R : ℝ) * Real.log (R : ℝ) =
              100 * (Real.log (R : ℝ)) ^ 2 by ring]
          linarith
        calc (r : ℝ) * (∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2)
            ≤ (r : ℝ) * (31 / ((R : ℝ) * Real.log (R : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg r)
          _ = (31 * (r : ℝ) / Real.log (R : ℝ)) * (1 / (R : ℝ)) := by ring
          _ ≤ 100 * (1 / (R : ℝ)) := mul_le_mul_of_nonneg_right
              ((div_le_iff₀ hlogR_pos).mpr h31r) (by positivity)
          _ = 100 / (R : ℝ) := by ring
      have hRr_ge_X : X ≤ (R : ℝ) ^ r := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hRpos]
        have h1 : Real.log X ≤ Real.log (R : ℝ) * (r : ℝ) := by
          have := (div_le_iff₀ hlogR_pos).mp hr_lo; linarith
        have := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log hX_pos] at this
      have h100r : (100 : ℝ) ^ r ≤ X ^ (10 / 1000 : ℝ) := by
        have h100_exp : (100 : ℝ) ≤ Real.exp 5 := by
          have := pow_div_factorial_le_exp (show (0 : ℝ) ≤ 5 by norm_num) 5
          simp only [Nat.factorial] at this; norm_num at this
          have h1 := pow_div_factorial_le_exp (show (0 : ℝ) ≤ 5 by norm_num) 4
          simp only [Nat.factorial] at h1; norm_num at h1
          have h2 : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
          have h3 : (100 : ℝ) ≤ Real.exp 5 := by
            have := Real.exp_nat_mul 1 5
            have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by
              have h5 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
              simp [Finset.sum_range_succ, Nat.factorial] at h5; linarith
            have h6 : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h4 5
            rw [← Real.exp_nat_mul] at h6; norm_num at h6; linarith
          exact h3
        calc (100 : ℝ) ^ r ≤ (Real.exp 5) ^ r := pow_le_pow_left₀ (by norm_num) h100_exp r
          _ = Real.exp ((r : ℝ) * 5) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (Real.log X * (10 / 1000 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = X ^ (10 / 1000 : ℝ) := (Real.rpow_def_of_pos hX_pos _).symm
      calc (r.factorial : ℝ) * (∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2) ^ r
          ≤ (r : ℝ) ^ r * (∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2) ^ r :=
            mul_le_mul_of_nonneg_right hfac_le
              (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) r)
        _ = ((r : ℝ) * (∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2)) ^ r := (mul_pow _ _ r).symm
        _ ≤ (100 / (R : ℝ)) ^ r := pow_le_pow_left₀
            (mul_nonneg (Nat.cast_nonneg r) (Finset.sum_nonneg fun _ _ ↦ by positivity)) hbase_le r
        _ = (100 : ℝ) ^ r * ((R : ℝ) ^ r)⁻¹ := by rw [div_pow, div_eq_mul_inv]
        _ ≤ X ^ (10 / 1000 : ℝ) * X⁻¹ :=
            mul_le_mul h100r (inv_anti₀ hX_pos hRr_ge_X) (by positivity) (by positivity)
        _ = X ^ (-(990 / 1000 : ℝ)) := by
            rw [← Real.rpow_neg_one X, ← Real.rpow_add hX_pos]; norm_num
    calc ((𝒯k k).card : ℝ)
        ≤ 64 * ((R : ℝ) ^ (-mrAlpha J)) ^ (-(2 * r : ℤ)) *
            (1 + (r : ℝ) * Real.log (2 * (R : ℝ))) *
            (2 * T + (((2 * R) ^ r : ℕ) : ℝ)) *
            ((r.factorial : ℝ) * (∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2) ^ r) := by
            convert hsob using 1; ring
      _ ≤ 64 * X ^ (41 / 1000 : ℝ) * (3 * Real.log X) * (2 * X ^ (1012 / 1000 : ℝ)) *
            X ^ (-(990 / 1000 : ℝ)) := by
            have h2 : 0 ≤ 1 + (r : ℝ) * Real.log (2 * (R : ℝ)) := by
              have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
              have : 0 ≤ Real.log (2 * (R : ℝ)) := Real.log_nonneg (by linarith)
              positivity
            have h3 : 0 ≤ 2 * T + (((2 * R) ^ r : ℕ) : ℝ) := by positivity
            have h4 : 0 ≤ (r.factorial : ℝ) *
                (∑ p ∈ mrS L₁ J k, (1 : ℝ) / (p : ℝ) ^ 2) ^ r :=
              mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) r)
            exact mul_le_mul
              (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hη_pow (by norm_num)) hL_le h2
                (by positivity)) h2T_N h3 (by positivity))
              hfac_sum h4 (by positivity)
      _ = 384 * Real.log X *
            (X ^ (41 / 1000 : ℝ) * X ^ (1012 / 1000 : ℝ) * X ^ (-(990 / 1000 : ℝ))) := by ring
      _ = 384 * Real.log X * X ^ (63 / 1000 : ℝ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
  have hcard_IJ : ((mrI L₁ J).card : ℝ) ≤ 2 * (Real.log X) ^ 2 := by
    have hV_nn : 0 ≤ mrV L₁ J := by linarith [mrV_ge_mrU hL₁ J, mrU_ge hL₁ J]
    have hWJ : (mrW L₁ J : ℝ) ≤ 2 * mrV L₁ J := by
      calc (mrW L₁ J : ℝ) ≤ 2 * L₁ ^ ((1 / 20 : ℝ) * mrE J) := mrW_le hL₁ J
        _ ≤ 2 * mrV L₁ J := by
            rw [mrV_eq]; gcongr; linarith [mrE_ge1 J]
    calc ((mrI L₁ J).card : ℝ) ≤ (mrW L₁ J : ℝ) * mrV L₁ J := mrI_card_le hL₁ J
      _ ≤ (2 * mrV L₁ J) * mrV L₁ J := mul_le_mul_of_nonneg_right hWJ hV_nn
      _ ≤ (2 * Real.log X) * Real.log X := by
          have : mrV L₁ J ≤ Real.log X := by linarith [hvJ_le]
          nlinarith
      _ = 2 * (Real.log X) ^ 2 := by ring
  have hpoly_le_X : 768 * (Real.log X) ^ 3 ≤ X ^ (47 / 1000 : ℝ) := by
    set y : ℝ := (47 / 1000 : ℝ) * Real.log X
    have hexp := pow_div_factorial_le_exp (by positivity : 0 ≤ y) 6
    simp only [Nat.factorial] at hexp; norm_num at hexp
    have hX_eq : X ^ (47 / 1000 : ℝ) = Real.exp y := by
      rw [Real.rpow_def_of_pos hX_pos]; congr 1; dsimp only [y]; ring
    rw [hX_eq]
    have hy6 : y ^ 6 / 720 = ((47 / 1000 : ℝ) ^ 6 / 720 * (Real.log X) ^ 3) * (Real.log X) ^ 3 := by
      dsimp only [y]; ring
    rw [hy6] at hexp
    have hlog3 : (10 : ℝ) ^ 18 ≤ (Real.log X) ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hlogX_big 3; norm_num at this ⊢; exact this
    have hcoef : (768 : ℝ) ≤ (47 / 1000 : ℝ) ^ 6 / 720 * (Real.log X) ^ 3 := by linarith
    have h3 : 768 * (Real.log X) ^ 3 ≤
        ((47 / 1000 : ℝ) ^ 6 / 720 * (Real.log X) ^ 3) * (Real.log X) ^ 3 :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith
  calc (𝒯.card : ℝ) ≤ ∑ k ∈ mrI L₁ J, ((𝒯k k).card : ℝ) := hcard_sum
    _ ≤ ∑ _k ∈ mrI L₁ J, (384 * Real.log X * X ^ (63 / 1000 : ℝ)) := Finset.sum_le_sum hk_bound
    _ = ((mrI L₁ J).card : ℝ) * (384 * Real.log X * X ^ (63 / 1000 : ℝ)) := by simp
    _ ≤ (2 * (Real.log X) ^ 2) * (384 * Real.log X * X ^ (63 / 1000 : ℝ)) := by gcongr
    _ = (768 * (Real.log X) ^ 3) * X ^ (63 / 1000 : ℝ) := by ring
    _ ≤ X ^ (47 / 1000 : ℝ) * X ^ (63 / 1000 : ℝ) := by gcongr
    _ = X ^ (11 / 100 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num

/-- **Matomäki–Radziwiłł multi-scale prime-factorization iteration.**
For any `1`-bounded completely multiplicative function `f`, `X ≥ exp(10^6)`,
`exp 160 ≤ L₁ ≤ (1/100) log X`, and `1 ≤ T ≤ X / (2 exp L₁)`, there exists a measurable
exceptional set `S_rem ⊆ [-T, T]` such that:
1. the mean square of `dyadicDirichletPoly f X` on `[-T, T] \ S_rem` is at most `10^6 / log L₁`;
2. every `1`-well-spaced finite subset `𝒯 ⊆ S_rem` has cardinality at most `X ^ (11 / 100 : ℝ)`. -/
theorem exists_dyadicDirichletPoly_integral_le_small_add_wellSpaced
    (f : ArithmeticFunction ℂ) (hf_cm : f.IsCompletelyMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    {X T L₁ : ℝ}
    (hX : Real.exp (10 ^ 6 : ℝ) ≤ X)
    (hL₁_lo : Real.exp 160 ≤ L₁)
    (hL₁_hi : L₁ ≤ (1 / 100 : ℝ) * Real.log X)
    (hT_lo : 1 ≤ T)
    (hT_hi : T ≤ X / (2 * Real.exp L₁)) :
    ∃ S_rem : Set ℝ, MeasurableSet S_rem ∧ S_rem ⊆ Set.Icc (-T) T ∧
      (∫ t in Set.Icc (-T) T \ S_rem, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
        (10 ^ 6 : ℝ) / Real.log L₁ ∧
      ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ S_rem) →
        (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
        (𝒯.card : ℝ) ≤ X ^ (11 / 100 : ℝ) := by
  classical
  have hL1_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos 160) hL₁_lo
  have hL1_ge1 : 1 ≤ L₁ := by linarith [Real.add_one_le_exp 160]
  have hlogL₁_160 : 160 ≤ Real.log L₁ := mr_logL1_ge160 hL₁_lo
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have h2T_le_X : 2 * T ≤ X := by
    have hexp1 : 1 ≤ Real.exp L₁ := Real.one_le_exp hL1_pos.le
    have hdiv : X / (2 * Real.exp L₁) ≤ X / 2 :=
      div_le_div_of_nonneg_left hX_pos.le (by norm_num) (by linarith)
    linarith
  have hTX : T ≤ X := by linarith
  have hex_gt : ∃ n : ℕ, (1 / 100 : ℝ) * Real.log X < mrV L₁ n := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 100 : ℝ) * Real.log X)
    refine ⟨5 * N, lt_of_lt_of_le hN ?_⟩
    have h1 : (N : ℝ) ≤ mrE (5 * N) := by
      have := mrE_lin (5 * N); push_cast at this; linarith
    have h2 : mrE (5 * N) ≤ mrV L₁ (5 * N) := by
      rw [mrV_eq]
      have h3 := mrW_ge_log hL₁_lo (5 * N)
      have h4 : mrE (5 * N) ≤ L₁ ^ ((1 / 20 : ℝ) * mrE (5 * N)) := by
        nlinarith [mrE_ge1 (5 * N)]
      exact le_trans h4 (Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by linarith [mrE_ge1 (5 * N)]))
    linarith
  set J1 : ℕ := Nat.find hex_gt
  have hJ1_gt : (1 / 100 : ℝ) * Real.log X < mrV L₁ J1 := Nat.find_spec hex_gt
  have hJ1_pos : 0 < J1 := by
    by_contra h0; push Not at h0
    have hJ0 : J1 = 0 := by omega
    rw [hJ0, mrV_eq, mrE_zero, Real.rpow_one] at hJ1_gt; linarith
  set J : ℕ := J1 - 1
  have hJ_succ : J + 1 = J1 := by omega
  have hvJ_le : mrV L₁ J ≤ (1 / 100 : ℝ) * Real.log X := by
    have := Nat.find_min hex_gt (show J < J1 by omega); linarith
  have hvJ_gt : (1 / 100 : ℝ) * Real.log X < mrV L₁ (J + 1) := hJ_succ ▸ hJ1_gt
  have hv_le : ∀ j ≤ J, mrV L₁ j ≤ (1 / 100 : ℝ) * Real.log X := fun j hj ↦ by
    refine le_trans ?_ hvJ_le
    rw [mrV_eq, mrV_eq]
    refine Real.rpow_le_rpow_of_exponent_le hL1_ge1 ?_
    have hmono : ∀ a b : ℕ, a ≤ b → mrE a ≤ mrE b := fun a b hab ↦ by
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih => rw [mrE_succ]; linarith [mrE_ge1 k]
    exact hmono j J hj
  refine ⟨mrBad f T L₁ J, mr_bad_meas f T L₁ J,
    fun t ht ↦ ((mrBad_mem_iff f T L₁ J t).mp ht).1, ?_, ?_⟩
  · -- Integral bound on `[-T, T] \ mrBad f T L₁ J`
    have hcover : Set.Icc (-T) T \ mrBad f T L₁ J ⊆
        (Set.Icc (-T) T \ mrBad f T L₁ 0) ∪
          ⋃ j ∈ Finset.range J, (mrBad f T L₁ j \ mrBad f T L₁ (j + 1)) := by
      intro t ht
      by_cases h0 : t ∈ mrBad f T L₁ 0
      · right
        have hex : ∃ m ≤ J, t ∉ mrBad f T L₁ m := ⟨J, le_rfl, ht.2⟩
        have hm_spec := Nat.find_spec hex
        have hm_pos : 0 < Nat.find hex := by
          by_contra hm0; push Not at hm0
          have hm0' : Nat.find hex = 0 := by omega
          exact hm_spec.2 (hm0' ▸ h0)
        have hprev : t ∈ mrBad f T L₁ (Nat.find hex - 1) := by
          by_contra hnot
          exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨by omega, hnot⟩
        refine Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hprev, ?_⟩
        rw [Nat.sub_add_cancel hm_pos]; exact hm_spec.2
      · exact Or.inl ⟨ht.1, h0⟩
    have hcont_d : Continuous fun t ↦ ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 :=
      (continuous_dyadicDirichletPoly f X).norm.pow 2
    have hint_Icc : IntegrableOn (fun t ↦ ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2)
        (Set.Icc (-T) T) volume := hcont_d.continuousOn.integrableOn_compact isCompact_Icc
    have hint_sub : ∀ A : Set ℝ, A ⊆ Set.Icc (-T) T →
        IntegrableOn (fun t ↦ ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) A volume :=
      fun _ hA ↦ hint_Icc.mono_set hA
    have hbad_sub : ∀ j : ℕ, mrBad f T L₁ j ⊆ Set.Icc (-T) T :=
      fun j t ht ↦ ((mrBad_mem_iff f T L₁ j t).mp ht).1
    have hmeas_biU : ∀ s : Finset ℕ,
        MeasurableSet (⋃ j ∈ s, (mrBad f T L₁ j \ mrBad f T L₁ (j + 1))) := fun s ↦
      MeasurableSet.biUnion (Finset.countable_toSet s) fun j _ ↦
        (mr_bad_meas f T L₁ j).diff (mr_bad_meas f T L₁ (j + 1))
    have hunion_sub : (Set.Icc (-T) T \ mrBad f T L₁ 0) ∪
        ⋃ j ∈ Finset.range J, (mrBad f T L₁ j \ mrBad f T L₁ (j + 1)) ⊆ Set.Icc (-T) T := by
      refine Set.union_subset Set.sdiff_subset ?_
      exact Set.iUnion₂_subset fun j _ ↦ Set.sdiff_subset.trans (hbad_sub j)
    have hsum_biU : (∫ t in ⋃ j ∈ Finset.range J, (mrBad f T L₁ j \ mrBad f T L₁ (j + 1)),
          ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
        ∑ j ∈ Finset.range J,
          (∫ t in mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
            ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) := by
      have hgen : ∀ s : Finset ℕ,
          (∫ t in ⋃ j ∈ s, (mrBad f T L₁ j \ mrBad f T L₁ (j + 1)),
              ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
            ∑ j ∈ s, (∫ t in mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
              ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have hsub_a : mrBad f T L₁ a \ mrBad f T L₁ (a + 1) ⊆ Set.Icc (-T) T :=
            Set.sdiff_subset.trans (hbad_sub a)
          have hsub_s : (⋃ j ∈ s, (mrBad f T L₁ j \ mrBad f T L₁ (j + 1))) ⊆ Set.Icc (-T) T :=
            Set.iUnion₂_subset fun j _ ↦ Set.sdiff_subset.trans (hbad_sub j)
          exact le_trans (setIntegral_union_le_of_nonneg
            ((mr_bad_meas f T L₁ a).diff (mr_bad_meas f T L₁ (a + 1))) (hmeas_biU s)
            (hint_sub _ hsub_a) (hint_sub _ hsub_s) (fun _ ↦ sq_nonneg _))
            (add_le_add le_rfl ih)
      exact hgen (Finset.range J)
    have hstep_sum : ∑ j ∈ Finset.range J,
        (∫ t in mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
          ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
        325000 / Real.log L₁ := by
      have hgeom : ∑ j ∈ Finset.range J, (1 : ℝ) / mrE (j + 1) ≤ 5 := by
        have hterm : ∀ j : ℕ, (1 : ℝ) / mrE (j + 1) = (5 / 6 : ℝ) * (5 / 6 : ℝ) ^ j := fun j ↦ by
          induction j with
          | zero => rw [mrE_succ, mrE_zero]; norm_num
          | succ n ih =>
              rw [mrE_succ (n + 1), show (1 : ℝ) / ((6 / 5 : ℝ) * mrE (n + 1)) =
                (5 / 6 : ℝ) * ((1 : ℝ) / mrE (n + 1)) by ring, ih, pow_succ]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [geom_sum_eq (by norm_num : (5 / 6 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (5 / 6 : ℝ) ^ J := by positivity
        have heq : (5 / 6 : ℝ) * (((5 / 6 : ℝ) ^ J - 1) / (5 / 6 - 1)) =
            5 * (1 - (5 / 6 : ℝ) ^ J) := by ring
        linarith
      calc ∑ j ∈ Finset.range J,
            (∫ t in mrBad f T L₁ j \ mrBad f T L₁ (j + 1),
              ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2)
          ≤ ∑ j ∈ Finset.range J, (65000 / (mrE (j + 1) * Real.log L₁)) :=
            Finset.sum_le_sum fun j hj ↦ mr_T2_bound f hf_cm hf j hX hL₁_lo hT_lo hTX
              (hv_le (j + 1) (Finset.mem_range.mp hj))
        _ = (65000 / Real.log L₁) * ∑ j ∈ Finset.range J, (1 : ℝ) / mrE (j + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (65000 / Real.log L₁) * 5 := by gcongr
        _ = 325000 / Real.log L₁ := by ring
    have hT1 := mr_T1_bound f hf_cm hf hX hL₁_lo hT_lo hTX hT_hi hL₁_hi
    have htot : (∫ t in Set.Icc (-T) T \ mrBad f T L₁ J,
          ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
        (∫ t in Set.Icc (-T) T \ mrBad f T L₁ 0,
          ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) +
        (∫ t in ⋃ j ∈ Finset.range J, (mrBad f T L₁ j \ mrBad f T L₁ (j + 1)),
          ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) :=
      le_trans (setIntegral_mono_set (hint_sub _ hunion_sub)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall hcover))
        (setIntegral_union_le_of_nonneg (measurableSet_Icc.diff (mr_bad_meas f T L₁ 0))
          (hmeas_biU (Finset.range J)) (hint_sub _ Set.sdiff_subset)
          (hint_sub _ (Set.iUnion₂_subset fun j _ ↦ Set.sdiff_subset.trans (hbad_sub j)))
          (fun _ ↦ sq_nonneg _))
    have h395 : (70000 : ℝ) / Real.log L₁ + 325000 / Real.log L₁ ≤
        (10 ^ 6 : ℝ) / Real.log L₁ := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    linarith
  · -- Cardinality bound on `1`-well-spaced subsets of `mrBad f T L₁ J`
    intro 𝒯 h𝒯_sub h𝒯_ws
    exact mr_BadJ_card_bound f hf J hX hL₁_lo hT_lo h2T_le_X hvJ_le hvJ_gt 𝒯 h𝒯_sub h𝒯_ws

end

end

end PaperLib.Pretentious
